module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

/-!
# VC04 — Formally Verified SSA Optimizing Compiler & Alive2 3-Valued (Value | Poison | UB) Refinement + RegVM Simulation & Miscompilation BugInjection Disproofs

Canonical sealed Challenge interface (Palomar P1-P3 & O9 compliant).
All definitions below mirror `VerifiedSSARefinement/Model.lean` verbatim.
-/

namespace VerifiedSSARefinement

/-- Register index (SSA value ID / machine register). -/
abbrev Reg := Nat

/-- Alive2-style 3-valued SSA scalar: either concrete 32-bit bitvector or `poison`. -/
inductive SVal where
  | val : BitVec 32 → SVal
  | poison : SVal
  deriving DecidableEq, Repr

/-- Program execution outcome: normal `SVal` (possibly poison) or immediate `ub`. -/
inductive Outcome where
  | ok : SVal → Outcome
  | ub : Outcome
  deriving DecidableEq, Repr

/-- Alive2 refinement relation `RefinesOutcome src tgt` (`src ⊑ tgt`):
- `ub` in `src` may be refined to anything in `tgt`;
- `ok poison` in `src` may be refined to any `ok _` (never to `ub`!);
- `ok (val v)` in `src` MUST be matched by exact `ok (val v)` in `tgt`. -/
def RefinesOutcome (src tgt : Outcome) : Prop :=
  match src, tgt with
  | Outcome.ub, _ => True
  | Outcome.ok SVal.poison, Outcome.ok _ => True
  | Outcome.ok (SVal.val v1), Outcome.ok (SVal.val v2) => v1 = v2
  | _, _ => False

/-- SSA IR instruction set (pure + poison-generating + trapping `udiv`). -/
inductive SSAInstr where
  | const : Reg → BitVec 32 → SSAInstr
  | mov   : Reg → Reg → SSAInstr
  | add   : Reg → Reg → Reg → SSAInstr
  | xor   : Reg → Reg → Reg → SSAInstr
  | and   : Reg → Reg → Reg → SSAInstr
  | mul   : Reg → Reg → Reg → SSAInstr
  | shl   : Reg → Reg → Reg → SSAInstr
  | udiv  : Reg → Reg → Reg → SSAInstr
  deriving DecidableEq, Repr

structure SSAProg where
  body : List SSAInstr
  retReg : Reg
  deriving DecidableEq, Repr

/-- Register environment mapping register IDs to `SVal` (defaults to `val 0`). -/
abbrev Env := Reg → SVal

def Env.set (e : Env) (r : Reg) (v : SVal) : Env :=
  fun k => if k == r then v else e k

def evalBinPure (f : BitVec 32 → BitVec 32 → BitVec 32) (a b : SVal) : SVal :=
  match a, b with
  | SVal.val x, SVal.val y => SVal.val (f x y)
  | _, _ => SVal.poison

def evalShl (a b : SVal) : SVal :=
  match a, b with
  | SVal.val x, SVal.val y =>
    if y.toNat < 32 then SVal.val (x <<< y.toNat) else SVal.poison
  | _, _ => SVal.poison

def stepSSA (e : Env) : SSAInstr → Option Env
  | SSAInstr.const d c => some (e.set d (SVal.val c))
  | SSAInstr.mov d r   => some (e.set d (e r))
  | SSAInstr.add d a b => some (e.set d (evalBinPure (· + ·) (e a) (e b)))
  | SSAInstr.xor d a b => some (e.set d (evalBinPure (· ^^^ ·) (e a) (e b)))
  | SSAInstr.and d a b => some (e.set d (evalBinPure (· &&& ·) (e a) (e b)))
  | SSAInstr.mul d a b => some (e.set d (evalBinPure (· * ·) (e a) (e b)))
  | SSAInstr.shl d a b => some (e.set d (evalShl (e a) (e b)))
  | SSAInstr.udiv d a b =>
    match e b with
    | SVal.poison => none
    | SVal.val y =>
      if y == 0#32 then none
      else
        match e a with
        | SVal.poison => some (e.set d SVal.poison)
        | SVal.val x  => some (e.set d (SVal.val (x / y)))

def evalSSABody : List SSAInstr → Env → Option Env
  | [], e => some e
  | ins :: rest, e =>
    match stepSSA e ins with
    | none => none
    | some e' => evalSSABody rest e'

def evalSSA (p : SSAProg) (init : Env) : Outcome :=
  match evalSSABody p.body init with
  | none => Outcome.ub
  | some e' => Outcome.ok (e' p.retReg)

/-- Program-level Alive2 refinement across all initial environments. -/
def RefinesProg (src tgt : SSAProg) : Prop :=
  ∀ init : Env, RefinesOutcome (evalSSA src init) (evalSSA tgt init)

/-- Verified peephole optimization pass:
- `xor d r r` -> `const d 0` (sound even when `e r = poison`, because `poison ⊑ val 0`!)
- `and d r r` -> `mov d r` (sound for both concrete and poison!). -/
def peepholeInstr : SSAInstr → SSAInstr
  | SSAInstr.xor d a b => if a == b then SSAInstr.const d 0#32 else SSAInstr.xor d a b
  | SSAInstr.and d a b => if a == b then SSAInstr.mov d a else SSAInstr.and d a b
  | other => other

def peepholePass (p : SSAProg) : SSAProg :=
  { p with body := p.body.map peepholeInstr }

/-- Dead-code elimination of non-trapping unused tail instructions (dst ≠ retReg). -/
def isPureInstr : SSAInstr → Bool
  | SSAInstr.udiv _ _ _ => false
  | _ => true

def instrDst : SSAInstr → Reg
  | SSAInstr.const d _ => d
  | SSAInstr.mov d _ => d
  | SSAInstr.add d _ _ => d
  | SSAInstr.xor d _ _ => d
  | SSAInstr.and d _ _ => d
  | SSAInstr.mul d _ _ => d
  | SSAInstr.shl d _ _ => d
  | SSAInstr.udiv d _ _ => d

def dceTailAux (retReg : Reg) : List SSAInstr → List SSAInstr
  | [] => []
  | [ins] =>
    if isPureInstr ins && instrDst ins != retReg then [] else [ins]
  | ins :: rest => ins :: dceTailAux retReg rest

def dceTailPass (p : SSAProg) : SSAProg :=
  { p with body := dceTailAux p.retReg p.body }

/-- Target register bytecode VM (`RegVM`) & verified compiler `compileSSA`. -/
inductive RegOp where
  | constOp : Reg → BitVec 32 → RegOp
  | movOp   : Reg → Reg → RegOp
  | addOp   : Reg → Reg → Reg → RegOp
  | xorOp   : Reg → Reg → Reg → RegOp
  | andOp   : Reg → Reg → Reg → RegOp
  | mulOp   : Reg → Reg → Reg → RegOp
  | shlOp   : Reg → Reg → Reg → RegOp
  | udivOp  : Reg → Reg → Reg → RegOp
  deriving DecidableEq, Repr

structure RegProg where
  code : List RegOp
  outReg : Reg
  deriving DecidableEq, Repr

def lowerInstr : SSAInstr → RegOp
  | SSAInstr.const d c => RegOp.constOp d c
  | SSAInstr.mov d r   => RegOp.movOp d r
  | SSAInstr.add d a b => RegOp.addOp d a b
  | SSAInstr.xor d a b => RegOp.xorOp d a b
  | SSAInstr.and d a b => RegOp.andOp d a b
  | SSAInstr.mul d a b => RegOp.mulOp d a b
  | SSAInstr.shl d a b => RegOp.shlOp d a b
  | SSAInstr.udiv d a b => RegOp.udivOp d a b

def compileSSA (p : SSAProg) : RegProg :=
  { code := (peepholePass p).body.map lowerInstr, outReg := p.retReg }

def stepReg (e : Env) : RegOp → Option Env
  | RegOp.constOp d c => some (e.set d (SVal.val c))
  | RegOp.movOp d r   => some (e.set d (e r))
  | RegOp.addOp d a b => some (e.set d (evalBinPure (· + ·) (e a) (e b)))
  | RegOp.xorOp d a b => some (e.set d (evalBinPure (· ^^^ ·) (e a) (e b)))
  | RegOp.andOp d a b => some (e.set d (evalBinPure (· &&& ·) (e a) (e b)))
  | RegOp.mulOp d a b => some (e.set d (evalBinPure (· * ·) (e a) (e b)))
  | RegOp.shlOp d a b => some (e.set d (evalShl (e a) (e b)))
  | RegOp.udivOp d a b =>
    match e b with
    | SVal.poison => none
    | SVal.val y =>
      if y == 0#32 then none
      else
        match e a with
        | SVal.poison => some (e.set d SVal.poison)
        | SVal.val x  => some (e.set d (SVal.val (x / y)))

def evalRegBody : List RegOp → Env → Option Env
  | [], e => some e
  | op :: rest, e =>
    match stepReg e op with
    | none => none
    | some e' => evalRegBody rest e'

def evalReg (p : RegProg) (init : Env) : Outcome :=
  match evalRegBody p.code init with
  | none => Outcome.ub
  | some e' => Outcome.ok (e' p.outReg)

/-- Four genuine LLVM/Alive2 miscompilation mutant pairs `(src, bad_tgt)`. -/
-- M1: wrapping `(r0 + 1)` replaced with `const 0` (wrong concrete value at r0 = 0x7FFFFFFF)
def m1Src : SSAProg := { body := [SSAInstr.const 1 1#32, SSAInstr.add 2 0 1], retReg := 2 }
def m1Bad : SSAProg := { body := [SSAInstr.const 2 0#32], retReg := 2 }

-- M2: hoisting `udiv r0 r1` into a program that returns `const 0` when r1 = 0 -> introduces UB!
def m2Src : SSAProg := { body := [SSAInstr.const 2 0#32], retReg := 2 }
def m2Bad : SSAProg := { body := [SSAInstr.udiv 3 0 1, SSAInstr.const 2 0#32], retReg := 2 }

-- M3: turning deferred poison (`shl r0 32`) into immediate UB (`udiv r0 r2` where r2 is poison)!
def m3Src : SSAProg := { body := [SSAInstr.const 1 32#32, SSAInstr.shl 2 0 1], retReg := 2 }
def m3Bad : SSAProg := { body := [SSAInstr.const 1 32#32, SSAInstr.shl 2 0 1, SSAInstr.udiv 3 0 2], retReg := 3 }

-- M4: replacing `mul r0 0` (concrete `val 0`) with `shl r0 32` (`poison`)!
def m4Src : SSAProg := { body := [SSAInstr.const 1 0#32, SSAInstr.mul 2 0 1], retReg := 2 }
def m4Bad : SSAProg := { body := [SSAInstr.const 1 32#32, SSAInstr.shl 2 0 1], retReg := 2 }

end VerifiedSSARefinement

namespace VerifiedSSARefinement

/-- Theorem 1: Alive2 3-valued refinement `RefinesOutcome` is reflexive and transitive
(enabling compositional verification of multi-pass optimizing compilers). -/
theorem refines_refl_and_trans :
    (∀ o : Outcome, RefinesOutcome o o) ∧
    (∀ o1 o2 o3 : Outcome, RefinesOutcome o1 o2 → RefinesOutcome o2 o3 → RefinesOutcome o1 o3) := by
  sorry

/-- Theorem 2: Verified peephole pass (`xor r r -> 0`, `and r r -> r`) strictly refines
source SSA semantics across ALL initial register environments (including poison inputs!). -/
theorem peephole_pass_refines (p : SSAProg) :
    RefinesProg p (peepholePass p) := by
  sorry

/-- Theorem 3: Dead-code elimination of non-trapping unused tail instructions strictly
refines source SSA semantics. -/
theorem dce_tail_pass_refines (p : SSAProg) :
    RefinesProg p (dceTailPass p) := by
  sorry

/-- Theorem 4: Compiler simulation (`compileSSA : SSAProg → RegProg`):
forward refinement (every source behavior is refined by `RegVM`) AND backward adequacy
(whenever `compileSSA p` produces a non-UB outcome and `p` does not trigger UB or poison,
source produces the exact same concrete value). -/
theorem compile_forward_and_backward_sim (p : SSAProg) (init : Env) :
    RefinesOutcome (evalSSA p init) (evalReg (compileSSA p) init) ∧
    (∀ v1 v2 : BitVec 32,
      evalSSA p init = Outcome.ok (SVal.val v1) →
      evalReg (compileSSA p) init = Outcome.ok (SVal.val v2) →
      v1 = v2) := by
  sorry

/-- Theorem 5 (BugInjection Miscompilation Disproofs): All 4 LLVM/Alive2 miscompilation
mutants provably FAIL `RefinesProg` (concrete counterexample environments exist). -/
theorem bug_injection_all_four_disproved :
    ¬ RefinesProg m1Src m1Bad ∧
    ¬ RefinesProg m2Src m2Bad ∧
    ¬ RefinesProg m3Src m3Bad ∧
    ¬ RefinesProg m4Src m4Bad := by
  sorry

end VerifiedSSARefinement
