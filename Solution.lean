module
public import VerifiedSSARefinement

@[expose] public section

namespace VerifiedSSARefinement

/-- Theorem 1: Alive2 3-valued refinement `RefinesOutcome` is reflexive and transitive
(enabling compositional verification of multi-pass optimizing compilers). -/
theorem refines_refl_and_trans :
    (∀ o : Outcome, RefinesOutcome o o) ∧
    (∀ o1 o2 o3 : Outcome, RefinesOutcome o1 o2 → RefinesOutcome o2 o3 → RefinesOutcome o1 o3) := by
  exact ⟨outcome_refl, outcome_trans⟩

/-- Theorem 2: Verified peephole pass (`xor r r -> 0`, `and r r -> r`) refines
source SSA semantics across ALL initial register environments (including poison inputs!). -/
theorem peephole_pass_refines (p : SSAProg) :
    RefinesProg p (peepholePass p) := by
  exact peephole_correct p

/-- Theorem 3: Dead-code elimination of non-trapping unused tail instructions refines
 source SSA semantics. -/
theorem dce_tail_pass_refines (p : SSAProg) :
    RefinesProg p (dceTailPass p) := by
  exact dce_correct p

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
  exact compiler_correct p init

/-- Theorem 5 (BugInjection Miscompilation Disproofs): All 4 constructed miscompilation
mutants provably FAIL `RefinesProg` (concrete counterexample environments exist). -/
theorem bug_injection_all_four_disproved :
    ¬ RefinesProg m1Src m1Bad ∧
    ¬ RefinesProg m2Src m2Bad ∧
    ¬ RefinesProg m3Src m3Bad ∧
    ¬ RefinesProg m4Src m4Bad := by
  exact reject_all

end VerifiedSSARefinement
