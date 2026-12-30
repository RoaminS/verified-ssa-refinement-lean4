module
public import VerifiedSSARefinement.BugInjection
public import VerifiedSSARefinement.Proofs

@[expose] public section

namespace VerifiedSSARefinement

theorem strict_chain :
    RefinesOutcome .ub (.ok .poison) ∧
    RefinesOutcome (.ok .poison) (.ok (.val 7#32)) ∧
    ¬ RefinesOutcome (.ok (.val 7#32)) (.ok .poison) :=
  ⟨True.intro, True.intro, fun h => h⟩

theorem strict_peephole :
    ∃ p : SSAProg, ∃ e : Env,
      evalSSA p e = .ok .poison ∧ evalSSA (peepholePass p) e = .ok (.val 0#32) :=
  ⟨⟨[.xor 1 0 0], 1⟩, fun _ => .poison, rfl, rfl⟩

theorem changed_dead_tail :
    ∃ p : SSAProg, (dceTailPass p).body = [.const 1 9#32] ∧
      p.body.length = 2 ∧ evalSSA p zeroEnv = .ok (.val 9#32) ∧
      evalSSA (dceTailPass p) zeroEnv = .ok (.val 9#32) :=
  ⟨⟨[.const 1 9#32, .shl 2 0 1], 1⟩, rfl, rfl, rfl, rfl⟩

theorem retained_trap :
    ∃ p : SSAProg, (dceTailPass p).body = [.udiv 2 0 1] ∧
      evalSSA (dceTailPass p) zeroEnv = .ub :=
  ⟨⟨[.udiv 2 0 1], 0⟩, rfl, rfl⟩

theorem concrete_both_sides :
    ∃ p : SSAProg, ∃ e : Env, ∃ v : BitVec 32,
      evalSSA p e = .ok (.val v) ∧ evalReg (compileSSA p) e = .ok (.val v) ∧
      (peepholePass p).body ≠ p.body :=
  ⟨⟨[.and 1 0 0, .const 2 2#32, .udiv 3 1 2], 3⟩,
    zeroEnv.set 0 (.val 15#32), 7#32, rfl, rfl, by decide⟩

end VerifiedSSARefinement
