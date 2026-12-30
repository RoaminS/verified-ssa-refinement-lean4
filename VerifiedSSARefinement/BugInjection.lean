module
public import VerifiedSSARefinement.Model

@[expose] public section

namespace VerifiedSSARefinement

def zeroEnv : Env := fun _ => .val 0#32

def maxSignedEnv : Env := zeroEnv.set 0 (.val 0x7fffffff#32)

theorem m1_results :
    evalSSA m1Src maxSignedEnv = .ok (.val 0x80000000#32) ∧
    evalSSA m1Bad maxSignedEnv = .ok (.val 0#32) := ⟨rfl, rfl⟩

theorem m2_results :
    evalSSA m2Src zeroEnv = .ok (.val 0#32) ∧
    evalSSA m2Bad zeroEnv = .ub := ⟨rfl, rfl⟩

theorem m3_results :
    evalSSA m3Src zeroEnv = .ok .poison ∧
    evalSSA m3Bad zeroEnv = .ub := ⟨rfl, rfl⟩

theorem m4_results :
    evalSSA m4Src zeroEnv = .ok (.val 0#32) ∧
    evalSSA m4Bad zeroEnv = .ok .poison := ⟨rfl, rfl⟩

theorem reject_add : ¬ RefinesProg m1Src m1Bad := by
  intro h
  have bad := h maxSignedEnv
  rw [m1_results.1, m1_results.2] at bad
  exact (by decide : (0x80000000#32 : BitVec 32) ≠ 0#32) bad

theorem reject_speculation : ¬ RefinesProg m2Src m2Bad := by
  intro h
  have bad := h zeroEnv
  rw [m2_results.1, m2_results.2] at bad
  exact bad

theorem reject_poison_trap : ¬ RefinesProg m3Src m3Bad := by
  intro h
  have bad := h zeroEnv
  rw [m3_results.1, m3_results.2] at bad
  exact bad

theorem reject_shift : ¬ RefinesProg m4Src m4Bad := by
  intro h
  have bad := h zeroEnv
  rw [m4_results.1, m4_results.2] at bad
  exact bad

theorem reject_all :
    ¬ RefinesProg m1Src m1Bad ∧ ¬ RefinesProg m2Src m2Bad ∧
    ¬ RefinesProg m3Src m3Bad ∧ ¬ RefinesProg m4Src m4Bad :=
  ⟨reject_add, reject_speculation, reject_poison_trap, reject_shift⟩

end VerifiedSSARefinement
