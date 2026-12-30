module
public import VerifiedSSARefinement.Model

@[expose] public section

namespace VerifiedSSARefinement

/-- A concrete value is stable under refinement. -/
def RefinesVal (x y : SVal) : Prop := x = .poison ∨ x = y

def RefinesEnv (s t : Env) : Prop := ∀ r, RefinesVal (s r) (t r)

/-- A trap on the left imposes no obligation. -/
def RefinesState (s t : Option Env) : Prop :=
  ∀ e, s = some e → ∃ f, t = some f ∧ RefinesEnv e f

theorem concrete_fixed {x : BitVec 32} {y : SVal}
    (h : RefinesVal (.val x) y) : y = .val x := by
  rcases h with h | h
  · contradiction
  · exact h.symm

theorem refine_write {s t : Env} (h : RefinesEnv s t) (d : Reg)
    {x y : SVal} (v : RefinesVal x y) :
    RefinesState (some (s.set d x)) (some (t.set d y)) := by
  intro e he
  cases he
  refine ⟨_, rfl, ?_⟩
  intro k
  unfold Env.set
  split
  · exact v
  · exact h k

theorem refine_bin (f : BitVec 32 → BitVec 32 → BitVec 32)
    {a b c d : SVal} (ha : RefinesVal a c) (hb : RefinesVal b d) :
    RefinesVal (evalBinPure f a b) (evalBinPure f c d) := by
  rcases ha with ha | ha
  · subst a
    exact Or.inl rfl
  rcases hb with hb | hb
  · subst b
    cases a <;> exact Or.inl rfl
  · rw [ha, hb]
    exact Or.inr rfl

theorem refine_shift {a b c d : SVal} (ha : RefinesVal a c) (hb : RefinesVal b d) :
    RefinesVal (evalShl a b) (evalShl c d) := by
  rcases ha with ha | ha
  · subst a
    exact Or.inl rfl
  rcases hb with hb | hb
  · subst b
    cases a <;> exact Or.inl rfl
  · rw [ha, hb]
    exact Or.inr rfl

theorem trap_left (t : Option Env) : RefinesState none t := by
  intro e he
  contradiction

theorem refine_step {s t : Env} (h : RefinesEnv s t) (i : SSAInstr) :
    RefinesState (stepSSA s i) (stepSSA t i) := by
  cases i with
  | const d k => exact refine_write h d (Or.inr rfl)
  | mov d a => exact refine_write h d (h a)
  | add d a b => exact refine_write h d (refine_bin (· + ·) (h a) (h b))
  | xor d a b => exact refine_write h d (refine_bin (· ^^^ ·) (h a) (h b))
  | and d a b => exact refine_write h d (refine_bin (· &&& ·) (h a) (h b))
  | mul d a b => exact refine_write h d (refine_bin (· * ·) (h a) (h b))
  | shl d a b => exact refine_write h d (refine_shift (h a) (h b))
  | udiv d a b =>
    have hb := h b
    cases eb : s b with
    | poison =>
      rw [stepSSA, eb]
      exact trap_left _
    | val y =>
      rw [eb] at hb
      simp only [stepSSA, eb, concrete_fixed hb]
      split
      · exact trap_left _
      · have ha := h a
        cases ea : s a with
        | val x =>
          rw [ea] at ha
          rw [concrete_fixed ha]
          exact refine_write h d (Or.inr rfl)
        | poison =>
          cases t a <;> exact refine_write h d (Or.inl rfl)

theorem refine_optimized_step {s t : Env} (h : RefinesEnv s t) (i : SSAInstr) :
    RefinesState (stepSSA s i) (stepSSA t (peepholeInstr i)) := by
  cases i with
  | xor d a b =>
    rw [peepholeInstr]
    split
    · rename_i hab
      have eq : a = b := by simpa using hab
      subst b
      apply refine_write h d
      cases s a with
      | poison => exact Or.inl rfl
      | val x =>
        apply Or.inr
        change SVal.val (x ^^^ x) = .val 0#32
        simp
    · exact refine_step h (.xor d a b)
  | and d a b =>
    rw [peepholeInstr]
    split
    · rename_i hab
      have eq : a = b := by simpa using hab
      subst b
      apply refine_write h d
      have ha := h a
      cases ea : s a with
      | poison => exact Or.inl rfl
      | val x =>
        rw [ea] at ha
        change RefinesVal (.val (x &&& x)) (t a)
        simpa using ha
    · exact refine_step h (.and d a b)
  | const d k => exact refine_step h (.const d k)
  | mov d a => exact refine_step h (.mov d a)
  | add d a b => exact refine_step h (.add d a b)
  | mul d a b => exact refine_step h (.mul d a b)
  | shl d a b => exact refine_step h (.shl d a b)
  | udiv d a b => exact refine_step h (.udiv d a b)

theorem refine_body (code : List SSAInstr) {s t : Env} (h : RefinesEnv s t) :
    RefinesState (evalSSABody code s) (evalSSABody (code.map peepholeInstr) t) := by
  induction code generalizing s t with
  | nil =>
    intro e he
    cases he
    exact ⟨t, rfl, h⟩
  | cons i rest ih =>
    rw [List.map_cons, evalSSABody, evalSSABody]
    cases hs : stepSSA s i with
    | none => exact trap_left _
    | some e =>
      obtain ⟨f, hf, hef⟩ := refine_optimized_step h i e hs
      rw [hf]
      exact ih hef

def observe (r : Reg) (st : Option Env) : Outcome :=
  match st with
  | none => .ub
  | some e => .ok (e r)

theorem refine_observe (r : Reg) {s t : Option Env} (h : RefinesState s t) :
    RefinesOutcome (observe r s) (observe r t) := by
  cases s with
  | none => exact True.intro
  | some e =>
    obtain ⟨f, rfl, hef⟩ := h e rfl
    change RefinesOutcome (.ok (e r)) (.ok (f r))
    rcases hef r with he | he
    · rw [he]
      exact True.intro
    · rw [he]
      cases f r with
      | poison => exact True.intro
      | val x => exact Eq.refl x

end VerifiedSSARefinement
