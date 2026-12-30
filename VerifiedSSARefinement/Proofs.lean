module
public import VerifiedSSARefinement.Semantics

@[expose] public section

namespace VerifiedSSARefinement

theorem outcome_refl (o : Outcome) : RefinesOutcome o o := by
  rcases o with (x | _) | _ <;> simp [RefinesOutcome]

theorem outcome_trans (a b c : Outcome)
    (hab : RefinesOutcome a b) (hbc : RefinesOutcome b c) : RefinesOutcome a c := by
  rcases a with (x | _) | _ <;> rcases b with (y | _) | _ <;>
    rcases c with (z | _) | _ <;> simp [RefinesOutcome] at *
  grind

theorem peephole_correct (p : SSAProg) : RefinesProg p (peepholePass p) := by
  intro e
  have he : RefinesEnv e e := fun _ => Or.inr rfl
  exact refine_observe p.retReg (refine_body p.body he)

theorem pure_write (e : Env) (i : SSAInstr) (h : isPureInstr i = true) :
    ∃ v, stepSSA e i = some (e.set (instrDst i) v) := by
  cases i <;> first | exact ⟨_, rfl⟩ | simp [isPureInstr] at h

theorem tail_correct (r : Reg) (code : List SSAInstr) (e : Env) :
    observe r (evalSSABody (dceTailAux r code) e) = observe r (evalSSABody code e) := by
  induction code generalizing e with
  | nil => rfl
  | cons i rest ih =>
    cases rest with
    | nil =>
      rw [dceTailAux]
      split
      · rename_i h
        have hp : isPureInstr i = true ∧ instrDst i ≠ r := by simpa using h
        obtain ⟨v, hv⟩ := pure_write e i hp.1
        simp [evalSSABody, hv, observe, Env.set, Ne.symm hp.2]
      · rfl
    | cons j rest =>
      have eq : dceTailAux r (i :: j :: rest) = i :: dceTailAux r (j :: rest) := rfl
      rw [eq, evalSSABody, evalSSABody]
      cases stepSSA e i with
      | none => rfl
      | some f => exact ih f

theorem dce_correct (p : SSAProg) : RefinesProg p (dceTailPass p) := by
  intro e
  change RefinesOutcome (observe p.retReg (evalSSABody p.body e))
    (observe p.retReg (evalSSABody (dceTailAux p.retReg p.body) e))
  rw [tail_correct]
  exact outcome_refl _

theorem lower_step (e : Env) (i : SSAInstr) : stepReg e (lowerInstr i) = stepSSA e i := by
  cases i <;> rfl

theorem lower_body (code : List SSAInstr) (e : Env) :
    evalRegBody (code.map lowerInstr) e = evalSSABody code e := by
  induction code generalizing e with
  | nil => rfl
  | cons i rest ih =>
    rw [List.map_cons, evalRegBody, evalSSABody, lower_step]
    cases stepSSA e i with
    | none => rfl
    | some f => exact ih f

theorem compile_exact (p : SSAProg) (e : Env) :
    evalReg (compileSSA p) e = evalSSA (peepholePass p) e := by
  change observe p.retReg (evalRegBody ((peepholePass p).body.map lowerInstr) e) =
    observe p.retReg (evalSSABody (peepholePass p).body e)
  rw [lower_body]

theorem compiler_correct (p : SSAProg) (init : Env) :
    RefinesOutcome (evalSSA p init) (evalReg (compileSSA p) init) ∧
    (∀ v1 v2 : BitVec 32,
      evalSSA p init = Outcome.ok (SVal.val v1) →
      evalReg (compileSSA p) init = Outcome.ok (SVal.val v2) →
      v1 = v2) := by
  rw [compile_exact]
  have h := peephole_correct p init
  refine ⟨h, ?_⟩
  intro v1 v2 h1 h2
  rw [h1, h2] at h
  exact h

end VerifiedSSARefinement
