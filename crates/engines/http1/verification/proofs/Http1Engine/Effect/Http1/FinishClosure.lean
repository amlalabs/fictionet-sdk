module
public import Http1Engine.Effect.Http1.Close
import all FictionetEngineHttp1.Groups.rules_Http1_finish_closure
@[expose] public section

/-! # Effect lemma for `rules.Http1.finish_closure` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact run relation of `rules.Http1.finish_closure`. -/
inductive FinishClosureRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (waited : Bool) : Prop where
  | close (hpe : (s.connection.peer_ended || waited) = true) (hw : s.write = .Ended)
      (hcl : rules.Http1.close aR aM cB hH kK cC s = ok s')
  | keep (hnot : ¬ ((s.connection.peer_ended || waited) = true ∧ s.write = .Ended)) (hs' : s' = s)

/-- Two-way effect lemma for `rules.Http1.finish_closure`. -/
theorem finish_closure_iff {waited : Bool} (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.finish_closure aR aM cB hH kK cC s waited = ok s' ↔
      FinishClosureRun aR aM cB hH kK cC s s' waited := by
  unfold rules.Http1.finish_closure
  constructor
  · intro h
    cases hw : s.write with
    | Ended =>
      rw [hw] at h; simp only [bind_ok, uncurry_apply_pair, Bool.and_true] at h
      cases hpe : (s.connection.peer_ended || waited) with
      | true =>
        rw [hpe] at h; simp only [↓reduceIte] at h
        have hsw : ({ s with write := Write.Ended } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by
          rw [← hw]
        rw [hsw] at h
        exact .close hpe hw h
      | false =>
        rw [hpe] at h; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
        exact .keep (by simp [hpe]) (by rw [← h, ← hw])
    | Ready | Body _ =>
      rw [hw] at h; simp only [bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
      exact .keep (by simp [hw]) (by rw [← h, ← hw])
  · intro h
    cases h with
    | close hpe hw hcl =>
      have hsw : ({ s with write := Write.Ended } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by
        rw [← hw]
      simp [hw, hpe, hsw, hcl]
    | keep hnot hs' =>
      cases hw : s.write with
      | Ready | Body _ =>
        simp [hs']
        rw [← hw]
      | Ended =>
        have hpe : (s.connection.peer_ended || waited) = false := by
          cases e : (s.connection.peer_ended || waited)
          · rfl
          · exact absurd ⟨e, hw⟩ hnot
        simp [hpe, hs']
        rw [← hw]

theorem finish_closure_core {waited : Bool} (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.finish_closure aR aM cB hH kK cC s waited) fun s' =>
      s' = s ∨ ClosePost s s' := by
  intro s' h
  cases (finish_closure_iff aR aM cB hH kK cC s s').mp h with
  | close _ _ hcl => exact Or.inr (close_core aR aM cB hH kK cC s s' hcl)
  | keep _ hs' => exact Or.inl hs'

end Http1EngineRuns
