module
public import Http1Engine.Effect.Http1.Emit
import all FictionetEngineHttp1.Groups.rules_Http1_tick
@[expose] public section

/-! # Effect lemma for `rules.Http1.tick` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact run relation of `rules.Http1.tick`. -/
inductive TickRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | body (w : Sending) (hw : s.write = .Body w)
      (hemit : rules.Http1.emit aR aM cB hH kK cC
        { s with write := .Body { w with waiting := none } } (Event.BodyMayProceed w.number) = ok s')
  | other (hnb : ∀ w, s.write ≠ .Body w) (hs' : s' = s)

/-- Two-way effect lemma for `rules.Http1.tick`. -/
theorem tick_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.tick aR aM cB hH kK cC s = ok s' ↔ TickRun aR aM cB hH kK cC s s' := by
  unfold rules.Http1.tick
  constructor
  · intro h
    cases hw : s.write with
    | Body w => rw [hw] at h; exact .body w hw h
    | Ready | Ended =>
      rw [hw] at h
      exact .other (fun _ hc => by rw [hw] at hc; cases hc) (ok_eq_ok.mp h).symm
  · intro h
    cases h with
    | body w hw hemit => simp [hw, hemit]
    | other hnb hs' =>
      cases hw : s.write with
      | Body w => exact absurd hw (hnb w)
      | Ready | Ended => simp [hs']

theorem tick_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : rules.Http1.tick aR aM cB hH kK cC s = ok s') :
    s' = s ∨ ∃ w, s.write = .Body w ∧
      rules.Http1.emit aR aM cB hH kK cC
        { s with write := .Body { w with waiting := none } } (Event.BodyMayProceed w.number) = ok s' := by
  cases (tick_iff aR aM cB hH kK cC s s').mp h with
  | body w hw hemit => exact Or.inr ⟨w, hw, hemit⟩
  | other _ hs' => exact Or.inl hs'

end Http1EngineRuns
