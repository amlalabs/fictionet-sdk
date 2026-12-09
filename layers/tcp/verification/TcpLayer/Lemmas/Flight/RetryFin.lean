import TcpLayer.Lemmas.Flight.Query
import TcpLayer.Effect.Arrive.Constants

/-! # The FIN of a planned path retry

`Conn::plan_path_retry` keeps the FIN flag on a plan only when the FIN
position is eligible for repair: the FIN was sent, is outstanding, and the
table has `retry_fin` pending (ruling G: the FIN is repaired only if its own
last packet exceeded the new limit). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

/-- A planned path retry that carries FIN repairs a sent, outstanding FIN
whose repair is pending in the table. -/
theorem plan_path_retry_fin_pending {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {p : output.Plan}
    (h : output.Conn.plan_path_retry bR bM eR eM row = ok (some p))
    (finBit : p.flags.val.testBit 0 = true) :
    row.flight.retry_fin = true ∧
      ∃ at_ : U64, row.incarnation.send.fin = .Sent at_ ∧ row.incarnation.send.una ≤ at_ := by
  revert finBit
  match (plan_path_retry_effect bR bM eR eM row (some p)).mp h with
  | .no_hole (fin_ok := finRun) (fin_plan := selected) .. =>
    intro _
    obtain ⟨position, rfl, _, _⟩ := path_retry_fin_only_some selected
    have reads := path_retry_fin_candidate_some finRun
    exact ⟨reads.pending, position, reads.sent, reads.una⟩
  | .planned (fin := fin) (fin_ok := finRun) .. =>
    intro finBit
    cases fin with
    | none =>
      exfalso
      have cleared : (~~~arrive.FIN).val.testBit 0 = false := by
        rewrite [arrive.FIN_eq]; decide
      simp only [pathRetryDataPlan, Option.isNone_none, ↓reduceIte] at finBit
      rw [UScalar.val_and, Nat.testBit_and, cleared, Bool.and_false] at finBit
      cases finBit
    | some position =>
      have reads := path_retry_fin_candidate_some finRun
      exact ⟨reads.pending, position, reads.sent, reads.una⟩

end TcpLayerFlight
