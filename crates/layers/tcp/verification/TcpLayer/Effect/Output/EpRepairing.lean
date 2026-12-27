import FictionetLayerTcp.Groups.output_Conn_ep_repairing

/-! # `Conn::ep_repairing`, the one place proofs read it

`ep_repairing` decides whether the current recovery episode reserves the round
for owed repairs: partial repair mode with either a partial ACK seen or the
first retransmission pending.

`ep_repairing_spec` states this equation directly as `episodeRepairing`. This
is the only file that unfolds `output.Conn.ep_repairing`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The conditions that reserve the recovery round for owed repairs. -/
def episodeRepairing (c : conn.Conn B E) : Bool :=
  (match c.incarnation.congestion.repair with | .Partial => true | .Sack => false) &&
    ((match c.incarnation.send_cold.ep_partial with | .NotYet => false | .Seen => true) ||
     (match c.incarnation.resend with | .First => true | .No | .Lost => false))

/-- The effect lemma of `ep_repairing`, the only proof that unfolds it. -/
theorem ep_repairing_spec (c : conn.Conn B E) :
    output.Conn.ep_repairing iR iM eR eM c = ok (episodeRepairing c) := by
  cases hr : c.incarnation.congestion.repair <;>
    cases hp : c.incarnation.send_cold.ep_partial <;>
    cases hs : c.incarnation.resend <;>
    simp [output.Conn.ep_repairing, episodeRepairing, hr, hp, hs, bind_ok]

theorem episodeRepairing_eq_true (c : conn.Conn B E) :
    episodeRepairing c = true ↔ c.incarnation.congestion.repair = .Partial ∧
      (c.incarnation.send_cold.ep_partial = .Seen ∨ c.incarnation.resend = .First) := by
  cases hr : c.incarnation.congestion.repair <;>
    cases hp : c.incarnation.send_cold.ep_partial <;>
    cases hs : c.incarnation.resend <;>
    simp [episodeRepairing, hr, hp, hs]

end TcpEffect
