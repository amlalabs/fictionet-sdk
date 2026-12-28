import FictionetLayerTcp.Groups.alive_Conn_end_probes
import Library

/-! # `Conn::end_probes`, the one place proofs read it

The probes of a closed window are over: the next closed window starts with the RTO, and no probe is
owed (`probesEnded`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row with its window's probes over. -/
def probesEnded (row : conn.Conn B E) : conn.Conn B E :=
  { row with incarnation.retrans := { row.incarnation.retrans with probe_ms := 0#u64, probe_owed := .No } }

/-- The effect lemma of `end_probes`, the only proof that unfolds it. -/
theorem end_probes_eq (row : conn.Conn B E) :
    alive.Conn.end_probes iR iM eR eM row = ok (probesEnded row) := by
  unfold alive.Conn.end_probes probesEnded
  rfl

end TcpEffect
