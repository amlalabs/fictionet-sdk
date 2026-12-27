import FictionetLayerTcp.Groups.arrive_Conn_returns_to_listen
import TcpLayer.Effect.Arrive.ReturnsToListen
import FictionetLayerTcp.Groups.alive_Conn_half_open_passive

/-! # `Conn::half_open_passive`, the one place proofs read it

A listener's half-open connection: in SYN-RECEIVED, and one that goes back
to LISTEN when it fails (RFC 9293 section 3.10.7.4, `returnsToListen`).
Nothing changes. `half_open_passive_eq` is the only proof that unfolds
`alive.Conn.half_open_passive`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp TcpLayerReturnsToListen

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether the row is in SYN-RECEIVED. -/
def inSynReceived (row : conn.Conn B E) : Bool :=
  match row.incarnation.state with
  | .SynReceived => true
  | _ => false

/-- The answer of `half_open_passive`. -/
def halfOpenPassive (row : conn.Conn B E) : Bool :=
  inSynReceived row && returnsToListen row

/-- The effect lemma of `Conn::half_open_passive`: it answers `halfOpenPassive`
and changes nothing. -/
theorem half_open_passive_eq (row : conn.Conn B E) :
    alive.Conn.half_open_passive iR iM eR eM row = ok (halfOpenPassive row) := by
  unfold alive.Conn.half_open_passive halfOpenPassive inSynReceived
  cases row.incarnation.state <;> simp only [bind_ok, returns_to_listen_eq, returnsToListen,
    openedPassive, noFin] <;> rfl

/-- A half-open passive row is in SYN-RECEIVED and goes back to LISTEN. -/
theorem halfOpenPassive_iff (row : conn.Conn B E) :
    halfOpenPassive row = true ↔
      row.incarnation.state = .SynReceived ∧ returnsToListen row = true := by
  unfold halfOpenPassive inSynReceived
  cases row.incarnation.state <;> simp

end TcpEffect
