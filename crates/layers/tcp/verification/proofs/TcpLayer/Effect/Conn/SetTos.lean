import FictionetLayerTcp.Groups.conn_Conn_set_tos
import TcpLayer.Effect.Conn.Unblocked

/-! # `Conn::set_tos`, the one place proofs read it

Sets the per-connection Diffserv / TOS octet (RFC 9293 section 3.9.1.9,
MUST-48), masking the low two ECN bits (RFC 3168), and lets a deferred row
try again. Before the connection is synchronized the octet is its listener's
too (`listenerTos`).

`set_tos_eq` is the only proof that unfolds `conn.Conn.set_tos`; every other
proof rewrites with it. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace TcpEffect

open fictionet_layer_tcp in
/-- The octet of the listener after `Conn::set_tos`. -/
def listenerTos {B E : Type} (row : conn.Conn B E) (tos : U8) : U8 :=
  match row.incarnation.state with
  | .Closed | .Listen | .SynSent | .SynReceived => tos &&& 252#u8
  | _ => row.settings.listener_tos

end TcpEffect

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::set_tos`. -/
theorem conn.Conn.set_tos_eq {B E : Type} (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (tos : U8) :
    conn.Conn.set_tos bR bM eR eM row tos = (do
      let refreshed ← conn.Conn.refresh_cold_mask bR bM eR eM
        { row with settings.tos := tos &&& 252#u8, settings.listener_tos := TcpEffect.listenerTos row tos }
      ok (TcpEffect.clearDeferredRow refreshed)) := by
  simp only [conn.Conn.set_tos, TcpEffect.unblocked_eq, TcpEffect.listenerTos, lift, bind_ok]
  cases state : row.incarnation.state <;> simp [← state]

end fictionet_layer_tcp
