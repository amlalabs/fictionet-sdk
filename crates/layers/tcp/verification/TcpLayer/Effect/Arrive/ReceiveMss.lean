import FictionetLayerTcp.Groups.arrive_Conn_receive_mss

/-! # `Conn::receive_mss`, the one place proofs read it

`receive_mss` returns the row's local advertised MSS (`incarnation.agreed.receive_mss`).
`receive_mss_eq` is the only proof that unfolds `fictionet_layer_tcp.arrive.Conn.receive_mss`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Conn::receive_mss` reads `self.incarnation.agreed.receive_mss`. -/
theorem receive_mss_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) :
    arrive.Conn.receive_mss iR iM eR eM self = ok self.incarnation.agreed.receive_mss := rfl

end TcpEffect
