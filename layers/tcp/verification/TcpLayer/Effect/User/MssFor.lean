import FictionetLayerTcp

/-! # `Conn::mss_for`, the one place proofs read it

The MSS pair a row starts with on `network`: the largest segment it
receives (`MSS_V4`, `MSS_V6`) and the send MSS it assumes until the peer
says otherwise (`DEFAULT_MSS_V4`, `DEFAULT_MSS_V6`, RFC 9293 section
3.7.1).

`mss_for_eq` states the pair as `mssFor`. It is the only proof that unfolds
`user.Conn.mss_for`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The receive and send MSS a row starts with on `network`. -/
def mssFor (network : fictionet_proto_tcp.segment.Network) : U64 × U64 :=
  match network with
  | .V4 _ _ => (conn.MSS_V4, conn.DEFAULT_MSS_V4)
  | .V6 _ _ => (conn.MSS_V6, conn.DEFAULT_MSS_V6)

theorem mss_for_eq (network : fictionet_proto_tcp.segment.Network) :
    user.Conn.mss_for iR iM eR eM network = ok (mssFor network) := by
  unfold user.Conn.mss_for mssFor
  cases network <;> rfl

end TcpEffect
