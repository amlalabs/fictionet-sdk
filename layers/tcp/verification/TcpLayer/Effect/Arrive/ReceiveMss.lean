import FictionetLayerTcp.Groups.conn_MSS_V4

/-! # `Conn::receive_mss`, the one place proofs read it

`Conn::receive_mss self` selects the local receive MSS from the connection's
network family (`self.incarnation.ends.network`): `conn.MSS_V4` for IPv4 and
`conn.MSS_V6` for IPv6.

`receive_mss_eq` states this exact output and is the only proof that unfolds
`arrive.Conn.receive_mss`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Local receive MSS selected from `self.incarnation.ends.network`:
`conn.MSS_V4` on IPv4 and `conn.MSS_V6` on IPv6. -/
def receiveMss (self : conn.Conn B E) : U64 :=
  match self.incarnation.ends.network with
  | .V4 _ _ => conn.MSS_V4
  | .V6 _ _ => conn.MSS_V6

/-- The effect lemma of `Conn::receive_mss`: returns `receiveMss self` and
changes nothing. -/
theorem receive_mss_eq (self : conn.Conn B E) :
    arrive.Conn.receive_mss iR iM eR eM self = ok (receiveMss self) := by
  unfold arrive.Conn.receive_mss receiveMss
  cases self.incarnation.ends.network <;>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- On an IPv4 connection, `Conn::receive_mss` returns `conn.MSS_V4`. -/
theorem receive_mss_v4_eq {self : conn.Conn B E} {localAddr peerAddr : U32}
    (hnet : self.incarnation.ends.network = .V4 localAddr peerAddr) :
    arrive.Conn.receive_mss iR iM eR eM self = ok conn.MSS_V4 := by
  rw [receive_mss_eq]
  unfold receiveMss
  simp only [hnet]

/-- On an IPv6 connection, `Conn::receive_mss` returns `conn.MSS_V6`. -/
theorem receive_mss_v6_eq {self : conn.Conn B E} {localAddr peerAddr : U128}
    (hnet : self.incarnation.ends.network = .V6 localAddr peerAddr) :
    arrive.Conn.receive_mss iR iM eR eM self = ok conn.MSS_V6 := by
  rw [receive_mss_eq]
  unfold receiveMss
  simp only [hnet]

end TcpEffect
