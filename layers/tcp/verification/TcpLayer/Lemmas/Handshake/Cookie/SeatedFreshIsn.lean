import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.Cookie.SeatedRow

/-!
# The seated row owes no clock-driven ISS

A cookie connection's ISS is SEG.ACK-1 of the confirmation (RFC 4987 §3.6;
deviation 4 in rfc/tcp/DEVIATIONS.md: not clock-driven). Its <SYN,ACK> is
already sent, so SND.MAX = ISS+1 and `FreshIsnClock` asks nothing of it
(`FreshIsnClock.of_sent`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieSeated

/-- `FreshIsnClock` of a row whose SND.MAX is one past its ISS, at any key and clock. -/
theorem freshIsnClock_of_synAck_sent {B E : Type} {key : Std.Array U8 32#usize}
    {c : conn.Conn B E} {clock : U64}
    (sent : c.incarnation.send.max.val = c.incarnation.send.iss.val + 1) :
    TcpLayerTopInv.FreshIsnClock key c clock :=
  TcpLayerTopInv.FreshIsnClock.of_sent fun same => by
    have := congrArg UScalar.val same
    omega

end TcpLayerCookieSeated
