import TcpLayer.Lemmas.Handshake.SynRecv.Take

/-!
# `arrive_row_with_mtu` on the seated row

`seated_arrive_row_with`: on a SYN-RECEIVED row at its own clock, with no
timer due, `arrive_row_with_mtu` is the SYN-RECEIVED dispatch `arrive_open_with`, and what waits starts to wait.
The seated cookie row's arrivals (the <ACK>, `Path/Arrival.lean`; the window
probe, `Probe/Arrival.lean`) read it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieSeatedAck

/-- On the seated row at its own clock, with no timer due, `arrive_row_with_mtu`
is `arrive_open_with` (the SYN-RECEIVED dispatch), and what waits starts to wait. -/
theorem seated_arrive_row_with {mtu : U32} {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (key : Std.Array U8 32#usize) {micros : Std.U64}
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce twOffers : Bool) (now : U64)
    (st : c.incarnation.state = .SynReceived) (clock : c.now = now)
    (hwake : ¬ (c.incarnation.timers.wake ≤ now ∧ c.incarnation.timers.wake < seq.FAR)) :
    arrive_row_with_mtu iR iM eR eM c key micros decoded sg bytes net sp dp ce twOffers now mtu =
      TcpEffect.thenWaits (arrive.Conn.arrive_open_with iR iM eR eM c decoded sg bytes ce twOffers) := by
  rw [TcpLayerTopHandshakeSynRecvTake.arrive_row_with_synReceived_quiet_spec iR iM eR eM c key
    decoded sg bytes net sp dp ce twOffers now st hwake,
    TcpLayerTopHandshakeSynRecvTake.now_step_idem c now (by rw [clock])]

end TcpLayerCookieSeatedAck
