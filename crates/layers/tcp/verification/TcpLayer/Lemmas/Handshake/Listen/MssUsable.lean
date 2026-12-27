import TcpLayer.Lemmas.Handshake.DeviceMss

/-! # The listener's MSS check on a SYN

A LISTEN row answers a SYN with a reset when the device MSS at the device MTU
leaves no room past the SYN,ACK's option overhead (RFC 9293 section 3.7.1,
`Tcp::syn_would_owe_reset`; crates/layers/tcp/tests/suite/listen_small_device_mtu.rs).
`ListenSynMssUsable` is that check passing.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopHandshakeArriveListenSyn

/-- The listener's MSS guard (`Tcp::syn_would_owe_reset` on a LISTEN row)
passes: the device MSS at `deviceMtu` exceeds the SYN,ACK's option overhead,
the twelve octets of the Timestamps option when the row offers them and the
SYN carries them, else none (RFC 9293 section 3.7.1: MMS_S above the
SYN,ACK's TCP header leaves Eff.snd.MSS room). -/
def ListenSynMssUsable {B E : Type} (deviceMtu : U32) (net : fictionet_proto_tcp.segment.Network)
    (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded) : Prop :=
  (if row.settings.offer_timestamps && decoded.options.timestamps.isSome then 12 else 0) <
    (TcpEffect.deviceMss net deviceMtu).val

/-- At the standalone MTU 0, and above an IP MTU of 52 (IPv4) or 72 (IPv6),
every SYN passes the listener's MSS guard: the device MSS exceeds twelve. -/
theorem listenSynMssUsable_of_valid {B E : Type} (deviceMtu : U32)
    (net : fictionet_proto_tcp.segment.Network) (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (valid : TcpLayerDeviceMss.ValidMssRoomMtu net deviceMtu) :
    ListenSynMssUsable deviceMtu net row decoded := by
  have room := TcpLayerDeviceMss.deviceMss_gt_12_of_valid net deviceMtu valid
  unfold ListenSynMssUsable
  split <;> omega

/-- A SYN failing the listener's MSS guard arrives at a nonzero device MTU:
at MTU 0 the device MSS is the default, above twelve. -/
theorem listenSynMssUsable_ne_zero_of_not {B E : Type} {deviceMtu : U32}
    {net : fictionet_proto_tcp.segment.Network} {row : conn.Conn B E}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (rejected : ¬ ListenSynMssUsable deviceMtu net row decoded) : deviceMtu ≠ 0#u32 := by
  intro zero
  exact rejected (listenSynMssUsable_of_valid deviceMtu net row decoded (Or.inl zero))

end TcpLayerTopHandshakeArriveListenSyn
