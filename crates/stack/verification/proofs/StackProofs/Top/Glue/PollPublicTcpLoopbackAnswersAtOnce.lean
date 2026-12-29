import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeArenas
import StackProofs.Top.Glue.PollBareIpLoopbackAddress
import TcpLayer.Lemmas.Handshake.Specs.AsksToOpen

/-! # The segments that TCP answers with no reset in the way

A SYN waits for the resets that its pair of ends still owes. A segment with an ACK opens nothing and waits for none. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp TcpLayerTopInv
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- `host` takes the loopback segment `bytes` at time zero at once, as it stands. -/
def AnswersAtOnce (host : AppVecTcpHost) (bytes : Slice U8) : Prop :=
  asks_to_open bytes = ok false ∨
    asks_to_open bytes = ok true ∧ Tcp.resets_before_answer vecTcpMemory host 0#u64
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) bytes = ok (true, host)

/-- The octets of an encoded segment read back as its flags. -/
theorem encode_flags (net : TcpProtoSpec.Network) (s : TcpProtoSpec.Segment) :
    (TcpProtoSpec.parseHeader (TcpProtoSpec.WireRoundTrip.encode net s)).flags = s.header.flags := by
  change TcpProtoSpec.Flags.ofNat (UInt8.ofNat (TcpProtoSpec.WireRoundTrip.flagsByte s.header.flags)).toNat = _
  rw [TcpProtoSpec.WireRoundTrip.u8, Nat.mod_eq_of_lt (TcpProtoSpec.WireRoundTrip.flagsByte_lt _),
    TcpProtoSpec.WireRoundTrip.ofNat_flagsByte]

/-- The octets of an encoded segment read back as its ports. -/
theorem encode_ports (net : TcpProtoSpec.Network) (s : TcpProtoSpec.Segment) :
    (TcpProtoSpec.parseHeader (TcpProtoSpec.WireRoundTrip.encode net s)).srcPort = s.header.srcPort ∧
      (TcpProtoSpec.parseHeader (TcpProtoSpec.WireRoundTrip.encode net s)).dstPort = s.header.dstPort := by
  constructor <;>
  · refine (congrArg UInt16.ofNat (TcpProtoSpec.WireRoundTrip.be16_of _ (UInt16.toNat_lt _))).trans ?_
    exact UInt16.ofNat_toNat

/-- An encoded segment with an ACK reads back with it. -/
theorem encoded_ack {octets : TcpProtoSpec.Bytes} {net : TcpProtoSpec.Network} {s : TcpProtoSpec.Segment}
    (encoding : octets = TcpProtoSpec.WireRoundTrip.encode net s)
    (ack : s.header.flags.ack = true := by with_unfolding_all rfl) :
    (TcpProtoSpec.parseHeader octets).flags.ack = true := by
  rw [encoding, encode_flags, ack]

/-- A segment with an ACK is taken at once. -/
theorem AnswersAtOnce.of_ack {host : AppVecTcpHost} {bytes : Slice U8}
    (ack : (TcpProtoSpec.parseHeader (TcpSegmentRfc.tb bytes.val)).flags.ack = true) : AnswersAtOnce host bytes := by
  obtain ⟨asks, run, opens⟩ := TcpLayerTopHandshakeSpecs.asks_to_open_spec bytes
  cases asks with
  | false => exact .inl run
  | true => exact Bool.noConfusion (ack.symm.trans (opens.mp rfl).2.2.2)

/-- Taken at once, a segment meets the host as it stands. -/
theorem AnswersAtOnce.arrive {host : AppVecTcpHost} {bytes : Slice U8} (atOnce : AnswersAtOnce host bytes)
    {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok bytes)
    (ends : d.endpoints = .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) (protocol : U8) :
    (tcpTakes vecTcpMemory).arrive host 0#u64 (.Upward (.Transport protocol d)) =
      Tcp.arrive_ready vecTcpMemory host 0#u64 (.Upward (.Transport protocol d)) := by
  refine (TcpEffect.takes_arrive_transport_eq protocol d).trans ?_
  rw [data, Std.bind_ok, ends]
  obtain asked | ⟨asked, ready⟩ := atOnce
  · rw [asked, Std.bind_ok, ite_eq_right Bool.false_ne_true]
  · rw [asked, Std.bind_ok, ite_eq_left rfl, ready]
    simp only [Std.bind_ok, uncurry_apply_pair, ↓reduceIte]

end StackGlue.Poll
