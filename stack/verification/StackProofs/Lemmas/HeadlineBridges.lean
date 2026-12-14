import RfcFormTcpInPlace
import LayerJoin
import FictionetLayerLink
import LinkLayer.Effect.ArriveOutcomes
import RfcFormLinkReading
import IpLayer.Top.Pads
import IpLayer.Top.Rfc.Reasm6Delivers
import UdpLayer.Top.CallForm
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap
import TcpLayer.Top.CallForm.ReportClosed
import TcpLayer.Top.CallForm.TcpMeetsRfc
import TcpLayer.Lemmas.Phases.PrepareStep
import TcpLayer.Top.Phases.PhaseFourTimers
import TcpLayer.Top.Assembly.Discharges.ArrivePhaseOnePlus
import TcpLayer.Top.Assembly.Discharges.RowEmitPlusResidualOfMinimal
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import TcpLayer.Top.Assembly.Discharges.TimerRowUnsentPlusOfMinimal

/-! # Whole-stack bridges: layer abbreviations and cross-layer facts

The layer abbreviations the whole-stack composition uses and the facts it
needs between layers, each from the translated code or a layer's own
library: IP's records are always routed to a protocol, Link never holds an
arrival, IP's upward refusal relation is the transports' pair relation, the
transports' downward units have the length they ask for, and the four
layers' header bounds fit a `usize`. -/

open Aeneas Aeneas.Std Result
open fictionet_core
open Machines Machines.Calls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackHeadlineJoin

/-! ## Section 1: Cross-layer compatibility bridges -/

/-- The translated `Routed` instance on IP's upward records (`Up (Datagram _) (Errored _)`). -/
abbrev ipUpRouted :=
  fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted
    (fictionet_interface_datagrams.Datagram (Slice U8))
    (fictionet_interface_datagrams.Errored (Slice U8))

/-- `ipUpRouted.protocol` always returns `ok n`. -/
theorem ipUpRouted_total
    (x : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) :
    ∃ n : U8, ipUpRouted.protocol x = ok n := by
  cases x with
  | Upward u =>
    cases u with
    | Transport p _ => exact ⟨p, rfl⟩
    | Error p _ => exact ⟨p, rfl⟩
  | ProbeDue p _ => exact ⟨p, rfl⟩

/-- `Link.arrive` never answers `Arrival.Held`: the Link owner's
`LinkEffect.arrive_ne_held`. -/
theorem link_arrive_ne_held {M A N O N6 R6 D6 Ow OU : Type}
    (mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 Ow OU)
    (t : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU)
    (now : U64) (b : fictionet_interface_frames.Wire (Slice U8))
    (t' : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU) :
    (fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
      mem).arrive t now b ≠ ok (.Held, t') :=
  LinkEffect.arrive_ne_held mem t t' now b

/-- IP's `ipBackUp` coincides with `pairBack` of the shared transport refusal relation
(`TcpProtoSpec.HostCalls.tcpBack` = `Udp.Host.udpBack`). -/
theorem ipBackUp_eq_pairBack :
    RfcFormIpReading.ipBackUp = pairBack TcpProtoSpec.HostCalls.tcpBack := by
  funext why x
  apply propext
  cases why with
  | Neither b' =>
    simp [RfcFormIpReading.ipBackUp, pairBack]
  | Refused pu =>
    cases pu with
    | mk dg =>
      simp [RfcFormIpReading.ipBackUp, pairBack, TcpProtoSpec.HostCalls.tcpBack]

theorem udpReading_down_len
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (octets : List U8)
    (o : Udp.Host.ToIp) (h : Udp.Host.udpReading.down (.unit rq octets) o) :
    octets.length = rq.payload.val := by
  cases o with
  | send s =>
    rcases h with ⟨-, -, -, -, -, -, -, -, -, -, -, hlen⟩
    exact hlen.symm
  | portUnreachable _ => exact False.elim h
  | advise _ => exact False.elim h

theorem tcpReading_down_len
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (octets : List U8)
    (o : TcpProtoSpec.HostForm.Down)
    (h : TcpProtoSpec.HostCalls.tcpReading.down (.unit rq octets) o) :
    octets.length = rq.payload.val := by
  cases o with
  | reply _ _ _ =>
    rcases h with ⟨-, -, -, hlen, -⟩
    exact hlen.symm
  | conn _ _ ev =>
    cases ev with
    | segment _ _ _ _ =>
      rcases h with ⟨-, -, -, -, -, -, -, hlen, -⟩
      exact hlen.symm
    | negativeAdvice => exact False.elim h

open scoped TcpLayerTop in
theorem tcpReadingN_down_len
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (octets : List U8)
    (o : TcpProtoSpec.HostForm.Down)
    (h : (tcpReadingN).down (.unit rq octets) o) :
    octets.length = rq.payload.val := by
  cases o with
  | reply _ _ _ =>
    rcases h with ⟨-, -, -, hlen, -⟩
    exact hlen.symm
  | conn _ _ _ => exact False.elim h

/-- The combined header/unit bounds of Link + IP + max(TCP, UDP) fit inside `Usize.max`
on every platform (`iface_reach_joined` association). -/
theorem iface_bounds_le_usize_max (deviceMtu : Std.U32) (hmtu : deviceMtu.val ≤ 65535) :
    _root_.Link.Calls.linkMaxFrameFor deviceMtu + RfcFormIpReading.ipMaxPacketLen +
      max TcpProtoSpec.maxIpPayload Udp.maxLength ≤ Usize.max := by
  unfold _root_.Link.Calls.linkMaxFrameFor RfcFormIpReading.ipMaxPacketLen
    TcpProtoSpec.maxIpPayload Udp.maxLength
  have hbits : 32 ≤ Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
  have hpow : 2 ^ 32 ≤ 2 ^ Usize.numBits := Nat.pow_le_pow_right (by decide) hbits
  have hmax : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]
    have : 2 ^ 32 = 4294967296 := by norm_num
    omega
  omega

/-- The combined header/unit bounds fit inside `Usize.max` (`stack_reach_joined` association). -/
theorem stack_bounds_le_usize_max (deviceMtu : Std.U32) (hmtu : deviceMtu.val ≤ 65535) :
    _root_.Link.Calls.linkMaxFrameFor deviceMtu + (RfcFormIpReading.ipMaxPacketLen +
      max TcpProtoSpec.maxIpPayload Udp.maxLength) ≤ Usize.max := by
  have h := iface_bounds_le_usize_max deviceMtu hmtu
  omega

/-! ## Section 2: Layer abbreviations -/

/-- Convenience abbreviation for the concrete `Arrays` link layer state. -/
abbrev ArrayLink :=
  fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
    (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
    (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
    (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize) (Std.Array fictionet_layer_link.OwedUp 32#usize)

/-- Convenience abbreviation for the concrete `Arrays` link arenas. -/
abbrev ArrayLinkArenas :=
  fictionet_layer_link.memory.Arenas fictionet_layer_link.memory.Arrays
    (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
    (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
    (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize) (Std.Array fictionet_layer_link.OwedUp 32#usize)

/-- Convenience abbreviation for the concrete `Arrays` link memory instance. -/
abbrev arrayLinkMem :=
  fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

/-- Convenience abbreviation for the link layer's `Takes` instance. -/
abbrev linkTakes :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
    arrayLinkMem

/-- Convenience abbreviation for the link layer's `Api` (matches `LinkLayerNdBridge.link_meets_rfc`). -/
abbrev linkApi : Api ArrayLink fictionet_interface_packets.LinkCall
    fictionet_interface_packets.LinkAnswer :=
  { call := fun s now q => fictionet_layer_link.Link.call arrayLinkMem s now q
    admits := fun _ _ => True }

/-- Convenience abbreviation for the IP layer's `Takes` instance. -/
abbrev ipTakes {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
    mem

/-- Convenience abbreviation for the TCP layer's `Takes` instance. -/
abbrev tcpTakes {M Bf Rn Rw Ow : Type}
    (mem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow) :=
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
    mem

/-- Convenience abbreviation for the UDP layer's `Takes` instance. -/
abbrev udpTakes {X M P R AD : Type}
    (mem : fictionet_layer_udp.memory.Memory X M P R AD) :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
    mem

/-- Convenience abbreviation for the UDP layer's `Api`. -/
abbrev udpApi {X M P R AD : Type}
    (mem : fictionet_layer_udp.memory.Memory X M P R AD) :
    Api (fictionet_layer_udp.Udp X M P R AD)
      (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8) :=
  { call := fun s now qy => do
      let (x, s', out') ← fictionet_layer_udp.Udp.call mem s now qy.1 qy.2
      ok ((x, out'), s')
    admits := fun _ _ => True }

/-- Convenience abbreviation for the open-API TCP layer's `Api`. -/
abbrev tcpHostApi {M Bf Rn Rw Ow : Type}
    (mem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow) :
    Api (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
      (fictionet_interface_streams.tcp.TcpHostCall × Slice U8)
      (fictionet_interface_streams.tcp.TcpHostAnswer × List U8) :=
  { call := fun s now q => TcpProtoSpec.HostCalls.inPlaceCall mem s now q
    admits := fun _ _ => True }

end StackHeadlineJoin
