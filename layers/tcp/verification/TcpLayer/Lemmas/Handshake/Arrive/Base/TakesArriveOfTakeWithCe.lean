import FictionetLayerTcp
import TcpLayer.Effect.Tcp.TakeGeneralLooked
import RfcFormTcpReading
import TcpLayer.Lemmas.Datagram.TypedAddresses
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Host.Specs.StepHostNonConnEvent
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Effect.Tcp.Be32
import TcpLayer.Effect.Tcp.SynIgnored
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.TransportNetwork

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeHostSpecs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

/-- The route `take_with_mtu` takes at the host's device MTU is `take_with_ce`:
closes `Tcp.take_with_mtu … s.device_mtu = Tcp.take_with_ce …` from a
hypothesis, from a segment without SYN on a host that sent no cookie
SYN,ACK (`take_with_mtu_no_cookie`), or from one without SYN whose flags are
not ACK without RST (`take_with_mtu_cookie_not_ack`). -/
macro "take_route" : tactic => `(tactic| first
  | assumption
  | exact TcpEffect.Tcp.take_with_mtu_no_cookie _ _ _ _ _ _ _ _ ‹_› ‹_› ‹_› ‹_›
  | exact TcpEffect.Tcp.take_with_mtu_cookie_not_ack _ _ _ _ _ _ _ _ ‹_› ‹_› ‹_› ‹_›)

namespace TcpLayerTopCloseArriveUntaken

variable {M Bf Rn Rw Ow : Type}

/-- The layer's arrival of a unicast transport datagram to this host is the
host's `take_with_mtu` at its device MTU, answering `Done`. -/
theorem arrive_unicast_mtu_eq
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsy : syns_of dg = ok sy)
    (hce : TcpEffect.dgCe dg = ce)
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false) :
    (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) =
      (Tcp.take_with_mtu mem s net bytes sy ce now s.device_mtu >>= fun p => ok (.Done, p.2)) := by
  have deliv : dg.delivery = .Unicast := by
    cases h : dg.delivery <;> simp_all
  have localFalse := (Bool.or_eq_false_iff.mp unicast).2
  have notGroup : TcpEffect.endpointsGroup dg.endpoints = false :=
    (TcpLayerHost.endpoints_group_local net dg haddr hnet).trans (by cases net <;> exact localFalse)
  have netE := TcpEffect.network_of_addresses dg haddr hnet
  have source : source_syns dg.source_class = ok sy := by
    rw [TcpEffect.syns_of_eq] at hsy
    cases hc : dg.source_class <;>
      simp_all [TcpEffect.datagramSyns, source_syns]
  show Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
    mem s now (.Upward (.Transport proto dg)) = _
  rw [TcpEffect.Tcp.takes_arrive_mtu_eq]
  simp only [deliv, TcpEffect.destination_group_eq, notGroup, Bool.false_eq_true, ↓reduceIte,
    netE, source, hbytes, bind_ok, TcpEffect.traffic_ce, hce]
  rfl

/-- A run of `take_with_mtu` at the host's device MTU is the layer's arrival
of the unicast datagram, answering `Done`. -/
theorem takes_arrive_of_take_with_mtu
    (mem : memory.Memory M Bf Rn Rw Ow) (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {r : Arrived}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsy : syns_of dg = ok sy)
    (hce : TcpEffect.dgCe dg = ce)
    (ht : Tcp.take_with_mtu mem s net bytes sy ce now s.device_mtu = ok (r, s'))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false) :
    (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') := by
  have deliv : dg.delivery = .Unicast := by
    cases h : dg.delivery <;> simp_all
  have localFalse := (Bool.or_eq_false_iff.mp unicast).2
  have notGroup : TcpEffect.endpointsGroup dg.endpoints = false :=
    (TcpLayerHost.endpoints_group_local net dg haddr hnet).trans (by cases net <;> exact localFalse)
  have netE := TcpEffect.network_of_addresses dg haddr hnet
  have source : source_syns dg.source_class = ok sy := by
    rw [TcpEffect.syns_of_eq] at hsy
    cases hc : dg.source_class <;>
      simp_all [TcpEffect.datagramSyns, source_syns]
  show Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
    mem s now (.Upward (.Transport proto dg)) = _
  rw [TcpEffect.Tcp.takes_arrive_mtu_eq]
  simp only [deliv, TcpEffect.destination_group_eq, notGroup, Bool.false_eq_true, ↓reduceIte,
    netE, source, hbytes, bind_ok, TcpEffect.traffic_ce, hce]
  rw [ht]
  simp only [bind_ok, uncurry_apply_pair]

end TcpLayerTopCloseArriveUntaken

namespace TcpLayerTopHandshakeArriveBase

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## Transport datagram setup aligned with `tcpReading.below` -/

variable {M Bf Rn Rw Ow : Type}

/-- Unpack any incoming `Upward (.Transport proto dg)` into its translated
`src`, `dst`, `net`, `bytes`, `syns`, `ce`, and the exact `TcpProtoSpec.SegmentIn`
matching `tcpReading.below`. -/
theorem arrive_transport_setup (mem : memory.Memory M Bf Rn Rw Ow)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (h : List LayerEv) :
    ∃ (srcA dstA : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (syns : Syns) (ce : Bool) (segIn : TcpProtoSpec.SegmentIn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA) ∧
      network_of srcA dstA = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      syns_of dg = ok syns ∧
      TcpEffect.dgCe dg = ce ∧
      segIn.bytes = tcpOcts bytes.val ∧
      segIn.ip.localAddress = tcpToAddr dstA ∧
      segIn.facts.broadcastDestination =
        ((match dg.delivery with | .Unicast => false | _ => true) ||
          (netSwap (netOf net)).localGroup) ∧
      segIn.facts.sourceValid =
        ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
          !(netSwap (netOf net)).remoteGroup) ∧
      (∀ sp dp : UInt16,
        HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
          some (netSwap (netOf net))) ∧
      tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
        .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn) ∧
      (∀ (s : Tcp M Bf Rn Rw Ow) (now eff : U64),
        segIn.facts.broadcastDestination = true →
        Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) →
        (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) =
          ok (.Done, { s with clock := eff })) ∧
      (∀ (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (r : Arrived),
        Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu =
          Tcp.take_with_ce mem s net bytes syns ce now →
        segIn.facts.broadcastDestination = false →
        (if ce then Tcp.take_with_ce mem s net bytes syns true now
         else Tcp.take mem s net bytes syns now) = ok (r, s') →
        (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) := by
  obtain ⟨srcA, dstA, net, haddr, hnet_of, hsrc_eq, hdst_eq, hnetE, hfam⟩ :=
    TcpLayerDatagram.dg_typed_addresses dg
  obtain ⟨bytes, hbytes, hbytes_val⟩ := dg_datagram_spec dg
  let syns : Syns := if ((match dg.delivery with | .Unicast => false | _ => true)) || (match dg.source_class with | .Broadcast | .Anycast => true | _ => false)
    then Syns.Ignored else Syns.Taken
  have hsyns : syns_of dg = ok syns := TcpLayerHost.syns_of_eq dg
  have hnetDg : tcpDgNetwork dg.endpoints = netSwap (netOf net) := by
    subst hnetE; cases dg.endpoints <;> rfl
  have hnet_pair : ∀ (sp dp : UInt16),
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)) := by
    intro sp dp
    rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;>
      simp [HostForm.network, netSwap, netOf, tcpToAddr]
  let segIn : TcpProtoSpec.SegmentIn :=
    { bytes := tcpOcts bytes.val
      facts :=
        { segment := ()
          broadcastDestination :=
            (match dg.delivery with | .Unicast => false | _ => true) ||
            (netSwap (netOf net)).localGroup
          sourceValid :=
            (match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
            !(netSwap (netOf net)).remoteGroup
          more := false
          ce := decide (dg.traffic_class.val % 4 = 3)
          returnRoute := none
          sourceUnspecified := unspecifiedSource (tcpToAddr srcA) }
      ip := { localAddress := tcpToAddr dstA, ipOptions := [] } }
  have hbelow_eq :
      tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
        .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn) := by
    have hbytes_b :
        (if dg.start.val ≤ dg.«end».val ∧ dg.«end».val ≤ dg.packet.val.length then
          tcpOcts (List.slice dg.start.val dg.«end».val dg.packet.val) else []) =
        tcpOcts bytes.val := by
      rw [hbytes_val]
      by_cases hc : dg.start.val ≤ dg.«end».val ∧ dg.«end».val ≤ dg.packet.val.length <;>
        simp [hc, tcpOcts]
    simp only [tcpReading, segIn, hsrc_eq, hdst_eq, hnetDg, hbytes_b]
    rfl
  refine ⟨srcA, dstA, net, bytes, syns, TcpEffect.dgCe dg, segIn,
    haddr, hnet_of, hbytes, hsyns, rfl, rfl, rfl, rfl, rfl, hnet_pair, hbelow_eq, ?_, ?_⟩
  · intro s now eff group clock
    have arrived := TcpLayerHost.arrive_discard_group mem s now proto dg srcA dstA net
      haddr hnet_of (by cases net <;> exact group)
    rw [arrived]
    obtain ⟨rfl, _⟩ := TcpLayerStepClock.step_clock_ok mem clock
    rw [← TcpLayerStepClock.stepped_eq]; rfl
  · intro s s' now r route group taken
    refine TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_mtu mem s s' now proto dg
      (r := r) haddr hnet_of hbytes hsyns rfl ?_ group
    rw [route]
    cases hce : TcpEffect.dgCe dg
    · rw [hce] at taken
      simpa [TcpLayerTakeWithCe.take_with_ce_eq] using taken
    · rw [hce] at taken
      simpa using taken

/-- Read the same public packet facts after the caller has already selected
the native addresses, bytes and SYN classification. -/
theorem arrive_transport_read (mem : memory.Memory M Bf Rn Rw Ow)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (h : List LayerEv)
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (readSyns : syns_of dg = ok syns) :
    ∃ (ce : Bool) (packet : TcpProtoSpec.SegmentIn),
      TcpEffect.dgCe dg = ce ∧
      packet.bytes = tcpOcts bytes.val ∧
      packet.ip.localAddress = tcpToAddr dst ∧
      packet.ip.ipOptions = [] ∧
      packet.facts.returnRoute = none ∧
      packet.facts.sourceUnspecified = unspecifiedSource (tcpToAddr src) ∧
      packet.facts.broadcastDestination =
        ((match dg.delivery with | .Unicast => false | _ => true) ||
          (netSwap (netOf net)).localGroup) ∧
      packet.facts.sourceValid =
        ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) && !(netSwap (netOf net)).remoteGroup) ∧
      tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
        .host (.segment (tcpToAddr src) (tcpToAddr dst) packet) ∧
      (∀ (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (r : Arrived),
        Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu =
          Tcp.take_with_ce mem s net bytes syns ce now →
        packet.facts.broadcastDestination = false →
        (if ce then Tcp.take_with_ce mem s net bytes syns true now
         else Tcp.take mem s net bytes syns now) = ok (r, s') →
        (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) := by
  obtain ⟨src', dst', net', bytes', syns', ce, packet, addressRead, networkRead, datagramRead,
    synsRead, ceRead, packetBytes, packetLocal, broadcast, sourceValid, _, below, _, finish⟩ :=
    arrive_transport_setup mem proto dg h
  obtain ⟨sameSrc, sameDst⟩ := Prod.mk.inj (Result.ok_injective (addressRead.symm.trans addresses))
  subst src'
  subst dst'
  have sameNetwork := Option.some.inj (Result.ok_injective (networkRead.symm.trans network))
  have sameBytes := Result.ok_injective (datagramRead.symm.trans datagram)
  have sameSyns := Result.ok_injective (synsRead.symm.trans readSyns)
  subst net'
  subst bytes'
  subst syns'
  let metadata : CallsBelow Msg → Prop
    | .host (.segment source _ received) => received.ip.ipOptions = [] ∧
        received.facts.returnRoute = none ∧ received.facts.sourceUnspecified = unspecifiedSource source
    | _ => True
  have fields : metadata (.host (.segment (tcpToAddr src) (tcpToAddr dst) packet)) := by
    rw [← below]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨ipOptions, returnRoute, sourceMatch⟩ := fields
  exact ⟨ce, packet, ceRead, packetBytes, packetLocal, ipOptions, returnRoute, sourceMatch,
    broadcast, sourceValid, below, finish⟩

/-- Read the RFC ingress admission from the same native SYN decision and
the already decoded packet metadata. -/
theorem arrive_transport_syn_admitted
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {flags : U8} {syns : Syns} {wire : Segment} {packet : SegmentIn}
    (network : network_of src dst = ok (some net))
    (readSyns : syns_of dg = ok syns)
    (native : syn_ignored flags syns net = ok false)
    (wireFlags : wire.header.flags = Flags.ofNat flags.val)
    (broadcast : packet.facts.broadcastDestination =
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (sourceValid : packet.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) && !(netSwap (netOf net)).remoteGroup)) :
    discardsSyn (HostForm.Arriving.mk (tcpToAddr src) (tcpToAddr dst) packet wire).arrival = false := by
  obtain ⟨observed, reads, matched⟩ := TcpLayerHost.syn_ignored_rfc dg net flags wire wireFlags
  have same := Result.ok_injective (reads.symm.trans readSyns)
  subst observed
  rw [native] at matched
  have admitted : discardsSyn
      ({ segment := wire
         broadcastDestination :=
           (match dg.delivery with | .Unicast => false | _ => true) ||
             (netSwap (netOf net)).localGroup
         sourceValid := (match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
           !(netSwap (netOf net)).remoteGroup
         sourceUnspecified := unspecifiedSource (netOf net).localAddress } : Arrival) = false := by
    cases net <;> exact (Result.ok_injective matched).symm
  change (wire.header.flags.syn &&
    (packet.facts.broadcastDestination || !packet.facts.sourceValid ||
      unspecifiedSource (tcpToAddr src))) = false
  rw [broadcast, sourceValid, ← netOf_source_of_network network]
  exact admitted

#print axioms arrive_transport_setup
/-! ## `ArriveObl` for MUST-57 / MUST-63 `syn_ignored` segments (any `s`) -/

/-! ## `Tcp.take` always falls through to `take_general` when `SYN` is set -/

private theorem be32_layer_spec (bytes : Slice U8) (at' : Usize) (hlt : at'.val + 4 ≤ bytes.val.length) :
    ∃ w : U32, be32 bytes at' = ok w ∧
      w.val =
        (bytes.val[at'.val]'(by omega)).val * 16777216 +
        (bytes.val[at'.val + 1]'(by omega)).val * 65536 +
        (bytes.val[at'.val + 2]'(by omega)).val * 256 +
        (bytes.val[at'.val + 3]'(by omega)).val := by
  have heq : be32 bytes at' = fictionet_proto_tcp.segment.be32 bytes at' := by
    simp only [TcpEffect.be32_eq, fictionet_proto_tcp.segment.be32]
  rw [heq]
  have hlt' : at'.val + 4 ≤ bytes.length := hlt
  obtain ⟨w, hw, hwv⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes at' hlt')
  refine ⟨w, hw, ?_⟩
  have hget : ∀ (k : Nat) (hk : k < bytes.val.length), (bytes.val[k]!).val = (bytes.val[k]'hk).val := by
    intro k hk
    rw [getElem!_pos bytes.val k hk]
  rw [hwv, hget at'.val (by omega), hget (at'.val + 1) (by omega),
    hget (at'.val + 2) (by omega), hget (at'.val + 3) (by omega)]
  omega

/-- Whenever `bytes` has a valid header length `≥ 20` and its TCP flags byte
(at offset 13) has the `SYN` bit (`0x02`) set, `Tcp.take` cannot take the
pure-ACK fast path and reduces directly to `Tcp.take_general ... false now`. -/
private theorem take_falls_to_general_of_syn
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (now : U64)
    (hsyn : ∀ (h20 : 20 ≤ bytes.val.length), (bytes.val[13]'(by omega)).val &&& 2 ≠ 0) :
    ∃ eff, Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      Tcp.take mem s net bytes syns now =
        Tcp.take_general mem { s with clock := eff } net bytes syns false eff := by
  obtain ⟨eff, hclk, -, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  refine ⟨eff, hclk, ?_⟩
  simp only [TcpEffect.Tcp.take_eq]
  rw [hclk, bind_ok]
  simp only [uncurry_apply_pair]
  rw [TcpLayerTakeGeneralLooked.take_general_eq_looked mem { s with clock := eff } eff net bytes syns
    false rfl]
  by_cases h20 : Slice.len bytes >= 20#usize
  · simp only [h20, ↓reduceIte]
    have hblen : 20 ≤ bytes.val.length := by
      have : (Slice.len bytes).val ≥ 20 := by scalar_tac
      simpa [Slice.len_val] using this
    obtain ⟨w0, hw0, _⟩ := be32_layer_spec bytes 0#usize (by change 0 + 4 ≤ bytes.val.length; omega)
    obtain ⟨seqw, hseqw, _⟩ := be32_layer_spec bytes 4#usize (by change 4 + 4 ≤ bytes.val.length; omega)
    obtain ⟨ackw, hackw, _⟩ := be32_layer_spec bytes 8#usize (by change 8 + 4 ≤ bytes.val.length; omega)
    obtain ⟨w3, hw3, hw3v⟩ := be32_layer_spec bytes 12#usize (by change 12 + 4 ≤ bytes.val.length; omega)
    obtain ⟨w4, hw4, _⟩ := be32_layer_spec bytes 16#usize (by change 16 + 4 ≤ bytes.val.length; omega)
    rw [hw0, bind_ok]
    obtain ⟨i1, hi1, -, -⟩ := ok_of_spec
      (UScalar.ShiftRight_IScalar_spec w0 16#i32 (by decide) (by decide))
    rw [hi1, bind_ok]
    simp only [lift, bind_ok]
    rw [hseqw, bind_ok, hackw, bind_ok, hw3, bind_ok]
    obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec
      (UScalar.ShiftRight_IScalar_spec w3 28#i32 (by decide) (by decide))
    rw [hi3, bind_ok]
    obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec
      (UScalar.ShiftRight_IScalar_spec w3 16#i32 (by decide) (by decide))
    rw [hi4, bind_ok]
    rw [hw4, bind_ok]
    have hdo_le : (UScalar.cast .Usize i3).val ≤ 15 := by
      rw [UScalar.cast_val_eq]
      have : i3.val ≤ 15 := by
        rw [hi3v, Nat.shiftRight_eq_div_pow]
        have : w3.val < 2 ^ 32 := by scalar_tac
        have : (28#i32 : I32).toNat = 28 := rfl
        rw [this]; omega
      exact le_trans (Nat.mod_le _ _) this
    obtain ⟨hlen, hhlen, _⟩ := ok_of_spec
      (UScalar.mul_spec (x := UScalar.cast .Usize i3) (y := 4#usize) (by
        have := usize_max_ge_40; scalar_tac))
    rw [hhlen, bind_ok]
    have hfl_syn : ((UScalar.cast .U8 (i4 &&& 255#u32)).val &&& 2) ≠ 0 := by
      have hb13 : (bytes.val[13]'(by omega)).val &&& 2 ≠ 0 := hsyn hblen
      have hb12 : (bytes.val[12]'(by omega)).val < 256 := by scalar_tac
      have hb13lt : (bytes.val[13]'(by omega)).val < 256 := by scalar_tac
      have hb14 : (bytes.val[14]'(by omega)).val < 256 := by scalar_tac
      have hb15 : (bytes.val[15]'(by omega)).val < 256 := by scalar_tac
      have hi4_eq : i4.val = (bytes.val[12]'(by omega)).val * 256 + (bytes.val[13]'(by omega)).val := by
        rw [hi4v, Nat.shiftRight_eq_div_pow]
        have h16 : (16#i32 : I32).toNat = 16 := rfl
        have hw3v' : w3.val =
            (bytes.val[12]'(by omega)).val * 16777216 +
            (bytes.val[13]'(by omega)).val * 65536 +
            (bytes.val[14]'(by omega)).val * 256 +
            (bytes.val[15]'(by omega)).val := hw3v
        rw [h16, hw3v']
        omega
      have hcast_eq : (UScalar.cast .U8 (i4 &&& 255#u32)).val = (bytes.val[13]'(by omega)).val := by
        rw [UScalar.cast_val_eq, UScalar.val_and]
        have h255 : (255#u32 : U32).val = 2 ^ 8 - 1 := rfl
        rw [h255, Nat.and_two_pow_sub_one_eq_mod, hi4_eq]
        have hmod : ((bytes.val[12]'(by omega)).val * 256 + (bytes.val[13]'(by omega)).val) % 256 =
            (bytes.val[13]'(by omega)).val := by omega
        have h256 : 2 ^ 8 = 256 := rfl
        rw [h256, hmod]
        exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
      rwa [hcast_eq]
    have hmask :
        ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) ||| arrive.ECE) |||
          arrive.CWR) ||| arrive.ACK) = 247#u8 := by
      apply UScalar.eq_of_val_eq
      simp [arrive.SYN_eq, arrive.RST_eq, arrive.FIN_eq, arrive.URG_eq, arrive.ECE_eq, arrive.CWR_eq, arrive.ACK_eq]
    rw [hmask]
    have hne : ((UScalar.cast .U8 (i4 &&& 255#u32)) &&& 247#u8) ≠ arrive.ACK := by
      intro heq
      have hbit := congrArg (fun x : U8 => x.val.testBit 1) heq
      simp only [UScalar.val_and, Nat.testBit_and, arrive.ACK_eq] at hbit
      have h247 : (247#u8 : U8).val.testBit 1 = true := by decide
      have h16 : (16#u8 : U8).val.testBit 1 = false := by decide
      rw [h247, Bool.and_true, h16] at hbit
      apply hfl_syn
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_and, Nat.zero_testBit]
      by_cases hk : k = 1
      · subst hk; rw [hbit]; rfl
      · have : (2 : Nat).testBit k = false := by
          cases k with
          | zero => decide
          | succ k' =>
            cases k' with
            | zero => exact False.elim (hk rfl)
            | succ k'' =>
              exact Nat.testBit_lt_two_pow (by
                calc 2 < 2 ^ 2 := by decide
                _ ≤ 2 ^ (k'' + 2) := Nat.pow_le_pow_right (by omega) (by omega))
        simp [this]
    simp [hne]
  · simp only [h20, ↓reduceIte]

/-- `ArriveObl` for any `Upward (.Transport proto dg)` whose decoded segment is
discarded by `syn_ignored = ok true`. Works for ANY `s` (even with `Established`
rows) because `SYN = true` prevents `Tcp.take` from entering the fast path! -/
theorem arrive_transport_ignored {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok true)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hbcast_eq : segIn.facts.broadcastDestination =
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hclk_idem : Tcp.step_clock mem s1 eff = ok (eff, s1) :=
    TcpLayerStepClock.step_clock_of_le mem s1 eff (TcpLayerStepClock.callTime_le eff)
  have hrec := received_swap (netOf net) (tcpOcts bytes.val) (.accept seg) hrec_raw
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1
    rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, -, -, gfl, -, -, -, -, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  have hseg_flags : seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := by
    rw [hseg_hdr, gfl]
  -- Extract `SYN` bit from `syn_ignored = ok true` so `Tcp.take` falls through to `take_general`
  have hsyn_bit : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).syn = true := by
    simp only [TcpEffect.syn_ignored_eq] at hign
    rw [TcpLayerArrive.has_syn, bind_ok] at hign
    cases hs : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).syn with
    | true => rfl
    | false => simp [hs] at hign
  have hsyn_bytes : ∀ (h20 : 20 ≤ bytes.val.length), (bytes.val[13]'(by omega)).val &&& 2 ≠ 0 := by
    intro h20
    have hph : TcpProtoSpec.parseHeader (tcpOcts bytes.val) = seg.header := hrec_raw.2.2.2.2.2.1.symm
    have hfl_eq : (TcpProtoSpec.parseHeader (tcpOcts bytes.val)).flags =
        TcpProtoSpec.Flags.ofNat decoded.fields.flags.val := by
      rw [hph, hseg_hdr]
    have h13 : (tcpOcts bytes.val).getD 13 0 = UInt8.ofNat (bytes.val[13]'(by omega)).val := by
      have hlt : 13 < (tcpOcts bytes.val).length := by simp [tcpOcts]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      simp [tcpOcts]
    have hfl_b13 : (TcpProtoSpec.parseHeader (tcpOcts bytes.val)).flags =
        TcpProtoSpec.Flags.ofNat (bytes.val[13]'(by omega)).val := by
      unfold TcpProtoSpec.parseHeader TcpProtoSpec.byteAt
      dsimp only
      rw [h13]
      have hlt256 : (bytes.val[13]'(by omega)).val < 256 := by scalar_tac
      simp [UInt8.toNat_ofNat_of_lt' hlt256]
    have hsyn13 : (TcpProtoSpec.Flags.ofNat (bytes.val[13]'(by omega)).val).syn = true := by
      rw [← hfl_b13, hfl_eq]; exact hsyn_bit
    simp only [TcpProtoSpec.Flags.ofNat] at hsyn13
    intro hzero
    have hb1 : ((bytes.val[13]'(by omega)).val &&& 2).testBit 1 = false := by rw [hzero]; rfl
    rw [Nat.testBit_and] at hb1
    have h2b : (2 : Nat).testBit 1 = true := by decide
    rw [h2b, Bool.and_true] at hb1
    rw [hb1] at hsyn13
    cases hsyn13
  have hign_sg : syn_ignored sg.flags syns net = ok true := by rw [gfl]; exact hign
  have htg_s : Tcp.take_general mem s net bytes syns ce now = ok (.Ignored, s1) :=
    TcpLayerTakeGeneral.of_run mem (.ignored hclk hdec hsg hign_sg)
  have htg_s1 : Tcp.take_general mem s1 net bytes syns false eff = ok (.Ignored, s1) :=
    TcpLayerTakeGeneral.of_run mem (.ignored hclk_idem hdec hsg hign_sg)
  have htake_ok :
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (.Ignored, s1) := by
    cases ce with
    | true =>
      simp only [↓reduceIte]
      rw [TcpLayerTakeWithCe.take_with_ce_eq]
      simp only [↓reduceIte]
      exact htg_s
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨eff', hclk', hfall⟩ := take_falls_to_general_of_syn mem s net bytes syns now hsyn_bytes
      rw [hclk] at hclk'
      obtain ⟨rfl, -⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj hclk'.symm)
      rw [hfall]
      exact htg_s1
  have harr := htake_arr .Ignored s1 htake_ok
  let arr : HostForm.Arriving :=
    { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }
  have hacc : arr.Accepted := ⟨netSwap (netOf net), hnet_pair _ _, by rwa [hbytes_eq]⟩
  obtain ⟨syns', hsyns', hign_rfc⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg hseg_flags
  rw [hsyns] at hsyns'
  have hsyns_eq : syns' = syns := TcpLayerScoreboard.ok_inj hsyns'.symm
  subst hsyns_eq
  rw [gfl, hign] at hign_rfc
  have hSource : (netOf net).localAddress = tcpToAddr srcA := by
    have hPair := hnet_pair 0 0
    cases hs : tcpToAddr srcA <;> cases hd : tcpToAddr dstA <;>
      simp [HostForm.network, hs, hd] at hPair
    all_goals
      have hAddr := congrArg (fun n : TcpProtoSpec.Network => (netSwap n).localAddress) hPair
      cases net <;> exact hAddr.symm
  have hdisc_true : TcpProtoSpec.discardsSyn arr.arrival = true := by
    have h1 : TcpProtoSpec.discardsSyn
        ({ segment := seg
           broadcastDestination :=
             (match dg.delivery with | .Unicast => false | _ => true) ||
               (netSwap (netOf net)).localGroup
           sourceValid :=
             (match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
               !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : TcpProtoSpec.Arrival) = true := by
      cases net <;> exact (TcpLayerScoreboard.ok_inj hign_rfc).symm
    unfold TcpProtoSpec.discardsSyn at h1 ⊢
    simpa [HostForm.Arriving.arrival, arr, hbcast_eq, hsrcv_eq,
      hSource] using h1
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  let he : HostEv Msg := .ignored t arr
  obtain ⟨hRel', hAt, hOT⟩ := step_host_non_conn_event
    (xs := .below (.Upward (.Transport proto dg)) :: answer .Done) now eff he hRel heff hhost_le
    (fun _ _ hc => by simp [he] at hc) rfl rfl
    (fun _ _ _ => ⟨hloc_eq, hacc, by simp [TcpProtoSpec.Lookup.Dispatch, Lookup.discardsIngress, hdisc_true]⟩)
    (fun _ _ _ hc => by simp [he] at hc)
    (by simp [he, arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, hbelow_eq])
    (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
    (by simp [he, CallsEv.up, HostEv.up, ups, answer])
    (by simp [he, CallsEv.down, HostEv.down, downs, answer])
  exact ⟨.Done, s1, harr, trivial, Or.inl ⟨[.host he], hRel', hAt, hOT,
    (fun h => by cases h), (fun _ h => by cases h)⟩⟩

end TcpLayerTopHandshakeArriveBase

namespace TcpLayerTopCloseArriveUntaken

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

theorem takes_arrive_of_take_with_ce
    (mem : memory.Memory M Bf Rn Rw Ow) (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {r : Arrived}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsy : syns_of dg = ok sy)
    (hce : TcpEffect.dgCe dg = ce)
    (ht : Tcp.take_with_ce mem s net bytes sy ce now = ok (r, s'))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (route : Tcp.take_with_mtu mem s net bytes sy ce now s.device_mtu =
      Tcp.take_with_ce mem s net bytes sy ce now := by take_route) :
    (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') :=
  takes_arrive_of_take_with_mtu mem s s' now proto dg haddr hnet hbytes hsy hce (route.trans ht)
    unicast

end TcpLayerTopCloseArriveUntaken
