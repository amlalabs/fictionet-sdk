import TcpLayer.Lemmas.RowsInvPlus.Arrive.WaitReceipt
import RfcFormTcpReading
import RttProofs
import TcpProtoSpec.SendStream
import Pool
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Host.Specs.StepHostNonConnEventWith
import TcpLayer.Lemmas.Handshake.Listen.Backpressure
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.SynIgnored
import TcpLayer.Lemmas.Cookie.Tag

/-! # An ignored transport arrival over the carried relation

`arrive_transport_ignored_with`, `_records` and `_plus`: an arrival the host ignores
(`syn_ignored = true`) advances only the host clock and keeps every row, as
`ArriveOblRecords` and over `TcpTopInvPlus`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeArriveListenSyn TcpLayerTopHandshakeListenBackpressure
open TcpLayerTopRowsInvPlus TcpLayerTopArriveOver TcpLayerTopRowReads
open TcpLayerTopRowRecovery TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- An ignored `<SYN>` advances only the host clock,
keeping all rows and the witness `cs`. -/
theorem arrive_transport_ignored_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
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
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    TakenOver mem config key cookieKey deviceMtu (RowsKeptAt mem laws config key cookieKey deviceMtu s cs) s l h now
      (.Upward (.Transport proto dg)) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hclk_idem : Tcp.step_clock mem s1 eff = ok (eff, s1) := TcpLayerStepClock.step_clock_of_le mem s1 eff (TcpLayerStepClock.callTime_le eff)
  have hrec := received_swap (netOf net) (tcpOcts bytes.val) (.accept seg) hrec_raw
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, -, -, gfl, -, -, -, -, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  have hseg_flags : seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := by rw [hseg_hdr, gfl]
  have hsyn_bit : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).syn = true := by
    simp only [TcpEffect.syn_ignored_eq] at hign; rw [TcpLayerArrive.has_syn, bind_ok] at hign
    cases hs : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).syn with
    | true => rfl
    | false => simp [hs] at hign
  have hsyn_bytes : ∀ (h20 : 20 ≤ bytes.val.length), (bytes.val[13]'(by omega)).val &&& 2 ≠ 0 := by
    intro h20
    have hph : TcpProtoSpec.parseHeader (tcpOcts bytes.val) = seg.header := hrec_raw.2.2.2.2.2.1.symm
    have hfl_eq : (TcpProtoSpec.parseHeader (tcpOcts bytes.val)).flags =
        TcpProtoSpec.Flags.ofNat decoded.fields.flags.val := by rw [hph, hseg_hdr]
    have h13 : (tcpOcts bytes.val).getD 13 0 = UInt8.ofNat (bytes.val[13]'(by omega)).val := by
      have hlt : 13 < (tcpOcts bytes.val).length := by simp [tcpOcts]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; simp [tcpOcts]
    have hfl_b13 : (TcpProtoSpec.parseHeader (tcpOcts bytes.val)).flags =
        TcpProtoSpec.Flags.ofNat (bytes.val[13]'(by omega)).val := by
      unfold TcpProtoSpec.parseHeader TcpProtoSpec.byteAt; dsimp only; rw [h13]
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
    rw [hb1] at hsyn13; cases hsyn13
  have hign_sg : syn_ignored sg.flags syns net = ok true := by rw [gfl]; exact hign
  have htg_s : Tcp.take_general mem s net bytes syns ce now = ok (.Ignored, s1) :=
    TcpLayerTakeGeneral.of_run mem (.ignored hclk hdec hsg hign_sg)
  have htg_s1 : Tcp.take_general mem s1 net bytes syns false eff = ok (.Ignored, s1) :=
    TcpLayerTakeGeneral.of_run mem (.ignored hclk_idem hdec hsg hign_sg)
  have htake_ok :
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (.Ignored, s1) := by
    cases ce with
    | true => simp only [↓reduceIte, TcpLayerTakeWithCe.take_with_ce_eq]; exact htg_s
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨eff', hclk', hfall⟩ := take_falls_to_general_of_syn s net bytes syns now hsyn_bytes
      rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk'.symm)
      rw [hfall]; exact htg_s1
  have harr := htake_arr .Ignored s1 htake_ok
  let arr : HostForm.Arriving :=
    { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }
  have hacc : arr.Accepted := ⟨netSwap (netOf net), hnet_pair _ _, by rwa [hbytes_eq]⟩
  obtain ⟨syns', hsyns', hign_rfc⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg hseg_flags
  rw [hsyns] at hsyns'; obtain rfl := ok_inj hsyns'.symm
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
      cases net <;> exact (ok_inj hign_rfc).symm
    unfold TcpProtoSpec.discardsSyn at h1 ⊢
    simpa [HostForm.Arriving.arrival, arr, hbcast_eq, hsrcv_eq, hSource] using h1
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  let he : HostEv Msg := .ignored t arr
  obtain ⟨hRel', hAt, hOT, hwit⟩ := step_host_non_conn_event_with
    (xs := .below (.Upward (.Transport proto dg)) :: answer .Done) now eff he hRel heff hhost_le
    (fun _ _ hc => by simp [he] at hc) rfl rfl
    (fun _ _ _ => ⟨hloc_eq, hacc, by simp [TcpProtoSpec.Lookup.Dispatch, Lookup.discardsIngress, hdisc_true]⟩)
    (fun _ _ _ hc => by simp [he] at hc)
    (by simp [he, arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, hbelow_eq])
    (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
    (by simp [he, CallsEv.up, HostEv.up, ups, answer])
    (by simp [he, CallsEv.down, HostEv.down, downs, answer]) hreads hrows hnb hdue
  exact ⟨s1, [.host he], harr, ⟨hRel', rfl, hwit⟩, hAt, hOT⟩

theorem arrive_transport_ignored_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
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
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    TakenOver mem config key cookieKey deviceMtu
      (fun s' l' h' => TcpTopRel mem laws config key cookieKey deviceMtu s' l' h' ∧
        RecordsStep mem laws config key cookieKey deviceMtu s cs s' l') s l h now (.Upward (.Transport proto dg)) :=
  (arrive_transport_ignored_with now proto dg srcA dstA net bytes syns ce segIn decoded seg hRel
      hhost_le hdec hsyns hign hrec_raw hseg_hdr hbytes_eq hloc_eq hbcast_eq hsrcv_eq hnet_pair
      hbelow_eq htake_arr hreads hrows hnb hdue).mono fun _ _ _ kept => kept.records

theorem arrive_transport_ignored_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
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
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    TcpLayerTopJoin.TakenWithWaits mem laws config key cookieKey deviceMtu s l h now
      (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  refine (arrive_transport_ignored_with now proto dg srcA dstA net bytes syns ce segIn decoded seg
    H.toRel hhost_le hdec hsyns hign hrec_raw hseg_hdr hbytes_eq hloc_eq hbcast_eq hsrcv_eq
    hnet_pair hbelow_eq htake_arr reads rows notBefore due).mono ?_
  intro _ _ _ kept
  exact ⟨TcpTopInvPlus.of_step kept.1 kept.records.2 records,
    TcpLayerTopJoin.RetiresWaits.of_stable (.of_rows (fun _ _ => rfl) kept.2.1)⟩

private theorem bind_ok_congr {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (Std.bind x f) = r := by
  rw [hx, bind_ok, hf]

end

#print axioms arrive_transport_ignored_with
#print axioms arrive_transport_ignored_plus

end TcpLayerTopRowsInvPlusArrive
