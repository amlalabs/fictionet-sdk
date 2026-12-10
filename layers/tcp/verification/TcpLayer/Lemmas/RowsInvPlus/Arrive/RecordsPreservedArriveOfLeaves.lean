import TcpLayer.Lemmas.Handshake.Cookie.Path2.Take
import TcpLayer.Step.Handshake.Arrive.Cookie.ListenSeatedWith
import TcpLayer.Lemmas.Cookie.QuietOfFlags
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Accept.ListenSynAcceptResult
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Decoded
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.ZeroMss.ReplaceListenerAfterZeroMss
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Host.Specs.StepHostNonConnEventWith
import TcpLayer.Lemmas.Handshake.Listen.Backpressure
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStamps
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.EndpointTraceUntimedAndNoPendingSnocListenSyn
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.Arrive.LastRecordsAcceptSyn
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ListenSynAcceptPlusOf
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerIgnoredSegmentWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Tcp.ArriveRowWith
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Effect.Tcp.SynIgnored
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Lemmas.Cookie.Tag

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

namespace TcpLayerTopRowsInvPlusArrive

variable {cookieKey : Option TcpCookieKey}

section

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `arrive_transport_ignored` at a named witness `cs`: advances only the host clock,
keeping all rows and the witness `cs`. -/
theorem arrive_transport_ignored_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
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
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    ArriveOblOver mem config key cookieKey (RowsKeptAt mem laws config key cookieKey s cs) s l h now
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
             dg.directed_broadcast ||
               (match dg.link with | .Unicast => false | _ => true) ||
               (netSwap (netOf net)).localGroup
           sourceValid :=
             !dg.source_directed_broadcast &&
               !dg.source_anycast &&
               !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : TcpProtoSpec.Arrival) = true := by
      cases net <;> exact (ok_inj hign_rfc).symm
    unfold TcpProtoSpec.discardsSyn at h1 ⊢
    simpa [HostForm.Arriving.arrival, arr, hbcast_eq, hsrcv_eq, hSource] using h1
  let t := (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now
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
  exact ⟨.Done, s1, harr, trivial, Or.inl ⟨[.host he], ⟨hRel', rfl, hwit⟩, hAt, hOT,
    (fun h => by cases h), (fun _ h => by cases h)⟩⟩

theorem arrive_transport_ignored_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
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
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    ArriveOblRecords mem laws config key cookieKey s cs l h now (.Upward (.Transport proto dg)) :=
  arriveOblRecords_of_rowsKept
    (arrive_transport_ignored_with now proto dg srcA dstA net bytes syns ce segIn decoded seg hRel
      hhost_le hdec hsyns hign hrec_raw hseg_hdr hbytes_eq hloc_eq hbcast_eq hsrcv_eq hnet_pair
      hbelow_eq htake_arr hreads hrows hnb hdue)

theorem arrive_transport_ignored_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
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
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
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
    ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    arrive_transport_ignored_records now proto dg srcA dstA net bytes syns ce segIn decoded seg
      H.toRel hhost_le hdec hsyns hign hrec_raw hseg_hdr hbytes_eq hloc_eq hbcast_eq hsrcv_eq
      hnet_pair hbelow_eq htake_arr reads rows notBefore due

private theorem bind_ok_congr {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (Std.bind x f) = r := by
  rw [hx, bind_ok, hf]

/-- `arrive_transport_closed` at a named witness `cs`: unmatched port with room in the
reply queue (`s.owed_len.val < cap`). The take on `s` itself reaches `.Closed` at `next`,
whose row table reads as that of `s` at the witness `cs` (`RowsSameAt`). It names the take,
not the public arrival, so it also serves a take on a host reached by an earlier step
(the due TIME-WAIT continuation). -/
theorem arrive_transport_closed_with [noCookie : NoCookieKey cookieKey] {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (hlt_cap : s.owed_len.val < ((owedLaw laws).view s.owed).length)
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
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    let form := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    ∃ next events,
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (.Closed, next) ∧
      RowsSameAt mem laws config key cookieKey s cs next (l ++ events)
        (h ++ [.below (.Upward (.Transport proto dg))]) ∧
      form.At (form.clock l now) events ∧
      OnTime form l events (form.clock l now) (form.clock l now) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := take_eq_take_general_of_phase1 now net bytes syns ce
    decoded seg hRel (fun _ _ hf _ => by rw [hfind] at hf; cases ok_inj hf) hrec_raw hseg_hdr
  obtain ⟨eff', hclk', heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq, hgen0, hck0, -⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hp0 hb0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq hgen0 hck0
  have hs0_noKey : s0.cookies = none := hck0.trans (TcpLayerTopInv.ClockInv.cookies_none_of hRel.clock_inv rfl :)
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) := TcpLayerStepClock.step_clock_at_clock mem hclk0_eq
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, gseq, gack, gfl, -, -, gat, gtxt, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  have hseg_data_len : sg.text.val = seg.data.length := by
    have hp := hrec_raw.2.2.2.2.2.2.1
    rw [hp, gtxt, Slice.len_val]
    unfold TcpProtoSpec.payload TcpProtoSpec.headerLen
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader] at hph
    rw [List.length_drop, hph]; simp only [tcpOcts, List.length_map, Slice.length]
  have hseg_txt_lt : sg.text.val < 4294967296 := by
    have hmax := hrec_raw.2.1
    have hmax_le : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
      cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
    simp only [tcpOcts, List.length_map] at hmax
    rw [gtxt, Slice.len_val, Slice.length]; omega
  obtain ⟨ends, hends, hel, her, hen⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨rep, hrep, hrf_rst, hrf_ack, hrf_noack⟩ :=
    TcpLayerDispatch.reset_for_spec sg seg (by rw [hseg_hdr, gseq]) (by rw [hseg_hdr, gfl])
      hseg_data_len hseg_txt_lt
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok none := by
    obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
    obtain ⟨res, hres, hsome, -⟩ := find_for_spec laws.rows s0 n_cnt (hcnt0.trans hcnt) net
      decoded.fields.source_port decoded.fields.destination_port
    cases res with
    | none => exact hres
    | some j =>
      exfalso
      obtain ⟨rj, ⟨n2, hn2, hj_lt, hrj⟩, hm⟩ := hsome j rfl
      rw [hcnt0] at hn2; rw [hrow0_eq j] at hrj
      obtain ⟨res1, hres1, -, hnone1⟩ := find_for_spec laws.rows s n_cnt hcnt net
        decoded.fields.source_port decoded.fields.destination_port
      rw [hfind] at hres1; obtain rfl := ok_inj hres1
      have hno := hnone1 rfl j rj ⟨n2, hn2, hj_lt, hrj⟩
      rcases hm with hc | ⟨hl, -⟩
      · exact hno.1 hc
      · exact hno.2 hl
  have howed_len_ne : s0.owed_len ≠ Slice.len ((owedLaw laws).view s0.owed) := by
    intro heq; have hv := congrArg UScalar.val heq
    rw [Slice.len_val, hol0, ho0] at hv; omega
  obtain ⟨s2, howe, hs2_rows, hs2_key, hs2_turn, hs2_prep, hs2_built, hs2_rep, hs2_adv, hs2_dm, hs2_da,
      hs2_st, hs2_cap, hs2_none, hs2_some⟩ :=
    owe_with_ts_spec laws s0
      (by rw [ho0]; exact hRel.clock_inv.owed_cap_pos)
      (by rw [ho0]; exact hRel.clock_inv.owed_cap_ok)
      (by rw [ho0, hos0]; exact hRel.clock_inv.owed_start_lt)
      (by rw [ho0, hol0]; exact hlt_cap)
      ends rep 0#u8 none sg.stamps.isSome 0#u32 (TcpLayerTakeGeneral.stampEcr sg)
      (TcpEffect.reset_for_not_advise hrep)
  have hs2_clk : s2.clock = eff := (owe_with_ts_clock howe).trans hclk0_eq
  have hs2_gen : s2.generation = s.generation :=
    (TcpLayerGeneration.owe_with_ts_generation howe).trans hgen0
  have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
      else Tcp.take mem s net bytes syns now) = ok (.Closed, s2) := by
    rw [htk_eq]
    have hign_sg : syn_ignored sg.flags syns net = ok false := by rw [gfl]; exact hign
    exact TcpLayerTakeGeneral.of_run mem (.kept hclk0 hdec hsg hign_sg
      (.closed hfind0 (TcpLayerCookie.cookie_overflow_no_key mem _ _ _ _ _ (TcpLayerCookie.key_after_clock mem (by cookie_none) hclk0)) ((owedLaw laws).as_ref _) howed_len_ne hends hrep howe))
  let arr : HostForm.Arriving :=
    { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }
  have hrec_sw := received_swap (netOf net) (tcpOcts bytes.val) (.accept seg) hrec_raw
  have hacc : arr.Accepted := ⟨netSwap (netOf net), hnet_pair _ _, by rwa [hbytes_eq]⟩
  obtain ⟨syns', hsyns', hign_rfc⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg (by rw [hseg_hdr, gfl])
  rw [hsyns] at hsyns'; obtain rfl := ok_inj hsyns'
  rw [gfl, hign] at hign_rfc
  have hdisc_false : TcpProtoSpec.discardsSyn arr.arrival = false := by
    have h1 : TcpProtoSpec.discardsSyn
        ({ segment := seg
           broadcastDestination :=
             dg.directed_broadcast ||
               (match dg.link with | .Unicast => false | _ => true) ||
               (netSwap (netOf net)).localGroup
           sourceValid :=
             !dg.source_directed_broadcast &&
               !dg.source_anycast &&
               !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : TcpProtoSpec.Arrival) = false := by
      cases net <;> exact (ok_inj hign_rfc).symm
    rw [netOf_source_of_network hnet_of] at h1
    simpa [discardsSyn, HostForm.Arriving.arrival, arr, hbcast_eq, hsrcv_eq] using h1
  have notGroup : discardsBroadcast arr.arrival = false := hnot_broadcast
  have hpair_eq : arr.pair =
      ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arr, hseg_hdr]
  have hno_match : ∀ cs0,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs0 (tcpCookieTags none) →
      RowsInv mem laws config key none s cs0 l →
      arr.pair ∉ (held cs0 (toHostLog l)).tcbs ∧
      ∀ w ∈ (held cs0 (toHostLog l)).listening, ¬ w.takes arr.pair := by
    intro cs0 hreads0 hrows0
    obtain ⟨n_cnt, hcnt, -⟩ := hrows0.count_ok
    obtain ⟨res, hres, -, hnone⟩ := find_for_spec laws.rows s n_cnt hcnt net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres; obtain rfl := ok_inj hres
    constructor
    · intro hmem
      obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads0 hrows0 arr.pair).mp hmem
      rw [hpair_eq] at hpeq
      exact (hnone rfl j rj hsj).1
        ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hpeq⟩)
    · intro w hw htk
      obtain ⟨j, rj, hsj, hlis, hweq⟩ := (mem_held_listening_iff hreads0 hrows0 w).mp hw
      rw [← hweq, hpair_eq] at htk
      exact (hnone rfl j rj hsj).2
        ((matchesPeerListen_iff_takes rj srcA dstA net _ _ hnet_of).mpr ⟨hlis, htk⟩)
  let t := (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now
  have hcnt2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by rw [hs2_rows]; exact hcnt0
  have hrow2 : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := fun j => by
    rw [hs2_rows]; exact hrow0_eq j
  cases hrst : seg.header.flags.rst with
  | true =>
    have hrep_none : rep = .None := hrf_rst hrst
    subst hrep_none
    obtain ⟨hs2_len, hs2_view⟩ := hs2_none rfl
    let he : HostEv Msg := .closed t arr none
    have hclosed_ok : TcpProtoSpec.ClosedOk arr.arrival none := by
      simp [TcpProtoSpec.ClosedOk, HostForm.Arriving.arrival, arr, hrst]
    obtain ⟨hRel1, hAt, hOT, hreads1, hrows1, hnb1, hdue1⟩ := step_host_non_conn_with_rec_with
      (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff he hRel heff
      (fun _ _ hc => by simp [he] at hc) rfl rfl
      (fun cs0 hreads0 hrows0 => by
        obtain ⟨hnt, hnl⟩ := hno_match cs0 hreads0 hrows0
        exact ⟨hloc_eq, hacc, trivial, hnt, hnl, hclosed_ok⟩)
      (fun _ _ _ hc => by simp [he] at hc)
      (by simp [he, arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, hbelow_eq])
      (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
      (by simp [he, CallsEv.up, HostEv.up, ups, answer])
      (by simp [he, CallsEv.down, HostEv.down, downs, answer])
      hreads hrows hnb hdue
    obtain ⟨hRel2, hrows2, hnb2, hdue2⟩ := tcpTopRel_of_owed_view_eq_with (s := s1)
      (hs'_ck := by obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem howe; rw [h]; exact hck0)
      (by rw [hs2_view, ho0]) (hs2_st.trans hos0) (hs2_len.trans hol0)
      (hs2_key.trans hk0) (hs2_turn.trans ht0) (hs2_rep.trans hrep0) (hs2_adv.trans hadv0)
      (hs2_dm.trans hdm0) (hs2_da.trans hda0)
      hs2_clk hcnt2 hrow2 hRel1 hrows1 hnb1 hdue1
    exact ⟨s2, [.host he], htake_ok,
      ⟨hRel2, hcnt2, hrow2, hreads1, hrows2, hnb2, hdue2⟩, hAt, hOT⟩
  | false =>
    have hrep_ne : rep ≠ .None := by
      cases ha : seg.header.flags.ack with
      | true => rw [hrf_ack hrst ha]; simp
      | false => obtain ⟨a, heq, -⟩ := hrf_noack hrst ha; rw [heq]; simp
    obtain ⟨hs2_len, hs2_old, item, hs2_new, hitem_ends, hitem_tos, hitem_hop, -, -, -, hitem_rep⟩ := hs2_some hrep_ne
    have hitem_mss : item.syn_mss = 0#u16 :=
      owe_with_ts_item_syn_mss laws (by rw [ho0]; exact hRel.clock_inv.owed_cap_pos)
        (by rw [ho0]; exact hRel.clock_inv.owed_cap_ok) (by rw [ho0, hos0]; exact hRel.clock_inv.owed_start_lt)
        (by rw [ho0, hol0]; exact hlt_cap) howe hrep_ne hs2_new (by
          cases ha : seg.header.flags.ack with
          | true => rw [hrf_ack hrst ha]; simp
          | false => obtain ⟨a, heq, -⟩ := hrf_noack hrst ha; rw [heq]; simp)
    have hs2_ck : s2.cookies = s.cookies := by
      obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem howe; rw [h]; exact hck0
    have hitem_pair : endsToPair item.ends = arr.pair := by
      rw [hitem_ends, hpair_eq]
      cases srcA with
      | V4 a =>
        cases dstA with
        | V4 b =>
          simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
          subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
        | V6 _ => simp [TcpEffect.network_of_eq] at hnet_of
      | V6 a =>
        cases dstA with
        | V4 _ => simp [TcpEffect.network_of_eq] at hnet_of
        | V6 b =>
          simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
          subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
    have hnet_arr : HostForm.network arr.pair = some (netSwap (netOf net)) := by
      rw [hpair_eq]; exact hnet_pair _ _
    obtain ⟨r_seg, bs, hrep_ok, hmatch, hsp, hdp, hsq, hak, hfl, -, -⟩ :=
      build_owed_reset_seg arr (netSwap (netOf net)) item hnet_arr hitem_pair hitem_tos hitem_hop
    have hrst_ok : TcpProtoSpec.RstFormOk arr.seg r_seg :=
      rstFormOk_of_reset_for sg seg rep item r_seg (by rw [hseg_hdr, gseq]) (by rw [hseg_hdr, gack])
        (by rw [hseg_hdr, gfl]) hseg_data_len hseg_txt_lt hrst hrep
        (by cases rep <;> exact hitem_rep) hsp hdp hsq hak hfl
    let s2_base : Tcp M Bf Rn Rw Ow := { s2 with rows := s.rows }
    have heq2 : TcpRowsEquiv mem s2 s2_base :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt2, hrow2, rfl, rfl, rfl⟩
    let ev : CallsEv Msg := .closedOwe t arr r_seg bs
    let he : HostEv Msg := .closed t arr (some (r_seg, bs))
    have hclosed_ok : TcpProtoSpec.ClosedOk arr.arrival (some r_seg) := by
      rw [TcpProtoSpec.ClosedOk, hdisc_false, notGroup]
      simp only [HostForm.Arriving.arrival, arr, hrst, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨r_seg, rfl, hrst_ok⟩
    obtain ⟨hRel_base, hAt, hOT, hreads1, hrows_base, hnb_base, hdue_base⟩ := step_host_reply_owe_with
      (s' := s2_base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff ev he arr r_seg bs item hRel heff
      rfl (fun _ _ hc => by simp [he] at hc) rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ _ hc => by simp [ev] at hc)
      (fun cs0 hreads0 hrows0 => by
        obtain ⟨hnt, hnl⟩ := hno_match cs0 hreads0 hrows0
        exact ⟨hloc_eq, hacc, hrep_ok, hnt, hnl, hclosed_ok⟩)
      (fun _ _ _ hc => by simp [he] at hc)
      (by simp [ev, arr, CallsEv.below, tookBelow, answer, hbelow_eq])
      (by simp [ev, CallsEv.above, tookAbove, answer])
      (by simp [ev, CallsEv.up, ups, answer])
      (by simp [ev, CallsEv.down, downs, answer])
      rfl (hs2_key.trans hk0) (hs2_turn.trans ht0)
      (hs2_rep.trans hrep0) (hs2_adv.trans hadv0) (hs2_dm.trans hdm0)
      (hs2_da.trans hda0) hs2_clk (hs2_st.trans hos0)
      (by rw [hs2_cap, ho0]) (by rw [hs2_len, hol0]) hlt_cap
      (fun k hk => by
        have h1 := hs2_old k (by rw [hol0]; exact hk)
        rwa [ho0, hos0] at h1)
      (by rwa [ho0, hos0, hol0] at hs2_new)
      hmatch hreads hrows hnb hdue
    obtain ⟨hRel2, hrows2, hnb2, hdue2⟩ := tcpTopRel_of_rowsEquiv_with heq2 hRel_base hrows_base hnb_base hdue_base
    exact ⟨s2, [ev], htake_ok,
      ⟨hRel2, hcnt2, hrow2, hreads1, hrows2, hnb2, hdue2⟩, hAt, hOT⟩

theorem arrive_transport_closed_records [noCookie : NoCookieKey cookieKey] {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (hlt_cap : s.owed_len.val < ((owedLaw laws).view s.owed).length)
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
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    ArriveOblRecords mem laws config key cookieKey s cs l h now (.Upward (.Transport proto dg)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨next, events, took, same, atTime, onTime⟩ :=
    arrive_transport_closed_with now proto dg srcA dstA net bytes syns ce segIn decoded seg
      hRel hnet_of hdec hsyns hign hfind hlt_cap hrec_raw hseg_hdr hbytes_eq hloc_eq hnot_broadcast
      hbcast_eq hsrcv_eq hnet_pair hbelow_eq hreads hrows hnb hdue
  exact arriveOblRecords_of_rowsSame ⟨.Done, next, htake_arr _ _ took, trivial,
    Or.inl ⟨events, same, atTime, onTime, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

theorem arrive_transport_closed_plus [noCookie : NoCookieKey cookieKey] {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (hlt_cap : s.owed_len.val < ((owedLaw laws).view s.owed).length)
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
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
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
    ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    arrive_transport_closed_records now proto dg srcA dstA net bytes syns ce segIn decoded seg
      H.toRel hnet_of hdec hsyns hign hfind hlt_cap hrec_raw hseg_hdr hbytes_eq hloc_eq
      hnot_broadcast hbcast_eq hsrcv_eq hnet_pair hbelow_eq htake_arr reads rows notBefore due

/-- `arrive_transport_listener_zero_mss` at a named witness `cs`. -/
theorem arrive_transport_listener_zero_mss_records
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (input : SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (slot : Usize) (row : conn.Conn Bf Rn)
    (rel : TcpTopRel mem laws config key cookieKey host log events)
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admit : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (listen : row.state = .Listen)
    (localPort : decoded.fields.destination_port = row.ends.local_port)
    (room : host.owed_len.val < ((owedLaw laws).view host.owed).length)
    (rejected : ¬ ListenSynMssUsable row decoded)
    (synsRead : syns_of dg = ok sy)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (unicast : input.facts.broadcastDestination = false)
    (broadcast : input.facts.broadcastDestination =
      (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup))
    (sourceValid : input.facts.sourceValid =
      (!dg.source_directed_broadcast && !dg.source_anycast && !(netSwap (netOf net)).remoteGroup))
    (dispatch : ∀ (cs : Nat → List (Inc Msg)) (incoming : HostForm.Arriving),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey host cs log →
      incoming.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
                       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ →
      discardsSyn incoming.arrival = false → discardsBroadcast incoming.arrival = false →
      ∃ listener, Lookup.Dispatch (held cs (toHostLog log)) incoming.pair incoming.arrival (.listen listener) ∧
        Holds cs (toHostLog log) (slotRecordId slot row) (.listen listener))
    (offer : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey host cs log →
      row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (fin : (Flags.ofNat decoded.fields.flags.val).fin = false)
    (inputLocal : input.ip.localAddress = tcpToAddr dst)
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ = some (netSwap (netOf net)))
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (finish : ∀ r next,
      (if ce then Tcp.take_with_ce mem host net bytes sy true now
        else Tcp.take mem host net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, next))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey host cs log)
    (hnb : NotBeforeInv mem laws host cs log) (hdue : DueInv mem laws host cs log) :
    TakenOver mem config key cookieKey
      (fun s' l' h' => TcpTopRel mem laws config key cookieKey s' l' h' ∧
        RecordsStep mem laws config key cookieKey host cs s' l')
      host log events now (.Upward (.Transport proto dg)) := by
  obtain ⟨seg, rawReceive, header, options⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    cases net <;> exact rawReceive
  let incoming : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, seg⟩
  have incomingPair : incoming.pair =
      ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [incoming, Arriving.pair, header]
  have acceptedWire : incoming.Accepted := ⟨netSwap (netOf net),
    by rw [incomingPair]; exact pairNet _ _,
    by change Received _ input.bytes (.accept seg)
       rw [inputBytes]
       exact received_swap (netOf net) _ _ wire⟩
  have decodedFlags : seg.header.flags = Flags.ofNat decoded.fields.flags.val := by rw [header]
  obtain ⟨actualSyns, synsRun, guard⟩ := TcpLayerHost.syn_ignored_rfc dg net decoded.fields.flags seg decodedFlags
  have syEq := ok_inj (synsRun.symm.trans synsRead)
  subst actualSyns
  rw [admit] at guard
  have admitted : discardsSyn incoming.arrival = false := by
    have native : discardsSyn
        ({ segment := seg
           broadcastDestination := dg.directed_broadcast ||
             (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup
           sourceValid := !dg.source_directed_broadcast && !dg.source_anycast && !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : Arrival) = false := by
      cases net <;> exact (ok_inj guard).symm
    rw [netOf_source_of_network network] at native
    simpa [discardsSyn, HostForm.Arriving.arrival, incoming, broadcast, sourceValid] using native
  have notGroup : discardsBroadcast incoming.arrival = false := unicast
  obtain ⟨eff, start, clocked, back, sg, ends, present, echo, effVal, equiv, tick,
    rowMut, takeEq, segRead, endsRead, _, clockedReports, clockedAdvice, take⟩ :=
    take_listen_room now net bytes sy ce decoded slot row rel decode admit find selected listen room syn
  obtain ⟨sequence, acknowledgment, flags, _, _, text, _, stamps⟩ :=
    TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) sg segRead
  have sequenceWire : seg.header.seq = UInt32.ofNat sg.seq.val := by rw [header, sequence]
  have ackWire : seg.header.ack = UInt32.ofNat sg.ack.val := by rw [header, acknowledgment]
  have flagsWire : seg.header.flags = Flags.ofNat sg.flags.val := by rw [header, flags]
  have textWire : sg.text.val = seg.data.length := by
    rw [wire.2.2.2.2.2.2.1, text, Slice.len_val]
    unfold TcpProtoSpec.payload TcpProtoSpec.headerLen
    have offset := congrArg Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader] at offset
    rw [List.length_drop, offset]
    simp only [tcpOcts, List.length_map, Slice.length]
  have textBound : sg.text.val < 4294967296 := by
    have longest := wire.2.1
    have h : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
      cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
    simp only [tcpOcts, List.length_map] at longest
    rw [text, Slice.len_val, Slice.length]; omega
  obtain ⟨checkedEnds, endsRun, endsLocal, endsRemote, endsNet⟩ :=
    ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  have endsEq := ok_inj (endsRun.symm.trans endsRead)
  subst checkedEnds
  obtain ⟨wake, inc, latest, matched, _⟩ :=
    (hrows.slot_wf slot row selected).listener listen
  have rowOpen : row.opened = .Passive := by
    have logListens := (matched.listen_sync listen).2.1
    unfold listening at logListens
    simp only [Bool.and_eq_true, beq_iff_eq] at logListens
    have passive : openedPassively (entries inc.log) = true := by
      unfold openedPassively; rw [logListens.1.1.1]; rfl
    have native := matched.settings_sync.2.2.2.2.2.2.2.2.2
    rw [passive] at native
    cases mode : row.opened with
    | Active => rw [mode] at native; cases native
    | Passive => rfl
  have ordinary : row.reopen.from_tw = false := by
    cases read : row.reopen.from_tw
    · rfl
    · have conflicting := hrows.reopen_saved_sync slot row inc
        ⟨selected, by rw [listen]; exact conn.State.noConfusion, latest, matched⟩ read
      rw [listen] at conflicting; cases conflicting.1
  obtain ⟨startOwed, startHead, startLen, startKey, startTurn, _, _, startReports, startAdvice,
    startMask, startDeferred, startClock, startCount, startRows, startGen, startCookies, -⟩ := equiv
  have owed : clocked.owed = host.owed := tick.owed.trans startOwed
  have head : clocked.owed_start = host.owed_start := tick.owed_start.trans startHead
  have len : clocked.owed_len = host.owed_len := tick.owed_len.trans startLen
  have clock : clocked.clock = eff := tick.clock.trans startClock
  have clockedRoom : clocked.owed_len.val < ((owedLaw laws).view clocked.owed).length := by rwa [owed, len]
  let stepped : conn.Conn Bf Rn := { row with now := eff }
  have noRst : seg.header.flags.rst = false := by rw [header]; exact rst
  have noAck : seg.header.flags.ack = false := by rw [header]; exact ack
  have hasSyn : seg.header.flags.syn = true := by rw [header]; exact syn
  have noFin : seg.header.flags.fin = false := by rw [header]; exact fin
  obtain ⟨next, listener, answerAck, item, taken, nextRows, hlis_next, _, _, _, _, sameReports,
    _, _, cold, _, stored, itemEnds, itemSeq, itemAck, itemFlags, _, _, _, _, resetRun,
    accepted, restored, offset, mask, accepts, restore, shape, clear, enqueue⟩ :=
    take_listener_zero_mss_with_room laws start clocked net bytes sy ce eff eff decoded sg seg
      slot stepped back ends false present echo take endsRead clockedRoom
      (by rw [owed]; exact rel.clock_inv.owed_cap_ok)
      (by rw [owed, head]; exact rel.clock_inv.owed_start_lt)
      (Nat.le_refl _) wake listen rowOpen ordinary rejected stamps flagsWire sequenceWire textWire textBound
      noRst noAck hasSyn noFin
  let writes : Tcp M Bf Rn Rw Ow :=
    { clocked with rows := back (some listener), reports_owed := listener.reports.pending || clocked.reports_owed }
  obtain ⟨queued, enqueueRun, _, nextKey, nextTurn, _, _, nextReports, nextAdvice, nextMask,
    nextDeferred, nextHead, nextCap, _, queuedMarks⟩ :=
    owe_with_ts_spec_full laws writes (by rw [show writes.owed = host.owed from owed]; exact rel.clock_inv.owed_cap_pos)
      (by rw [show writes.owed = host.owed from owed]; exact rel.clock_inv.owed_cap_ok)
      (by rw [show writes.owed = host.owed from owed, show writes.owed_start = host.owed_start from head];
          exact rel.clock_inv.owed_start_lt)
      clockedRoom ends (.ResetAck answerAck) 0#u8 none present 0#u32 echo
  have enqueue : Tcp.owe_with_ts mem writes ends (.ResetAck answerAck) 0#u8 none present 0#u32 echo = ok next := enqueue
  have queuedEq := ok_inj (enqueueRun.symm.trans enqueue)
  subst queued
  obtain ⟨nextLen, oldItems, queuedItem, itemStored, _, itemTos, itemHop, _, _, _, itemMss, _⟩ :=
    queuedMarks (by intro h; cases h)
  have itemEq := Option.some.inj (itemStored.symm.trans stored)
  subst queuedItem
  have itemPair : endsToPair item.ends = incoming.pair := by
    rw [itemEnds, incomingPair]
    cases src with
    | V4 a =>
      cases dst with
      | V4 b =>
        simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at network
        subst net; simp [endsToPair, endsNet, endsLocal, endsRemote, tcpToAddr]
      | V6 _ => simp [TcpEffect.network_of_eq] at network
    | V6 a =>
      cases dst with
      | V4 _ => simp [TcpEffect.network_of_eq] at network
      | V6 b =>
        simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at network
        subst net; simp [endsToPair, endsNet, endsLocal, endsRemote, tcpToAddr]
  obtain ⟨reply, wireReply, encoded, itemMatches, sp, dp, sq, ak, replyFlags, _, _⟩ :=
    build_owed_reset_seg incoming (netSwap (netOf net)) item
      (by rw [incomingPair]; exact pairNet _ _) itemPair itemTos itemHop
  have exactReset : RstFormOk seg reply :=
    rstFormOk_of_reset_for sg seg (.ResetAck answerAck) item reply sequenceWire ackWire flagsWire textWire
      textBound noRst resetRun ⟨itemSeq, itemAck, itemFlags⟩ sp dp sq ak replyFlags
  let form := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
  let t := form.clock log now
  let ev : CallsEv Msg := .listenOwe t (slotRecordId slot row) incoming reply wireReply
  let he : HostEv Msg := .listen t (slotRecordId slot row) incoming (some (reply, wireReply))
  let base : Tcp M Bf Rn Rw Ow := { next with rows := host.rows }
  have nextClock := (TcpLayerTopHandshakeArriveBase.owe_with_ts_clock enqueue).trans clock
  have reports : next.reports_owed = host.reports_owed := by
    rw [nextReports]
    change (listener.reports.pending || clocked.reports_owed) = host.reports_owed
    rw [sameReports]
    by_cases enabled : host.reports_owed = true
    · have pending : clocked.reports_owed = true := clockedReports.trans (startReports.trans enabled)
      simp [enabled, pending]
    · have disabled : host.reports_owed = false := Bool.eq_false_iff.mpr enabled
      have noReport : stepped.reports.pending = false :=
        rel.host_queue.reports_owed_sound disabled slot row selected
      have clockedDisabled : clocked.reports_owed = false := clockedReports.trans (startReports.trans disabled)
      simp [disabled, noReport, clockedDisabled]
  obtain ⟨baseRel, atTime, onTime, hreads', hrows_base, hnb_base, hdue_base⟩ := step_host_reply_owe_with
    (s' := base) (xs := [.below (.Upward (.Transport proto dg))])
    (hs'_gen := (TcpLayerGeneration.owe_with_ts_generation enqueue).trans (tick.generation.trans startGen))
    (hs'_ck := by
      obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem enqueue
      show next.cookies = host.cookies
      rw [h]
      exact tick.cookies.trans startCookies)
    now eff ev he incoming reply wireReply item rel effVal
    rfl (fun _ _ h => by simp [he] at h) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h => by simp [ev] at h)
    (fun cs0 reads0 rows0 => by
      obtain ⟨listener0, routes, holds⟩ := dispatch cs0 incoming reads0 rows0 incomingPair admitted notGroup
      refine ⟨inputLocal, acceptedWire, encoded, listener0, routes, holds, ?_⟩
      exact listen_zero_mss_reply_ok row decoded incoming.arrival reply _
        rejected options (offer cs0 reads0 rows0) admitted notGroup hasSyn noRst noFin exactReset)
    (fun _ _ _ h => by simp [he] at h)
    (by simp [ev, incoming, CallsEv.below, tookBelow, below])
    (by simp [ev, CallsEv.above, tookAbove])
    (by simp [ev, CallsEv.up, ups])
    (by simp [ev, CallsEv.down, downs])
    rfl (nextKey.trans (tick.key_eq.trans startKey)) (nextTurn.trans (tick.turn.trans startTurn))
    reports (nextAdvice.trans (clockedAdvice.trans startAdvice))
    (nextMask.trans (tick.deferred_mask.trans startMask))
    (nextDeferred.trans (tick.deferred_at.trans startDeferred)) nextClock
    (nextHead.trans head) (nextCap.trans (congrArg (fun q => ((owedLaw laws).view q).length) owed))
    (by rw [show writes.owed_len = host.owed_len from len] at nextLen; exact nextLen) room
    (fun k hk => by
      have preserved := oldItems k (by rw [show writes.owed_len = host.owed_len from len]; exact hk)
      simpa only [show writes.owed = host.owed from owed, show writes.owed_start = host.owed_start from head] using preserved)
    (by simpa only [owed, head, len] using stored) itemMatches
    hreads hrows hnb hdue
  obtain ⟨count, rowReads⟩ := laws.rows.2.1 clocked.rows slot stepped back rowMut listener
  have replaced : TcpLayerTopTimersTickFrame.SlotUpdate mem base next slot listener := by
    refine { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl,
             deferred_mask := rfl, deferred_at := rfl, count := ?_, other := ?_,
             at_row := ?_ }
    · rw [nextRows]; exact count.trans (tick.count.trans startCount)
    · intro j different
      rw [nextRows, rowReads j, ite_eq_right different, tick.other j different]
      exact startRows j
    · rw [nextRows, rowReads slot, ite_eq_left rfl]
  obtain ⟨related, hrows_next, hnb_next, hdue_next⟩ := replace_listener_after_zero_mss_with baseRel
    hreads' hrows_base hnb_base hdue_base
    (show SlotSome mem base slot row from selected) listen (endsLocal.trans localPort) nextClock
    (by simpa only [stepped] using accepts) restore shape cold clear replaced rfl rfl
  refine ⟨next, [ev], finish (.Row slot) next (takeEq.trans taken),
    ⟨related, cs, hreads', hrows_next, hnb_next, hdue_next, fun hold => ?_⟩, atTime, onTime⟩
  exact recordsInv_gone hold replaced.count replaced.other selected replaced.at_row
    (by change ¬ HasFourTuple listener.incarnation.state; rw [hlis_next]; exact id)
    (fun _ _ => rfl)

theorem arrive_transport_listener_zero_mss_plus
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (input : SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (slot : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key cookieKey host log events)
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admit : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (listen : row.state = .Listen)
    (localPort : decoded.fields.destination_port = row.ends.local_port)
    (room : host.owed_len.val < ((owedLaw laws).view host.owed).length)
    (rejected : ¬ ListenSynMssUsable row decoded)
    (synsRead : syns_of dg = ok sy)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (unicast : input.facts.broadcastDestination = false)
    (broadcast : input.facts.broadcastDestination =
      (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup))
    (sourceValid : input.facts.sourceValid =
      (!dg.source_directed_broadcast && !dg.source_anycast && !(netSwap (netOf net)).remoteGroup))
    (dispatch : ∀ (cs : Nat → List (Inc Msg)) (incoming : HostForm.Arriving),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey host cs log →
      incoming.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
                       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ →
      discardsSyn incoming.arrival = false → discardsBroadcast incoming.arrival = false →
      ∃ listener, Lookup.Dispatch (held cs (toHostLog log)) incoming.pair incoming.arrival (.listen listener) ∧
        Holds cs (toHostLog log) (slotRecordId slot row) (.listen listener))
    (offer : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey host cs log →
      row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (fin : (Flags.ofNat decoded.fields.flags.val).fin = false)
    (inputLocal : input.ip.localAddress = tcpToAddr dst)
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ = some (netSwap (netOf net)))
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (finish : ∀ r next,
      (if ce then Tcp.take_with_ce mem host net bytes sy true now
        else Tcp.take mem host net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, next)) :
    ArriveOblPlus mem laws config key cookieKey host log events now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    (arrive_transport_listener_zero_mss_records now proto dg src dst net bytes sy ce input decoded
      slot row H.toRel network decode admit find selected listen localPort room rejected synsRead
      inputBytes unicast broadcast sourceValid dispatch offer rst ack syn fin inputLocal pairNet below
      finish reads rows notBefore due).over

/-- `arrive_transport_listen_non_syn` at a named witness `cs`, at any cookie key: the
arrival is taken over the relation with the records step from `s` and `cs`. When the
confirm hook leaves the host as it was, the take bumps only the listener row's `now` to
`eff`; a confirming <ACK> it seats (RFC 4987 §3.6) is `listen_seated_taken`. -/
theorem arrive_transport_listen_non_syn_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hnon_syn : seg.header.flags.rst = true ∨ seg.header.flags.ack = true ∨
      seg.header.flags.syn = false ∨ seg.header.flags.fin = true)
    (hnot_full : (seg.header.flags.rst = false ∧ seg.header.flags.ack = true) →
      s.owed_len.val < ((owedLaw laws).view s.owed).length)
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
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TakenOver mem config key cookieKey
      (fun s' l' h' => TcpTopRel mem laws config key cookieKey s' l' h' ∧
        RecordsStep mem laws config key cookieKey s cs s' l')
      s l h now (.Upward (.Transport proto dg)) := by
  have front : TcpLayerCookieListenSplit.ListenFront mem laws config key cookieKey s l h now proto dg
      srcA dstA net bytes syns ce segIn decoded seg at_ row :=
    ⟨hRel, hnet_of, hdec, hsyns, hign, hfind, hslot, hlis, hnon_syn, hnot_full, hrec_raw, hseg_hdr,
      hbytes_eq, hloc_eq, hnot_broadcast, hbcast_eq, hsrcv_eq, hnet_pair, hbelow_eq, htake_arr⟩
  have hnot_est : ∀ j rj,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some j) →
      SlotSome mem s j rj → rj.state ≠ .Established := by
    intro j rj hf hsj
    rw [hfind] at hf; obtain rfl := Option.some.inj (ok_inj hf)
    obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
    rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
    rw [hlis]; intro hc; cases hc
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := take_eq_take_general_of_phase1 now net bytes syns ce
    decoded seg hRel hnot_est hrec_raw hseg_hdr
  obtain ⟨eff', hclk', heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  have heq0c := heq0
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq, hgen0, hck0, -⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hp0 hb0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq hgen0 hck0
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) := TcpLayerStepClock.step_clock_at_clock mem hclk0_eq
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, gseq, gack, gfl, -, -, gat, gtxt, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  obtain ⟨ends, hends, hel, her, hen⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
  have hrow_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hrow0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some row) := by
    rw [hrow0_eq at_]; exact hrow_at
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem s s0 net _ _ hcnt0 hrow0_eq _ hfind
  have hwk_far : row.timers.wake = seq.FAR :=
    ((hrows.slot_wf at_ row hslot).listener hlis).1
  have htw_at_far : row.incarnation.tw_at_far = false :=
    (hnb.time_wait_only at_ row hslot (by simp [ClosingTimerInactive, hlis])).2
  have hrow_now_le : row.now.val ≤ eff.val :=
    Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (by rw [heff]; exact Nat.le_max_left _ _)
  have hwk_rch : seq.reached row.timers.wake eff = ok false := by
    rw [hwk_far]; exact TcpLayerTier1.reached_far _
  let row1 : conn.Conn Bf Rn := { row with now := eff }
  obtain ⟨o_mut, back, ho_mut, hmut⟩ := laws.rows.1 s0.rows at_
  rw [hrow0] at ho_mut; obtain rfl := ok_inj ho_mut
  obtain ⟨hcnt_b1, hrow_b1⟩ := laws.rows.2.1 s0.rows at_ row back hmut row1
  let s0_ticked : Tcp M Bf Rn Rw Ow := { s0 with rows := back (some row1) }
  obtain ⟨o_mut2, back2, ho_mut2, hmut2⟩ := laws.rows.1 s0_ticked.rows at_
  have ho_mut2_eq : o_mut2 = some row1 := by
    have h1 := hrow_b1 at_; simp only [↓reduceIte] at h1
    exact ok_inj (ho_mut2.symm.trans h1)
  subst ho_mut2_eq
  obtain ⟨hcnt_b2, hrow_b2⟩ := laws.rows.2.1 s0_ticked.rows at_ row1 back2 hmut2 row1
  have hcnt_b : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back2 (some row1)) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s0.rows := hcnt_b2.trans hcnt_b1
  have hrow_b : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back2 (some row1)) j =
      if j = at_ then ok (some row1) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j := fun j => by
    rw [hrow_b2 j]; by_cases hja : j = at_
    · simp [hja]
    · simp only [hja, ↓reduceIte]; dsimp only [s0_ticked]; rw [hrow_b1 j]; simp [hja]
  let arr : HostForm.Arriving :=
    { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }
  have hrec_sw := received_swap (netOf net) (tcpOcts bytes.val) (.accept seg) hrec_raw
  have hacc : arr.Accepted := ⟨netSwap (netOf net), hnet_pair _ _, by rwa [hbytes_eq]⟩
  obtain ⟨syns', hsyns', hign_rfc⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg (by rw [hseg_hdr, gfl])
  rw [hsyns] at hsyns'; obtain rfl := ok_inj hsyns'
  rw [gfl, hign] at hign_rfc
  have hdisc_false : TcpProtoSpec.discardsSyn arr.arrival = false := by
    have h1 : TcpProtoSpec.discardsSyn
        ({ segment := seg
           broadcastDestination :=
             dg.directed_broadcast ||
               (match dg.link with | .Unicast => false | _ => true) ||
               (netSwap (netOf net)).localGroup
           sourceValid :=
             !dg.source_directed_broadcast &&
               !dg.source_anycast &&
               !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : TcpProtoSpec.Arrival) = false := by
      cases net <;> exact (ok_inj hign_rfc).symm
    rw [netOf_source_of_network hnet_of] at h1
    simpa [discardsSyn, HostForm.Arriving.arrival, arr, hbcast_eq, hsrcv_eq] using h1
  have notGroup : discardsBroadcast arr.arrival = false := hnot_broadcast
  have hpair_eq : arr.pair =
      ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arr, hseg_hdr]
  let nm := slotRecordId at_ row
  let w : Lookup.Awaits AddressesRoutes.Address :=
    ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
  have hdisp_listen : ∀ cs0,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs0 (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey s cs0 l →
      Lookup.Dispatch (held cs0 (toHostLog l)) arr.pair arr.arrival (.listen w) ∧
      Holds cs0 (toHostLog l) nm (.listen w) := by
    intro cs0 hreads0 hrows0
    obtain ⟨n2, hn2, -⟩ := hrows0.count_ok
    obtain ⟨res, hres, hsome, -⟩ := find_for_spec laws.rows s n2 hn2 net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres; obtain rfl := ok_inj hres
    obtain ⟨row', ⟨_, _, _, hr'⟩, hm'⟩ := hsome at_ rfl
    rw [hrow_at] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
    have hml : MatchesPeerListen row net decoded.fields.destination_port ∧
        ∀ j r', SlotSome mem s j r' → ¬ MatchesPeerConn r' net decoded.fields.source_port decoded.fields.destination_port := by
      rcases hm' with hc | hl
      · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, hlis] at hc)
      · exact hl
    have hwtk : w.takes arr.pair := by
      rw [hpair_eq]
      exact ((matchesPeerListen_iff_takes row srcA dstA net _ _ hnet_of).mp hml.1).2
    have hnt : arr.pair ∉ (held cs0 (toHostLog l)).tcbs := by
      intro hmem
      obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads0 hrows0 arr.pair).mp hmem
      rw [hpair_eq] at hpeq
      exact hml.2 j rj hsj ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hpeq⟩)
    have hw_mem : w ∈ (held cs0 (toHostLog l)).listening :=
      (mem_held_listening_iff hreads0 hrows0 w).mpr ⟨at_, row, hslot, hlis, rfl⟩
    exact ⟨⟨Bool.or_eq_false_iff.mpr ⟨notGroup, hdisc_false⟩, hnt, hw_mem, hwtk⟩,
      congrArg Lookup.Records.listening (recordAt_listen hreads0 hrows0 hslot hlis)⟩
  have hrep_b : (row.reports.pending || s0.reports_owed) = s0.reports_owed := by
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      cases hro : s0.reports_owed with
      | true => rfl
      | false =>
        exfalso
        have := hRel.host_queue.reports_owed_sound (by rw [← hrep0, hro]) at_ row hslot
        rw [hp] at this; cases this
  have hadv_b : (row.retrans.negative_advice_owed || s0.advice_owed) = s0.advice_owed := by
    cases ha_adv : row.retrans.negative_advice_owed with
    | false => rfl
    | true =>
      cases hao : s0.advice_owed with
      | true => rfl
      | false =>
        exfalso
        have := hRel.host_queue.advice_owed_sound (by rw [← hadv0, hao]) at_ row hslot
        rw [ha_adv] at this; cases this
  have hnow_b : (if eff > row.now then eff else row.now) = eff := by
    split
    · rfl
    · apply UScalar.eq_of_val_eq; rename_i hng; change ¬ (row.now.val < eff.val) at hng; omega
  have htick_take : Tcp.tick_row_for_take mem s0 at_ eff = ok (false, s0_ticked) := by
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem s0 at_ eff row back hmut
      (by rw [hwk_far]; intro h0; exact Nat.lt_irrefl _ h0.2)
      (by rw [htw_at_far]; intro h0; cases h0.2)
      (by change row.state ≠ .Closed; rw [hlis]; intro h0; cases h0)]
    rw [hnow_b, hrep_b, hadv_b]
  have notTimeWait : row1.incarnation.state ≠ .TimeWait := by
    change row.state ≠ .TimeWait
    rw [hlis]; nofun
  have harr_row_listen1 : ∀ rep row',
      listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff = ok (rep, row') →
      arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
        ce (TcpEffect.rowSynOffer row1 sg) eff =
        ok (rep, row') := by
    intro rep row' hl_ok
    simp only [TcpEffect.arrive_row_with_eq]
    have hng : ¬ (eff > row1.now) := by dsimp only [row1]; intro h; exact Nat.lt_irrefl _ h
    simp only [hng, ↓reduceIte, bind_ok]
    have hwk1 : seq.reached row1.timers.wake eff = ok false := hwk_rch
    rw [hwk1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hr1_id : ({ row1 with now := row1.now } : conn.Conn Bf Rn) = row1 := rfl
    have hr1_st : row1.incarnation.state = .Listen := hlis
    rw [hr1_id, hr1_st]; dsimp only; rw [hends, bind_ok]; exact hl_ok
  let seg_ts_present : Bool := sg.stamps.isSome
  let seg_ts_ecr : U32 := match sg.stamps with | none => 0#u32 | some (v, _) => v
  have hs0eta : ({ s0 with clock := eff } : Tcp M Bf Rn Rw Ow) = s0 := by rw [← hclk0_eq]
  have hclk0' : Tcp.step_clock mem s0 eff = ok (eff, { s0 with clock := eff }) := by rw [hs0eta]; exact hclk0
  have hfind0' : Tcp.find_for mem { s0 with clock := eff } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) := by rw [hs0eta]; exact hfind0
  have htick_take' : Tcp.tick_row_for_take mem { s0 with clock := eff } at_ eff = ok (false, s0_ticked) := by
    rw [hs0eta]; exact htick_take
  have hign_sg : syn_ignored sg.flags syns net = ok false := by rw [gfl]; exact hign
  have hmarks : TcpLayerTopHandshakeSynRecvTake.StampMarks sg seg_ts_present seg_ts_ecr := by
    cases hs : sg.stamps with
    | none => exact Or.inl ⟨hs, by simp [seg_ts_present, hs], by simp [seg_ts_ecr, hs]⟩
    | some p => exact Or.inr ⟨p.2, by simp [seg_ts_ecr, hs], by simp [seg_ts_present, hs]⟩
  have hrep_row1 : (row1.reports.pending || s0_ticked.reports_owed) = s0.reports_owed := hrep_b
  have hrow_ticked : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0_ticked.rows at_ =
      ok (some row1) := by
    dsimp only [s0_ticked]; rw [hrow_b1 at_]; simp
  have flagsEq : TcpProtoSpec.Flags.ofNat sg.flags.val = seg.header.flags := by rw [hseg_hdr, gfl]
  -- The take on the listener when the confirm hook leaves the host as it was.
  have takeQuiet : ∀ {wr : Bool},
      cookie.Tcp.open_cookie_listener mem s0_ticked at_ net decoded sg syns eff 0#u32 = ok s0_ticked →
      (s0_ticked.owed_len = Slice.len ((owedLaw laws).view s0_ticked.owed) →
        Tcp.row_would_owe_reset mem s0_ticked at_ sg = ok wr) →
      (s0_ticked.owed_len = Slice.len ((owedLaw laws).view s0_ticked.owed) →
        Tcp.listen_syn_would_owe_reset mem s0_ticked at_ sg decoded.options.mss = ok false) →
      TcpLayerTopHandshakeTakeRow.TakeOut mem laws s0 net bytes syns ce eff eff decoded sg at_
        s0_ticked row1 back2 ends wr seg_ts_present seg_ts_ecr :=
    fun quiet wouldReset opens =>
      TcpLayerCookieListenSplit.takeOut_of_lookup mem laws hclk0' hdec hsg hign_sg
        (.kept hfind0' htick_take') quiet hmarks hmut2 notTimeWait hends wouldReset opens
  have hrst_iff : ((sg.flags &&& arrive.RST) != 0#u8) = true ↔ seg.header.flags.rst = true := by
    rw [flag_test_iff_bit sg.flags arrive.RST 2 (by simp [arrive.RST_eq]) (by omega), hseg_hdr, gfl]; rfl
  have hack_iff : ((sg.flags &&& arrive.ACK) != 0#u8) = true ↔ seg.header.flags.ack = true := by
    rw [flag_test_iff_bit sg.flags arrive.ACK 4 (by simp [arrive.ACK_eq]) (by omega), hseg_hdr, gfl]; rfl
  have hsyn_iff : ((sg.flags &&& arrive.SYN) != 0#u8) = true ↔ seg.header.flags.syn = true := by
    rw [flag_test_iff_bit sg.flags arrive.SYN 1 (by simp [arrive.SYN_eq]) (by omega), hseg_hdr, gfl]; rfl
  have hfin_iff : ((sg.flags &&& arrive.FIN) != 0#u8) = true ↔ seg.header.flags.fin = true := by
    rw [flag_test_iff_bit sg.flags arrive.FIN 0 (by simp [arrive.FIN_eq]) (by omega), hseg_hdr, gfl]; rfl
  let t := (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now
  have hfinish_none : (seg.header.flags.rst = true ∨
      (seg.header.flags.rst = false ∧ seg.header.flags.ack = false ∧
        (seg.header.flags.syn = false ∨ seg.header.flags.fin = true))) →
      TakenOver mem config key cookieKey
        (fun s' l' h' => TcpTopRel mem laws config key cookieKey s' l' h' ∧
          RecordsStep mem laws config key cookieKey s cs s' l')
        s l h now (.Upward (.Transport proto dg)) := by
    intro hcase
    have hl_ok : listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff = ok (.None, row1) := by
      have hspec := listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff
      rcases hcase with hr | ⟨hr, ha, hdrop⟩
      · exact hspec.1 (hrst_iff.mpr hr)
      · exact hspec.2.2.2
          (by by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hr] at this; cases this)
          (by by_contra hne; have := hack_iff.mp (by simp [hne]); rw [ha] at this; cases this)
          (hdrop.imp (fun hs => by by_contra hne; have := hsyn_iff.mp (by simp [hne]); rw [hs] at this; cases this)
            (fun hf => hfin_iff.mpr hf))
    have hrwor_false : Tcp.row_would_owe_reset mem s0_ticked at_ sg = ok false := by
      have hrow_t : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0_ticked.rows at_ = ok (some row1) := by
        dsimp only [s0_ticked]; rw [hrow_b1 at_]; simp
      rcases hcase with hr | ⟨hr, ha, -⟩
      · exact TcpLayerRowWouldOweReset.reset_eq mem hrow_t (by simpa using hrst_iff.mpr hr)
      · have noRst : (sg.flags &&& arrive.RST) = 0#u8 := by
          by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hr] at this; cases this
        have noAck : (sg.flags &&& arrive.ACK) = 0#u8 := by
          by_contra hne; have := hack_iff.mp (by simp [hne]); rw [ha] at this; cases this
        rw [TcpLayerRowWouldOweReset.listen_eq mem hrow_t hlis noRst, noAck]; simp
    have opening : Tcp.listen_syn_would_owe_reset mem s0_ticked at_ sg decoded.options.mss = ok false := by
      have selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0_ticked.rows at_ = ok (some row1) := by
        dsimp only [s0_ticked]; rw [hrow_b1 at_]; simp
      rw [TcpLayerTier1.listen_syn_would_owe_reset_spec mem s0_ticked at_ row1 sg
        decoded.options.mss selected hlis]
      have flags : TcpProtoSpec.Flags.ofNat sg.flags.val = seg.header.flags := by rw [hseg_hdr, gfl]
      rw [flags]
      rcases hcase with rst | ⟨_, _, hdrop⟩
      · simp [rst]
      · rcases hdrop with syn | fin
        · simp [syn]
        · simp [fin]
    let s2 : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row1), reports_owed := s0.reports_owed }
    have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
        else Tcp.take mem s net bytes syns now) = ok (.Row at_, s2) := by
      rw [htk_eq]
      have quiet : TcpLayerCookieQuiet.ConfirmQuiet s0_ticked row1 sg := by
        rcases hcase with hr | ⟨-, ha, -⟩
        · exact TcpLayerCookieQuiet.quiet_of_rst (by rw [flagsEq]; exact hr)
        · exact TcpLayerCookieQuiet.quiet_of_no_ack (by rw [flagsEq]; exact ha)
      have hgo := (takeQuiet (TcpLayerCookieQuiet.open_cookie_listener_quiet mem hrow_ticked quiet)
        (fun _ => hrwor_false) (fun _ => opening)).2
        (fun h0 => by cases h0.2) .None row1 0#u8 none (harr_row_listen1 .None row1 hl_ok)
        ⟨fun _ => ⟨rfl, rfl⟩, fun h0 => absurd hlis h0.2⟩
      rw [hgo.1 rfl, hrep_row1]
    have harr := htake_arr (.Row at_) s2 htake_ok
    let he : HostEv Msg := .listen t nm arr none
    have hlis_ok (offer : Bool) : TcpProtoSpec.ListenOk offer arr.arrival .ignore true := by
      rcases hcase with hr | ⟨hr, ha, hdrop⟩
      · exact Or.inr (Or.inr (Or.inl hr))
      · exact Or.inr (Or.inr (Or.inr ⟨hr, ha, hdrop.imp id (fun hf => ⟨rfl, hf⟩)⟩))
    obtain ⟨hRel1, hAt, hOT, hreads1, hrows1, hnb1, hdue1⟩ := step_host_non_conn_with_rec_with
      (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff he hRel heff
      (fun _ _ hc => by simp [he] at hc) rfl rfl
      (fun cs0 hreads0 hrows0 => by
        obtain ⟨hd, hh⟩ := hdisp_listen cs0 hreads0 hrows0
        exact ⟨hloc_eq, hacc, trivial, w, hd, hh, hlis_ok _⟩)
      (fun _ _ _ hc => by simp [he] at hc)
      (by simp [he, arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, hbelow_eq])
      (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
      (by simp [he, CallsEv.up, HostEv.up, ups, answer])
      (by simp [he, CallsEv.down, HostEv.down, downs, answer])
      hreads hrows hnb hdue
    have hcnt2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := hcnt_b.trans hcnt0
    have hother2 : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := fun j hne => by
      dsimp only [s2]; rw [hrow_b j]; simp [hne, hrow0_eq j]
    have hat2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some row1) := by
      dsimp only [s2]; rw [hrow_b at_]; simp
    obtain ⟨hRel2, hrows2, hnb2, hdue2⟩ := replace_listen_row_now_with (s := s) (s_a := s2) (s_b := s1)
      at_ eff row hlis ho0 hos0 hol0 hk0 ht0 hrep0 hadv0 hdm0 hda0 hclk0_eq rfl
      hcnt2 rfl hother2 hat2 hslot hRel1 hreads1 hrows1 hnb1 hdue1
    exact ⟨s2, [.host he], harr,
      recordsStep_of_rowBump
        ⟨hRel2, hreads1, hrows2, hnb2, hdue2, hcnt2, at_, row, eff, hslot, hrow_now_le, hother2, hat2⟩,
      hAt, hOT⟩
  cases hrst : seg.header.flags.rst with
  | true => exact hfinish_none (Or.inl hrst)
  | false =>
    cases hack : seg.header.flags.ack with
    | false =>
      have hdrop : seg.header.flags.syn = false ∨ seg.header.flags.fin = true := by
        rcases hnon_syn with h1 | h1 | h1 | h1
        · rw [hrst] at h1; cases h1
        · rw [hack] at h1; cases h1
        · exact Or.inl h1
        · exact Or.inr h1
      exact hfinish_none (Or.inr ⟨hrst, hack, hdrop⟩)
    | true =>
      -- The confirm hook on the listener: a confirming <ACK> it seats, or the host as it was.
      rcases TcpLayerCookieListenSplit.confirm_cases laws (net := net) (decoded := decoded) (sg := sg)
          (syns := syns) (eff := eff) hrow_ticked with quietRun | seated
      rotate_left
      · exact TcpLayerCookieListenSplit.listen_seated_taken front
          ⟨hclk, heq0c, htk_eq, hsg, htick_take⟩ seated hreads hrows hnb hdue
      have hlt_cap : s.owed_len.val < ((owedLaw laws).view s.owed).length := hnot_full ⟨hrst, hack⟩
      have hl_ok : listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff = ok (.Reset sg.ack, row1) :=
        (listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff).2.1
          (by by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hrst] at this; cases this)
          (hack_iff.mpr hack)
      have howed_len_ne : s0_ticked.owed_len ≠ Slice.len ((owedLaw laws).view s0_ticked.owed) := by
        intro heq; have hv := congrArg UScalar.val heq
        dsimp only [s0_ticked] at hv; rw [Slice.len_val, hol0, ho0] at hv; omega
      let s0_row : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row1), reports_owed := s0.reports_owed }
      obtain ⟨s2, howe, hs2_rows, hs2_key, hs2_turn, hs2_prep, hs2_built, hs2_rep, hs2_adv, hs2_dm, hs2_da,
          hs2_st, hs2_cap, -, hs2_some⟩ :=
        owe_with_ts_spec laws s0_row
          (by rw [ho0]; exact hRel.clock_inv.owed_cap_pos)
          (by rw [ho0]; exact hRel.clock_inv.owed_cap_ok)
          (by rw [ho0, hos0]; exact hRel.clock_inv.owed_start_lt)
          (by rw [ho0, hol0]; exact hlt_cap)
          ends (.Reset sg.ack) 0#u8 none seg_ts_present 0#u32 seg_ts_ecr
      have hts0 : TcpLayerTopCloseSpec.resetTimestampValue row1 = 0#u32 := by
        unfold TcpLayerTopCloseSpec.resetTimestampValue
        rw [show row1.incarnation.state = .Listen from hlis]
      have hs2_clk : s2.clock = eff := (owe_with_ts_clock howe).trans hclk0_eq
      have hs2_gen : s2.generation = s.generation :=
        (TcpLayerGeneration.owe_with_ts_generation howe).trans hgen0
      obtain ⟨hs2_len, hs2_old, item, hs2_new, hitem_ends, hitem_tos, hitem_hop, -, -, -, hitem_rep⟩ :=
        hs2_some (by simp)
      have hitem_mss : item.syn_mss = 0#u16 :=
        owe_with_ts_item_syn_mss laws (by rw [ho0]; exact hRel.clock_inv.owed_cap_pos)
          (by rw [ho0]; exact hRel.clock_inv.owed_cap_ok) (by rw [ho0, hos0]; exact hRel.clock_inv.owed_start_lt)
          (by rw [ho0, hol0]; exact hlt_cap) howe (by simp) hs2_new
      have hs2_ck : s2.cookies = s.cookies := by
        obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem howe; rw [h]; exact hck0
      have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
          else Tcp.take mem s net bytes syns now) = ok (.Row at_, s2) := by
        rw [htk_eq]
        have hgo := (takeQuiet (wr := false) quietRun
          (fun h0 => absurd h0 howed_len_ne) (fun h0 => absurd h0 howed_len_ne)).2
          (fun h0 => howed_len_ne h0.1) (.Reset sg.ack) row1 0#u8 none
          (harr_row_listen1 (.Reset sg.ack) row1 hl_ok)
          ⟨fun _ => ⟨rfl, rfl⟩, fun h0 => absurd hlis h0.2⟩
        exact hgo.2 s2 (fun h0 => by cases h0) (by rw [hrep_row1, hts0]; exact howe)
      have harr := htake_arr (.Row at_) s2 htake_ok
      have hitem_pair : endsToPair item.ends = arr.pair := by
        rw [hitem_ends, hpair_eq]
        cases srcA with
        | V4 a =>
          cases dstA with
          | V4 b =>
            simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
            subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
          | V6 _ => simp [TcpEffect.network_of_eq] at hnet_of
        | V6 a =>
          cases dstA with
          | V4 _ => simp [TcpEffect.network_of_eq] at hnet_of
          | V6 b =>
            simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
            subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
      have hnet_arr : HostForm.network arr.pair = some (netSwap (netOf net)) := by
        rw [hpair_eq]; exact hnet_pair _ _
      obtain ⟨r_seg, bs, hrep_ok, hmatch, hsp, hdp, hsq, hak, hfl, -, -⟩ :=
        build_owed_reset_seg arr (netSwap (netOf net)) item hnet_arr hitem_pair hitem_tos hitem_hop
      have hrst_ok : TcpProtoSpec.RstFormOk arr.seg r_seg :=
        rstFormOk_of_listen_ack sg seg item r_seg (by rw [hseg_hdr, gack]) hack
          hitem_rep.1 hitem_rep.2.2 hsp hdp hsq hfl
      let s2_base : Tcp M Bf Rn Rw Ow := { s2 with rows := s.rows }
      let ev : CallsEv Msg := .listenOwe t nm arr r_seg bs
      let he : HostEv Msg := .listen t nm arr (some (r_seg, bs))
      obtain ⟨hRel_base, hAt, hOT, hreads1, hrows_base, hnb_base, hdue_base⟩ := step_host_reply_owe_with
        (s' := s2_base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
        now eff ev he arr r_seg bs item hRel heff
        rfl (fun _ _ hc => by simp [he] at hc) rfl rfl (fun _ => rfl) (fun _ => rfl)
        (fun _ _ hc => by simp [ev] at hc)
        (fun cs0 hreads0 hrows0 => by
          obtain ⟨hd, hh⟩ := hdisp_listen cs0 hreads0 hrows0
          exact ⟨hloc_eq, hacc, hrep_ok, w, hd, hh, ⟨hdisc_false, notGroup, hrst, Or.inl hack, hrst_ok⟩⟩)
        (fun _ _ _ hc => by simp [he] at hc)
        (by simp [ev, arr, CallsEv.below, tookBelow, answer, hbelow_eq])
        (by simp [ev, CallsEv.above, tookAbove, answer])
        (by simp [ev, CallsEv.up, ups, answer])
        (by simp [ev, CallsEv.down, downs, answer])
        rfl (hs2_key.trans hk0) (hs2_turn.trans ht0)
        (hs2_rep.trans hrep0) (hs2_adv.trans hadv0) (hs2_dm.trans hdm0)
        (hs2_da.trans hda0) hs2_clk (hs2_st.trans hos0)
        (by rw [hs2_cap, ho0]) (by rw [hs2_len, hol0]) hlt_cap
        (fun k hk => by
          have h1 := hs2_old k (by rw [hol0]; exact hk)
          rwa [ho0, hos0] at h1)
        (by rwa [ho0, hos0, hol0] at hs2_new)
        hmatch hreads hrows hnb hdue
      have hcnt2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by
        rw [hs2_rows]; exact hcnt_b.trans hcnt0
      have hother2 : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := fun j hne => by
        rw [hs2_rows, hrow_b j]; simp [hne, hrow0_eq j]
      have hat2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some row1) := by
        rw [hs2_rows, hrow_b at_]; simp
      obtain ⟨hRel2, hrows2, hnb2, hdue2⟩ := replace_listen_row_now_with (s := s) (s_a := s2) (s_b := s2_base)
        at_ eff row hlis rfl rfl rfl rfl rfl rfl rfl rfl rfl hs2_clk hs2_clk
        hcnt2 rfl hother2 hat2 hslot hRel_base hreads1 hrows_base hnb_base hdue_base
      exact ⟨s2, [ev], harr,
        recordsStep_of_rowBump
          ⟨hRel2, hreads1, hrows2, hnb2, hdue2, hcnt2, at_, row, eff, hslot, hrow_now_le, hother2, hat2⟩,
        hAt, hOT⟩

theorem arrive_transport_listen_non_syn_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hnon_syn : seg.header.flags.rst = true ∨ seg.header.flags.ack = true ∨
      seg.header.flags.syn = false ∨ seg.header.flags.fin = true)
    (hnot_full : (seg.header.flags.rst = false ∧ seg.header.flags.ack = true) →
      s.owed_len.val < ((owedLaw laws).view s.owed).length)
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
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    ArriveOblRecords mem laws config key cookieKey s cs l h now (.Upward (.Transport proto dg)) :=
  (arrive_transport_listen_non_syn_with now proto dg srcA dstA net bytes syns ce segIn decoded seg
      at_ row hRel hnet_of hdec hsyns hign hfind hslot hlis hnon_syn hnot_full hrec_raw hseg_hdr
      hbytes_eq hloc_eq hnot_broadcast hbcast_eq hsrcv_eq hnet_pair hbelow_eq htake_arr hreads
      hrows hnb hdue).over

theorem arrive_transport_listen_non_syn_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hnon_syn : seg.header.flags.rst = true ∨ seg.header.flags.ack = true ∨
      seg.header.flags.syn = false ∨ seg.header.flags.fin = true)
    (hnot_full : (seg.header.flags.rst = false ∧ seg.header.flags.ack = true) →
      s.owed_len.val < ((owedLaw laws).view s.owed).length)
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
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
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
    ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    (arrive_transport_listen_non_syn_with now proto dg srcA dstA net bytes syns ce segIn decoded seg
      at_ row H.toRel hnet_of hdec hsyns hign hfind hslot hlis hnon_syn hnot_full hrec_raw hseg_hdr
      hbytes_eq hloc_eq hnot_broadcast hbcast_eq hsrcv_eq hnet_pair hbelow_eq htake_arr
      reads rows notBefore due).over

/-- A rejected zero-MSS SYN when the host's reset queue is full (`ArriveOblRecords`). -/
theorem arrive_listener_zero_mss_full_records [noCookie : NoCookieKey cookieKey]
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded) (sy : Syns) (ce : Bool)
    (input : SegmentIn) (slot : Usize) (row : conn.Conn Bf Rn)
    (rel : TcpTopRel mem laws config key cookieKey host log events)
    (prepare : 0 < host.owed_len.val → OwesPrepare (tcpTakes mem) host now)
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (synsRead : syns_of dg = ok sy)
    (admission : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (full : host.owed_len.val = ((owedLaw laws).view host.owed).length)
    (rejected : ¬ ListenSynMssUsable row decoded)
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (fin : (Flags.ofNat decoded.fields.flags.val).fin = false)
    (timestampOffer : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey host cs log →
      row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (inputLocal : input.ip.localAddress = tcpToAddr dst)
    (unicast : input.facts.broadcastDestination = false)
    (broadcast : input.facts.broadcastDestination =
      (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup))
    (sourceValid : input.facts.sourceValid =
      (!dg.source_directed_broadcast && !dg.source_anycast && !(netSwap (netOf net)).remoteGroup))
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ = some (netSwap (netOf net)))
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem host net bytes sy true now
        else Tcp.take mem host net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, next))
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey host cs log)
    (notBefore : NotBeforeInv mem laws host cs log) (due : DueInv mem laws host cs log) :
    ArriveOblRecords mem laws config key cookieKey host cs log events now (.Upward (.Transport proto dg)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨segment, received, header, options⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have receivedWire : Received (netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have flags : segment.header.flags = Flags.ofNat decoded.fields.flags.val := by rw [header]
  let incoming : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, segment⟩
  have incomingPair : incoming.pair =
      ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [incoming, Arriving.pair, header]
  have accepted : incoming.Accepted := ⟨netSwap (netOf net),
    by rw [incomingPair]; exact pairNet _ _,
    by change Received _ input.bytes (.accept segment)
       rw [inputBytes]
       exact received_swap (netOf net) _ _ receivedWire⟩
  obtain ⟨actualSy, actualSyns, guardWire⟩ :=
    TcpLayerHost.syn_ignored_rfc dg net decoded.fields.flags segment flags
  have synEq : actualSy = sy := ok_inj (actualSyns.symm.trans synsRead)
  subst actualSy
  rw [admission] at guardWire
  have admitted : discardsSyn incoming.arrival = false := by
    have actual : discardsSyn
        ({ segment := segment
           broadcastDestination := dg.directed_broadcast ||
             (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup
           sourceValid := !dg.source_directed_broadcast && !dg.source_anycast && !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : Arrival) = false := by
      cases net <;> exact (ok_inj guardWire).symm
    rw [netOf_source_of_network network] at actual
    simpa [discardsSyn, HostForm.Arriving.arrival, incoming, broadcast, sourceValid] using actual
  obtain ⟨listener, dispatch, named⟩ :=
    (selected_listener_dispatch_arrive src dst net _ _ slot row network find selected state reads rows).2
      incoming incomingPair admitted unicast
  have ⟨_, _, _, rowRead⟩ := selected
  have initial : segment.isInitialSyn = true := by simp [Segment.isInitialSyn, flags, ack, syn]
  refine arriveOblRecords_of_rowBump
    (arrive_listen_reset_full_of_guard_with
      now proto dg src dst net bytes sy ce input decoded slot row rel prepare network decode admission find
      selected state full inputBytes below (Or.inr ?_) finish reads rows notBefore due)
  intro sg readSegment
  obtain ⟨_, _, sgFlags, _, _, _, _, sgStamps⟩ :=
    TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) sg readSegment
  have decodedFlags : segment.header.flags = Flags.ofNat sg.flags.val := by rw [sgFlags]; exact flags
  have guard : Tcp.listen_syn_would_owe_reset mem host slot sg decoded.options.mss = ok true := by
    rw [TcpLayerTier1.listen_syn_would_owe_reset_spec mem host slot row sg _ rowRead state,
      sgFlags, syn, rst, fin, sgStamps, Option.isSome_map]
    unfold ListenSynMssUsable at rejected
    simp only [Bool.true_and, Bool.not_false, Bool.and_true]
    cases evaluation : decoded.options.mss.any (fun m => decide (m.val + 20 ≤
        synHdrSize (row.settings.offer_timestamps && decoded.options.timestamps.isSome)))
    · exact (rejected evaluation).elim
    · rfl
  exact ⟨guard, listener_syn_reset_controlOnly
    mem host slot row decoded sg incoming (slotRecordId slot row) listener
    rowRead state sgStamps options decodedFlags guard reads named dispatch
    (timestampOffer cs reads rows) inputLocal accepted initial⟩

theorem arrive_listener_zero_mss_full_plus [noCookie : NoCookieKey cookieKey]
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded) (sy : Syns) (ce : Bool)
    (input : SegmentIn) (slot : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key cookieKey host log events)
    (prepare : 0 < host.owed_len.val → OwesPrepare (tcpTakes mem) host now)
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (synsRead : syns_of dg = ok sy)
    (admission : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (full : host.owed_len.val = ((owedLaw laws).view host.owed).length)
    (rejected : ¬ ListenSynMssUsable row decoded)
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (fin : (Flags.ofNat decoded.fields.flags.val).fin = false)
    (timestampOffer : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey host cs log →
      row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (inputLocal : input.ip.localAddress = tcpToAddr dst)
    (unicast : input.facts.broadcastDestination = false)
    (broadcast : input.facts.broadcastDestination =
      (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup))
    (sourceValid : input.facts.sourceValid =
      (!dg.source_directed_broadcast && !dg.source_anycast && !(netSwap (netOf net)).remoteGroup))
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ = some (netSwap (netOf net)))
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem host net bytes sy true now
        else Tcp.take mem host net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, next)) :
    ArriveOblPlus mem laws config key cookieKey host log events now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    arrive_listener_zero_mss_full_records now proto dg src dst net bytes decoded sy ce input slot row
      H.toRel prepare network decode synsRead admission find selected state full rejected rst ack syn fin
      timestampOffer inputBytes inputLocal unicast broadcast sourceValid pairNet below finish
      reads rows notBefore due

/-- Taken-branch `listenSynUsable` leaf over `TcpTopInvPlus`:
a unicast, admitted, pure-SYN segment with usable MSS matching a `LISTEN` row is accepted
and preserves `TcpTopInvPlus`. -/
def ListenSynAcceptPlus (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpTopInvPlus mem laws config key cookieKey s l h →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .Listen →
    (Flags.ofNat decoded.fields.flags.val).rst = false →
    (Flags.ofNat decoded.fields.flags.val).ack = false →
    (Flags.ofNat decoded.fields.flags.val).syn = true →
    (Flags.ofNat decoded.fields.flags.val).fin = false →
    ListenSynMssUsable row decoded →
    ∃ s' es,
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') ∧
      TcpTopInvPlus mem laws config key cookieKey s' (l ++ es)
        (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) ∧
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)

/-- Turn the selected native listener acceptance into a carried arrival. -/
theorem listenSynAcceptPlus :
    ListenSynAcceptPlus mem laws config key cookieKey := by
  intro s l h now proto dg src dst net bytes decoded sy slot row H addresses network datagram
    decode unicast syns admission find selected listens rst ack syn fin usable
  obtain ⟨cs, reads, rows, nb, due⟩ := H.witness
  obtain ⟨after, events, cs', arrived, rel, atTime, onTime, ⟨reads', rows', nb', due'⟩, facts⟩ :=
    arrive_transport_listen_syn_decoded_with_records now proto dg H.toRel addresses network datagram
      syns decode admission find selected listens unicast rst ack syn fin usable
      (cs := cs) ⟨reads, rows.1, nb, due⟩
  exact ⟨after, events, arrived,
    tcpTopInvPlus_of_listenSynAccept rows selected listens rel ⟨reads', rows', nb', due'⟩ facts,
    atTime, onTime⟩

/-- The `LISTEN` usable-SYN arrival over the carried relation: the accepted
child's records step, as the arrival obligation. -/
theorem arrive_listen_syn_usable_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admission : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (listens : row.state = .Listen)
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (fin : (Flags.ofNat decoded.fields.flags.val).fin = false)
    (usable : ListenSynMssUsable row decoded) :
    ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨after, events, arrived, plus, atTime, onTime⟩ :=
    listenSynAcceptPlus now proto dg src dst net bytes decoded sy slot row H addresses network
      datagram decode unicast syns admission find selected listens rst ack syn fin usable
  exact ⟨.Done, after, arrived, trivial, Or.inl ⟨events, plus, atTime, onTime,
    (fun held => by cases held), (fun _ up => by cases up)⟩⟩

/-- Dispatch a decoded unicast transport arrival across all non-active arms (`syn_ignored = true`,
`.closedPort` with room or full queue, `.listen` non-SYN with room or full queue, `.listen`
rejected zero-MSS SYN with room or full queue) and hand the active connection arms
(`listen` usable-MSS SYN accept, `synSent`, `synReceived`, `openData`, `closing`) to their leaves. -/
theorem arrive_transport_decoded_plus [noCookie : NoCookieKey cookieKey]
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (H : TcpTopInvPlus mem laws config key cookieKey host log events)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (prepare : 0 < host.owed_len.val → OwesPrepare (tcpTakes mem) host now)
    (listenerTimestamp : ∀ (slot : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem host slot row → row.state = .Listen →
      ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey) →
        RowsInv mem laws config key cookieKey host cs log →
        row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (listenSynUsable : ∀ (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem host slot row → row.state = .Listen →
      (Flags.ofNat decoded.fields.flags.val).rst = false →
      (Flags.ofNat decoded.fields.flags.val).ack = false →
      (Flags.ofNat decoded.fields.flags.val).syn = true →
      (Flags.ofNat decoded.fields.flags.val).fin = false →
      ListenSynMssUsable row decoded →
      ArriveOblPlus mem laws config key cookieKey host log events now (.Upward (.Transport proto dg)))
    (synSent : ∀ (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem host slot row → row.state = .SynSent →
      ArriveOblPlus mem laws config key cookieKey host log events now (.Upward (.Transport proto dg)))
    (synReceived : ∀ (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem host slot row → row.state = .SynReceived →
      ArriveOblPlus mem laws config key cookieKey host log events now (.Upward (.Transport proto dg)))
    (openData : ∀ (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem host slot row → IsOpenDataState row.state →
      ArriveOblPlus mem laws config key cookieKey host log events now (.Upward (.Transport proto dg)))
    (closing : ∀ (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem host slot row → IsClosingState row.state →
      ArriveOblPlus mem laws config key cookieKey host log events now (.Upward (.Transport proto dg))) :
    ArriveOblPlus mem laws config key cookieKey host log events now (.Upward (.Transport proto dg)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have rel := H.toRel
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, sy, ce, input, addrRead, netRead, dataRead,
    synsRead, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, finish⟩ :=
      arrive_transport_setup mem proto dg events
  obtain ⟨srcEq, dstEq⟩ := Prod.mk.inj (ok_inj (addrRead.symm.trans addresses))
  subst actualSrc actualDst
  have netEq := Option.some.inj (ok_inj (netRead.symm.trans network))
  have bytesEq := ok_inj (dataRead.symm.trans datagram)
  subst actualNet actualBytes
  have finishUnicast (r : Arrived) (next : Tcp M Bf Rn Rw Ow) :=
    finish host next now r (broadcast.trans unicast)
  obtain ⟨seg, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have receivedWire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    cases net <;> exact received
  have flags : seg.header.flags = Flags.ofNat decoded.fields.flags.val := by rw [header]
  have hostTime : ∀ event ∈ toHostLog log, ∀ time, event.time = some time →
      time ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock log now := by
    intro event member time recorded
    have before := rel.clock_inv.host_time_le event member time recorded
    rw [rel.clock_inv.clock_eq] at before
    exact Nat.le_trans before (Nat.le_max_right _ _)
  obtain ⟨actualSy, actualSyns, synCheck⟩ := TcpLayerHost.syn_ignored_rfc dg net decoded.fields.flags seg flags
  have synEq := ok_inj (actualSyns.symm.trans synsRead)
  subst actualSy
  obtain ⟨ignore, ignored⟩ : ∃ ignore : Bool,
      syn_ignored decoded.fields.flags sy net = ok ignore := ⟨_, synCheck⟩
  cases ignore
  · obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
    have target := arrive_transport_target net decoded.fields.source_port decoded.fields.destination_port rows
    have cap := rel.clock_inv.owed_len_le
    cases target with
    | closedPort find =>
      by_cases room : host.owed_len.val < ((owedLaw laws).view host.owed).length
      · exact arrive_transport_closed_plus now proto dg src dst net bytes sy ce input decoded seg H
          network decode synsRead ignored find room receivedWire header inputBytes inputLocal
          (broadcast.trans unicast) broadcast sourceValid pairNet below finishUnicast
      · have full : host.owed_len.val = ((owedLaw laws).view host.owed).length := by omega
        exact arrive_closed_port_untaken_plus now proto dg src dst net bytes sy ce input decoded seg H prepare
          network decode ignored full find receivedWire header inputBytes below finishUnicast
    | listen slot row find selected state =>
      let f := Flags.ofNat decoded.fields.flags.val
      by_cases pure : f.rst = false ∧ f.ack = false ∧ f.syn = true ∧ f.fin = false
      · by_cases usable : ListenSynMssUsable row decoded
        · exact listenSynUsable sy slot row synsRead ignored find selected state pure.1 pure.2.1 pure.2.2.1 pure.2.2.2 usable
        · by_cases room : host.owed_len.val < ((owedLaw laws).view host.owed).length
          · have port := (selected_listener_dispatch_arrive src dst net _ _ slot row network find selected state reads rows).1
            exact arrive_transport_listener_zero_mss_plus
              now proto dg src dst net bytes sy ce input decoded slot row H
              network decode ignored find selected state port room usable synsRead inputBytes
              (broadcast.trans unicast) broadcast sourceValid
              (fun _ incoming reads0 rows0 => (selected_listener_dispatch_arrive src dst net _ _ slot row
                network find selected state reads0 rows0).2 incoming)
              (listenerTimestamp slot row selected state) pure.1 pure.2.1 pure.2.2.1 pure.2.2.2
              inputLocal pairNet below finishUnicast
          · have full := Nat.le_antisymm cap (Nat.le_of_not_gt room)
            exact arrive_listener_zero_mss_full_plus now proto dg src dst net bytes decoded sy ce
              input slot row H prepare network decode synsRead ignored find selected state full usable
              pure.1 pure.2.1 pure.2.2.1 pure.2.2.2 (listenerTimestamp slot row selected state)
              inputBytes inputLocal (broadcast.trans unicast) broadcast sourceValid pairNet below finishUnicast
      · have nonSyn : seg.header.flags.rst = true ∨ seg.header.flags.ack = true ∨
            seg.header.flags.syn = false ∨ seg.header.flags.fin = true := by
          rw [flags]
          change f.rst = true ∨ f.ack = true ∨ f.syn = false ∨ f.fin = true
          by_cases rst : f.rst = true
          · exact Or.inl rst
          · by_cases ack : f.ack = true
            · exact Or.inr (Or.inl ack)
            · by_cases syn : f.syn = true
              · exact Or.inr (Or.inr (Or.inr (Bool.eq_true_of_not_eq_false fun fin =>
                  pure ⟨Bool.eq_false_iff.mpr rst, Bool.eq_false_iff.mpr ack, syn, fin⟩)))
              · exact Or.inr (Or.inr (Or.inl (Bool.eq_false_iff.mpr syn)))
        by_cases room : host.owed_len.val < ((owedLaw laws).view host.owed).length
        · exact arrive_transport_listen_non_syn_plus now proto dg src dst net bytes sy ce input decoded seg
            slot row H network decode synsRead ignored find selected state nonSyn
            (fun _ => room) receivedWire header inputBytes inputLocal (broadcast.trans unicast) broadcast sourceValid pairNet
            below finishUnicast
        · by_cases reset : f.rst = false ∧ f.ack = true
          · have full : host.owed_len.val = ((owedLaw laws).view host.owed).length := by omega
            exact arrive_listen_reset_full_plus now proto dg
              src dst net bytes sy ce input decoded slot row H prepare network decode ignored find
              selected state full reset.1 reset.2 inputBytes below finishUnicast
          · refine arrive_transport_listen_non_syn_plus now proto dg src dst net bytes sy ce input decoded seg
              slot row H network decode synsRead ignored find selected state nonSyn
              ?_ receivedWire header inputBytes inputLocal (broadcast.trans unicast) broadcast sourceValid pairNet
              below finishUnicast
            rw [flags]
            exact fun flagsReset => False.elim (reset flagsReset)
    | synSent slot row find selected state =>
      exact synSent sy slot row synsRead ignored find selected state
    | synReceived slot row find selected state =>
      exact synReceived sy slot row synsRead ignored find selected state
    | openData slot row find selected state =>
      exact openData sy slot row synsRead ignored find selected state
    | closing slot row find selected state =>
      exact closing sy slot row synsRead ignored find selected state
  · exact arrive_transport_ignored_plus now proto dg src dst net bytes sy ce input decoded seg H
      hostTime decode synsRead ignored receivedWire header inputBytes inputLocal broadcast sourceValid
      pairNet below finishUnicast

/-- Dispatch any `.Upward (.Transport proto dg)` arrival over `TcpTopInvPlus` into:
- group decoded arrival (discharged via `arrive_transport_group_plus`),
- group decode-error arrival (discharged via `arrive_transport_discarded_same_plus`),
- unicast decode-error arrival (`discardedUnicast`),
- unicast decoded arrival (dispatched through `arrive_transport_decoded_plus`). -/
theorem arrive_transport_of_decoded_plus
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (H : TcpTopInvPlus mem laws config key cookieKey host log events)
    (discardedUnicast : ∀ (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (ce : Bool)
      (input : SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError),
      (∀ event ∈ toHostLog log, ∀ time, event.time = some time →
        time ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock log now) →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Err decErr) →
      input.bytes = tcpOcts bytes.val →
      input.ip.localAddress = tcpToAddr dst →
      (∀ sp dp : UInt16, HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
        some (netSwap (netOf net))) →
      tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
        .host (.segment (tcpToAddr src) (tcpToAddr dst) input) →
      Received (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf decErr)) →
      (∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
        (if ce then Tcp.take_with_ce mem host net bytes sy true now
         else Tcp.take mem host net bytes sy now) = ok (r, s') →
        (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, s')) →
      ArriveOblPlus mem laws config key cookieKey host log events now (.Upward (.Transport proto dg)))
    (decoded : ∀ (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (d : fictionet_proto_tcp.segment.Decoded),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      ArriveOblPlus mem laws config key cookieKey host log events now (.Upward (.Transport proto dg))) :
    ArriveOblPlus mem laws config key cookieKey host log events now (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  obtain ⟨src, dst, net, bytes, sy, ce, input, addresses, network, datagram,
    _, _, inputBytes, inputLocal, broadcast, _, pairNet, below, clockOnly, finish⟩ :=
      arrive_transport_setup mem proto dg events
  obtain ⟨read, decode, decodedWire⟩ := TcpLayerCalls.decode_received_total_rfc net bytes
  obtain ⟨eff, clock, effVal, _, _⟩ := TcpLayerStepClock.step_clock_spec mem host now
  have hostTime : ∀ event ∈ toHostLog log, ∀ time, event.time = some time →
      time ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock log now := by
    intro event member time recorded
    have before := rel.clock_inv.host_time_le event member time recorded
    rw [rel.clock_inv.clock_eq] at before
    exact Nat.le_trans before (Nat.le_max_right _ _)
  cases read with
  | Ok d =>
    cases group : input.facts.broadcastDestination with
    | false =>
      exact decoded src dst net bytes d addresses network datagram decode (broadcast.symm.trans group)
    | true =>
      obtain ⟨seg, received, _, _⟩ := decodedWire
      have wire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
        cases net <;> exact received
      exact arrive_transport_group_plus now eff proto dg src dst net bytes input seg H effVal
        hostTime (clockOnly host now eff group clock) group inputBytes inputLocal pairNet below wire
  | Err e =>
    have reason : TcpSegmentRfc.errOf e = decodeErrorOf e := by cases e <;> rfl
    have wire : Received (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf e)) := by
      rw [← reason]
      have checked := TcpLayerCalls.decode_received_rfc_detailed net bytes (.Err e) decode
      cases net <;> exact checked
    cases group : input.facts.broadcastDestination with
    | false =>
      exact discardedUnicast src dst net bytes sy ce input e hostTime decode inputBytes inputLocal
        pairNet below wire (fun r s' => finish host s' now r group)
    | true =>
      exact arrive_transport_discarded_same_plus now eff proto dg src dst net bytes input e H effVal
        hostTime (clockOnly host now eff group clock) inputBytes inputLocal pairNet below wire

/-- Drop-in `recordsPreserved_arrive_of_leaves` matching the exact signature of
`RecordsPreserved.arrive` (`TcpLayer/Top/Assembly/Discharges/`), routing every
arrival input `b : Bl` across all non-active arms and leaving only the active connection/ICMP
leaves parameterized. -/
theorem recordsPreserved_arrive_of_leaves [noCookie : NoCookieKey cookieKey]
    (prepare : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64),
      TcpTopInvPlus mem laws config key cookieKey s l h →
      0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (listenerTimestamp : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopInvPlus mem laws config key cookieKey s l h →
      ∀ (slot : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s slot row → row.state = .Listen →
      ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
        RowsInv mem laws config key cookieKey s cs l →
        row.settings.offer_timestamps = tsForNewAt cs (toHostLog l) (slotRecordId slot row))
    (icmp : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8)),
      TcpTopInvPlus mem laws config key cookieKey s l h →
      ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Error p e)))
    (discardedUnicast : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (ce : Bool)
      (input : SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError),
      TcpTopInvPlus mem laws config key cookieKey s l h →
      (∀ event ∈ toHostLog l, ∀ time, event.time = some time →
        time ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Err decErr) →
      input.bytes = tcpOcts bytes.val →
      input.ip.localAddress = tcpToAddr dst →
      (∀ sp dp : UInt16, HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
        some (netSwap (netOf net))) →
      tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
        .host (.segment (tcpToAddr src) (tcpToAddr dst) input) →
      Received (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf decErr)) →
      (∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
        (if ce then Tcp.take_with_ce mem s net bytes sy true now
         else Tcp.take mem s net bytes sy now) = ok (r, s') →
        (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) →
      ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)))
    (listenSynUsable : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      TcpTopInvPlus mem laws config key cookieKey s l h →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .Listen →
      (Flags.ofNat decoded.fields.flags.val).rst = false →
      (Flags.ofNat decoded.fields.flags.val).ack = false →
      (Flags.ofNat decoded.fields.flags.val).syn = true →
      (Flags.ofNat decoded.fields.flags.val).fin = false →
      ListenSynMssUsable row decoded →
      ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)))
    (synSent : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      TcpTopInvPlus mem laws config key cookieKey s l h →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)))
    (synReceived : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      TcpTopInvPlus mem laws config key cookieKey s l h →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynReceived →
      ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)))
    (openData : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      TcpTopInvPlus mem laws config key cookieKey s l h →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → IsOpenDataState row.state →
      ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)))
    (closing : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      TcpTopInvPlus mem laws config key cookieKey s l h →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → IsClosingState row.state →
      ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg))) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpTopInvPlus mem laws config key cookieKey s l h →
      (∀ p pn, b ≠ .ProbeDue p pn) →
      (∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv},
        TcpTopRel mem laws config key cookieKey s' l' h' →
        s'.rows = s.rows →
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' (tcpCookieTags cookieKey) ∧
          RowsInv mem laws config key cookieKey s' cs' l' ∧
          NotBeforeInv mem laws s' cs' l' ∧
          DueInv mem laws s' cs' l' ∧
          RecordsInv laws s' cs') →
      ArriveOblPlus mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro s l h now b H hnotProbe _
  cases b with
  | ProbeDue p pn => exact False.elim (hnotProbe p pn rfl)
  | Upward up =>
    cases up with
    | Error p e => exact icmp now p e H
    | Transport proto dg =>
      refine arrive_transport_of_decoded_plus now proto dg H
        (fun src dst net bytes sy ce input decErr =>
          discardedUnicast now proto dg src dst net bytes sy ce input decErr H)
        (fun src dst net bytes d addresses network datagram decode unicast => ?_)
      exact arrive_transport_decoded_plus now proto dg src dst net bytes d H
        addresses network datagram decode unicast
        (prepare now H) (listenerTimestamp H)
        (listenSynUsable now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)
        (synSent now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)
        (synReceived now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)
        (openData now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)
        (closing now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)

end

#print axioms arrive_transport_ignored_with
#print axioms arrive_transport_ignored_records
#print axioms arrive_transport_ignored_plus
#print axioms arrive_transport_closed_with
#print axioms arrive_transport_closed_records
#print axioms arrive_transport_closed_plus
#print axioms arrive_transport_listener_zero_mss_records
#print axioms arrive_transport_listener_zero_mss_plus
#print axioms arrive_transport_listen_non_syn_with
#print axioms arrive_transport_listen_non_syn_records
#print axioms arrive_transport_listen_non_syn_plus
#print axioms arrive_listener_zero_mss_full_records
#print axioms arrive_listener_zero_mss_full_plus
#print axioms listenSynAcceptPlus
#print axioms arrive_listen_syn_usable_plus
#print axioms arrive_transport_decoded_plus
#print axioms arrive_transport_of_decoded_plus
#print axioms recordsPreserved_arrive_of_leaves

end TcpLayerTopRowsInvPlusArrive
