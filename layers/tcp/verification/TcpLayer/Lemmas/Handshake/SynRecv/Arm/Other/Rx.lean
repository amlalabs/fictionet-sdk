import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.TransportNetwork

/-! # Phase 1 (`Handshake`): the SYN-RECEIVED arrival as the record's log reads it

The arms of the SYN-RECEIVED arrival log the decision `openRx` on the row
after its clock step (`{ row with now := eff }`), at the stepped clock, on
the octets and IP facts the host form read (`arrOf`). These lemmas give the
host-side facts every step theorem (`arrive_nonProcess_step_rel`,
`arrive_reset_step_rel`) takes for that decision:

* `input_arrOf`: the decision's input is the segment the host form read;
* `synRecv_rx_facts`: its time is the clock, the host form's reading below is
  the segment on the record's pair, its ports and local address fit the
  pair, it names no return route, it goes to the record (`Dispatch .tcb`),
  and the pair's network is the swapped segment network.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeArriveBase
open TcpLayerTopDataGeneralRx

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvArmOtherRx

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The decision's input is the segment the host form read. -/
theorem input_arrOf {B E : Type} (srcA dstA : fictionet_core.addresses.Address)
    (segIn : TcpProtoSpec.SegmentIn) (seg : TcpProtoSpec.Segment) (c : conn.Conn B E) (t : Nat)
    (act : RxAction) (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (source : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA)) :
    (openRx c t segIn.bytes (arrOf srcA dstA segIn seg).arrival act ceHon q samp).input segIn.ip =
      segIn := by
  obtain ⟨b, ⟨u, bd, sv, mo, ce, rr, srcUnspecified⟩, ip⟩ := segIn
  change srcUnspecified = _ at source
  subst srcUnspecified
  rfl

variable {M Bf Rn Rw Ow : Type}

/-- The record's pair is the arrival's pair. -/
theorem pair_of_front {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {now : U64}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends} {inc : Inc Msg}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hft : HasFourTuple row.state)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc) :
    inc.pair = (arrOf srcA dstA segIn seg).pair :=
  (hm.pair_eq hft).symm.trans F.pair_eq.symm

/-- The host-side facts of the decision `openRx` on the row after its clock
step, at the stepped clock, on the segment the host form read. -/
theorem synRecv_rx_facts {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends} {cs : Nat → List (Inc Msg)} {inc : Inc Msg}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hft : HasFourTuple row.state)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (act : RxAction) (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) :
    let x := openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
      act ceHon q samp
    x.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
    tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input segIn.ip)) ∧
    (x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      segIn.ip.localAddress = inc.pair.localSocket.address) ∧
    (x.arrival.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood) ∧
    Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair) ∧
    network inc.pair = some (netSwap (netOf net)) := by
  intro x
  have hpair := pair_of_front F hft hm
  refine ⟨F.clock_eq.symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbelow_eq, input_arrOf _ _ _ _ _ _ _ _ _ _ F.source_eq, hpair]; rfl
  · rw [hpair]; exact ⟨rfl, rfl, hloc_eq⟩
  · intro hs
    have : x.arrival.returnRoute = none := hret
    rw [this] at hs; cases hs
  · rw [hpair]; exact (F.dispatch cs hR hRows).1
  · rw [hpair]; exact hnet_pair _ _

/-- The withheld challenge flag is justified by the native result and the
current challenge window read from the connection history. -/
theorem challengeArrivalOk_openRx {B E M : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (bytes : Bytes) (arrival : Arrival) (act : RxAction)
    (ceHon : Bool) (queued : List UInt32) (throttled : Bool)
    (localConfig : LocalConfig) (endpoint : EndpointConfig) (agreed : Agreed) (trace : List (Entry M))
    (limit : row.settings.challenge_limit.val = challengeLimitNow endpoint trace)
    (interval : row.settings.challenge_interval_ms.val = challengeIntervalNow endpoint trace)
    (count : row.incarnation.challenge.count.val ≤
      TcpLayerTopDataRfcRx.challengeCountSince localConfig agreed trace row.incarnation.challenge.window_ms.val)
    (pace : throttled = true → TcpEffect.invalidAckWithinPace row = true →
      invalidAckPaced localConfig agreed (proj trace) row.now.val = true)
    (withheld : throttled = true → ∃ challenged,
      conn.Conn.owe_challenge_ack iR iM eR eM row = ok challenged ∧
      challenged.incarnation.ack_owed = false) :
    ChallengeArrivalOk localConfig endpoint agreed trace
      (openRxWithThrottle row row.now.val bytes arrival act ceHon queued none throttled) := by
  by_cases hth : throttled = true
  · apply TcpLayerTopCloseArriveSyncSpec.native_challenge_arrival_ok (c := row) rfl limit interval count
      (pace hth) rfl
    intro suppressed
    obtain ⟨challenged, run, noAck⟩ := withheld suppressed
    obtain ⟨actual, read, sent, challenge, frame, _, _, _, available, _⟩ :=
      TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec iR iM eR eM row
    rw [run] at read
    obtain rfl := Result.ok_injective read
    rw [frame] at noAck
    have notSent : sent = false := by
      cases sent with
      | false => rfl
      | true => cases noAck
    exact available.symm.trans notSent
  · have hthf : throttled = false := Bool.eq_false_iff.mpr hth
    simp [ChallengeArrivalOk, openRxWithThrottle, openRx, hthf, TcpLayerTopDataGeneralRx.rxReplyPaced]

/-- `take_general` always finds the send-side marks of a reset it might owe. -/
theorem resetMarks_exists {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ tos hop, TcpLayerTopHandshakeSynRecvTake.ResetMarks iR iM eR eM c tos hop := by
  by_cases hcl : c.state = .Closed ∨ c.state = .Listen
  · exact ⟨0#u8, none, fun _ => ⟨rfl, rfl⟩, fun h => absurd hcl (by tauto)⟩
  · exact ⟨c.tos &&& 252#u8, c.hop_limit, fun h => absurd h hcl,
      fun _ => ⟨TcpLayerTopHandshakeSynRecvArmRstItem.tx_tos_rst_spec iR iM eR eM c, rfl⟩⟩

/-- The take when the row answers no reply: `.Row at_`, the row written back,
its report flag noted, up to the flow table and the row table's representation. -/
theorem synRecv_take_none {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {now : U64}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends} {c' : conn.Conn Bf Rn}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hsr : row.state = .SynReceived)
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) =
        ok (.None, c')) :
    ∃ sf, (if ce then Tcp.take_with_ce mem s net bytes syns true now
      else Tcp.take mem s net bytes syns now) = ok (.Row at_, sf) ∧
      TcpLayerTopDataGeneralDefs.TcpObsEq mem { sf with flows := s2.flows }
        { ({ s2 with rows := back2 (some (TcpEffect.waitedRow c')) } : Tcp M Bf Rn Rw Ow) with
          reports_owed := c'.reports.pending || s2.reports_owed } := by
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  obtain ⟨tos, hop, hRM⟩ := resetMarks_exists mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.waitedRow c')
  exact ((F.take_spec hsr wr present ecr hmarks hrw).2 hnot .None (TcpEffect.waitedRow c') tos hop
    (by rw [hopen, TcpEffect.thenWaits_ok]) hRM).1 rfl

/-- The take when the row's arrival answers `Advise` (the passive SYN retry past R1): `.Row at_`,
the row written back, its report flag noted, and the host's advice flag raised. -/
theorem synRecv_take_advise {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {now : U64}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends} {c' : conn.Conn Bf Rn}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hsr : row.state = .SynReceived)
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) =
        ok (.Advise, c')) :
    ∃ sf, (if ce then Tcp.take_with_ce mem s net bytes syns true now
      else Tcp.take mem s net bytes syns now) = ok (.Row at_, sf) ∧
      TcpLayerTopDataGeneralDefs.TcpObsEq mem { sf with flows := s2.flows }
        { ({ s2 with rows := back2 (some (TcpEffect.waitedRow c')) } : Tcp M Bf Rn Rw Ow) with
          reports_owed := c'.reports.pending || s2.reports_owed, advice_owed := true } := by
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  obtain ⟨tos, hop, hRM⟩ := resetMarks_exists mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.waitedRow c')
  exact ((F.take_spec hsr wr present ecr hmarks hrw).2 hnot .Advise (TcpEffect.waitedRow c') tos hop
    (by rw [hopen, TcpEffect.thenWaits_ok]) hRM).2 _
    (fun advised => by cases advised) (TcpEffect.Tcp.owe_with_ts_advise _ _ _ _ _ _ _ _)

end TcpLayerTopHandshakeSynRecvArmOtherRx

namespace TcpLayerTopHandshakeSynRecvDispatch

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRxBridge (SegRel)
open TcpLayerTopHandshakeSynRecvClassify (CrossingTimestampOutcome)

/-- The marked arm: on a row awaiting the crossing SYN,ACK, a run of
`arrive_open_general_with` that marked it (`CrossingTimestampOutcome`), then
`crossing_syn_ack` taking its options, meets `ArriveObl`. -/
def SynRecvCrossingArmWith (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (result : ∀ {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow), TcpStorageLaws mem →
      memory.Config → Std.Array U8 32#usize → Option TcpCookieKey → Aeneas.Std.U32 → Tcp M Bf Rn Rw Ow →
      List (CallsEv Msg) → List LayerEv → U64 → Bl → Prop) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c1 c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool},
    SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends →
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu s cs l →
    NotBeforeInv deviceMtu mem laws s cs l →
    DueInv deviceMtu mem laws s cs l →
    SlotSome mem s at_ row →
    row.state = .SynReceived →
    cs (slotRecordId at_ row) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
    TcpLayerTopRowReads.RowReads deviceMtu row inc →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA) →
    network_of srcA dstA = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    syns_of dg = ok syns →
    TcpEffect.dgCe dg = ce →
    segIn.facts.ce = ce →
    ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false →
    seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val →
    segIn.ip.localAddress = tcpToAddr dstA →
    segIn.facts.returnRoute = none →
    tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn) →
    (∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net))) →
    (∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) →
    ∀ wr : Bool,
    (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) →
    ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
    SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs →
    SegRel sg seg →
    TcpSegmentRfc.Rep decoded.options seg.options →
    arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) =
        ok (reply, c') →
    (ce' = true → ce = true) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c1) →
    CrossingTimestampOutcome { row with now := eff } c1 sg (arrOf srcA dstA segIn seg).arrival reply →
    arrive.Conn.crossing_syn_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 sg = ok c' →
    (row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val) →
    result mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg))

abbrev SynRecvCrossingArm (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  SynRecvCrossingArmWith cookieKey deviceMtu (@ArriveObl)

abbrev SynRecvCrossingTaken (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  SynRecvCrossingArmWith cookieKey deviceMtu (@TcpLayerTopCloseArriveCommon.TimeWaitTaken)

end TcpLayerTopHandshakeSynRecvDispatch
