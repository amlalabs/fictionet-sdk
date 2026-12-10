import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Ack.Inputs
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed step_now)
open TcpLayerTopCloseArriveClosingGo
  (below_of_dgArrival takeSeg_facts crossingSynAck_false_of_no_syn runSack runSackLen CloseRun)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)
open TcpLayerTopHandshakeTakeRow (TakeOut)
open TcpLayerTickRowForTake

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArrivePeerFin

variable {cookieKey : Option TcpCookieKey}

section GoProducer

variable {cookieKey : Option TcpCookieKey}

open TcpLayerTopDataGeneralGo (ProcOut UrgentSet connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest go_slice_reads_open_compatible procOut_of_adv)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

private abbrev peerFinRx {Bf Rn : Type} (c : conn.Conn Bf Rn) (bts : Bytes) (arv : Arrival)
    (q : List UInt32) (sample : Option UInt32) : Rx :=
  TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process (arv.ce && ecnOn c) q sample

private abbrev peerFinProcessedInc (inc : Inc Msg) (x : Rx) (m : RecvMore)
    (rtt urgent : Option Nat) (congestion : Option CongestionVars) (emitCwndReduced : Bool)
    (reactions : List (Entry Msg)) : Inc Msg :=
  procInc inc (Entry.received x m :: (burstEs x.t rtt urgent congestion emitCwndReduced ++ reactions))

/-- The receive witnesses and processed-row facts for the Go branch of peer FIN. -/
structure PeerFinGoResult {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (s' : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (at_ : Usize)
    (c c' : conn.Conn Bf Rn) (inc : Inc Msg) (net : Network) (bts : Bytes)
    (arv : Arrival) (m : RecvMore) (sg : arrive.Seg) where
  q : List UInt32
  sampled_timestamp : Option UInt32
  rtt_report : Option Nat
  urgent_offset : Option Nat
  congestion : Option CongestionVars
  emit_cwnd_reduced : Bool
  reactions : List (Entry Msg)
  rtt : ∀ ack tv, seq.lift_seq c.send.una sg.ack = ok ack →
    conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
    rtt_report = TcpLayerTopDataGeneralGoRttInputs.rttOf c sg.stamps ack tv
  receive_queue :
    let x := peerFinRx c bts arv q sampled_timestamp
    ReceiveQueueOk inc.agreed inc.proto x
  timestamp_sample :
    let x := peerFinRx c bts arv q sampled_timestamp
    ∀ sample, sampled_timestamp = some sample →
    tsOkNow inc.agreed inc.proto = true ∧ acksNew inc.agreed inc.proto x = true ∧
    ∃ v ∈ arv.segment.tsValues, TcpLayerTopDataGeneralRx.rxTsVal c arv.segment = some v.1 ∧
      sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net
        arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2
  crossing_ack :
    let x := peerFinRx c bts arv q sampled_timestamp
    CrossingAckCompatible inc.agreed inc.proto x
  urgent_valid :
    let x := peerFinRx c bts arv q sampled_timestamp
    ∀ n, urgent_offset = some n →
    phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
    (peerFinSeq inc.agreed inc.proto).isNone = true ∧
    ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
      (receivedStream (entries inc.log)).length < uOff ∧
      (match rcvUpOffset inc.agreed inc.proto with
       | none => true
       | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
           decide (v < uOff)) = true ∧
      n = uOff - (receivedStream (entries inc.log)).length
  urgent_report :
    let x := peerFinRx c bts arv q sampled_timestamp
    phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
    (peerFinSeq inc.agreed inc.proto).isNone = true →
    ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
      (receivedStream (entries inc.log)).length < uOff →
      (match rcvUpOffset inc.agreed inc.proto with
       | none => true
       | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
           decide (v < uOff)) = true →
      ∃ n, urgent_offset = some n ∧ n = uOff - (receivedStream (entries inc.log)).length
  reaction :
    let x := peerFinRx c bts arv q sampled_timestamp
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      x m rtt_report urgent_offset congestion emit_cwnd_reduced (inc.own.any Ev.isRebuilt)
  reaction_entries : ∀ e ∈ reactions, Reaction e ∧ e.time = c.now.val
  reaction_step :
    let x := peerFinRx c bts arv q sampled_timestamp
    ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m ::
        burstEs c.now.val rtt_report urgent_offset congestion emit_cwnd_reduced)
      reactions
  generation : c'.generation = c.generation
  ends : c'.ends = c.ends
  not_closed : c'.state ≠ .Closed
  not_listen : c'.state ≠ .Listen
  clock : c'.now = c.now
  deferred_mask : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val)
  negative_advice : c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed
  pending_without_urgent : urgent_offset = none →
    c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c
  urgent_set : ∀ n, urgent_offset = some n → UrgentSet c.reports c'.reports n
  row_ok :
    let x := peerFinRx c bts arv q sampled_timestamp
    let rest := advRest (slotRecordId at_ c) x.t rtt_report urgent_offset congestion
      emit_cwnd_reduced reactions
    let inc' := peerFinProcessedInc inc x m rtt_report urgent_offset congestion emit_cwnd_reduced reactions
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    TcpLayerTopDataGeneralProcRow.ProcRowOk mem laws config key cookieKey s' l' at_ c' inc'
  rto_estimate :
    let x := peerFinRx c bts arv q sampled_timestamp
    TcpLayerTopRowRecovery.RtoEst c'
      (peerFinProcessedInc inc x m rtt_report urgent_offset congestion emit_cwnd_reduced reactions)
  loss_sequence : ∀ t y, Entry.lossDetected t y ∈ reactions → y = UInt32.ofNat c'.send.una.val

/-- Factored Phase 2 Go inputs for `PeerFinGoStep` (mirroring
`TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs`), supporting out-of-order
receive queues `q` and urgent reports `optUrg` on all four open data states. -/
def PeerFinGoInputs (cookieKey : Option TcpCookieKey) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded},
    TcpTopRel mem laws config key cookieKey s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s at_ c →
    IsOpenDataState c.state →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
    c.now.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .rejectSendAck →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
    TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
    s'.clock.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some c') →
    Nonempty (PeerFinGoResult mem laws config key cookieKey s' l at_ c c' inc net bts arv m sg)

/-- Build `PeerFinGoStep` from `PeerFinGoInputs` through `go_slice_reads_open_compatible` and
`procOut_of_adv`. -/
theorem peerFinGoStep_of_inputs [noCookie : NoCookieKey cookieKey] (inputs : (PeerFinGoInputs cookieKey)) : (PeerFinGoStep cookieKey) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env offers hnow hrecv hdec hsg hbts hrep hdisc hnc
    hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin hchecks hingress hact hgo hrun hclk howed hstart hlen
    hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨result⟩ :=
    inputs hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env offers hnow hrecv hdec hsg hbts hrep hdisc
      hnc hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin hchecks hingress hact hgo hrun hclk
      howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  have hfresh := TcpLayerTopDataGeneralGoAckInputs.old_ack_deadlines (now := now)
    hrel hR hRows hslot (open_data_state_ne hst).1 hcs_nm hmatch0
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  let x := peerFinRx c bts arv result.q result.sampled_timestamp
  have hrecvx : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key net env c.now.val bts arv
      hrecv rfl hdisc hv2 hrst hsyn hack arv.ce (fun h0 => h0) (fun h0 _ _ => h0)
      (fun h0 => (hmatch0.ecn_sync hft).2.2.1 h0 env.peer_syn) result.q result.sampled_timestamp
      (hact _ _ _) result.receive_queue result.timestamp_sample
  have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
    intro hla_true
    have h0 := (hmatch0.state_sync hft).2.2.1
    cases hstEq : c.state with
    | Established | FinWait1 | FinWait2 | CloseWait =>
      rw [hstEq] at h0; rw [hla_true] at h0; cases h0
    | _ => simp [IsOpenDataState, hstEq] at hst
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    show te ≤ c.now.val
    rw [hnow]; omega
  have hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by
    constructor <;> intro impossible <;> cases impossible
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
      ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
  obtain ⟨hreads, -⟩ := go_slice_reads_open_compatible config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) (optUrg := result.urgent_offset) (rs := result.reactions)
    hR hRows.handOffs_complete hcs_nm env hmatch0 result.crossing_ack hla
    hnet hrecvx rfl hsyn hchallenge result.urgent_valid result.urgent_report
    (connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩) htimeH
    (hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm) hret ⟨hdst, hsrc, hloc⟩
    hdispatch result.reaction result.reaction_entries result.reaction_step
  obtain ⟨ack, hlift, -, -⟩ :=
    TcpLayerTopDataArriveQuietInputs.open_go_ack_lift (mem := mem) (laws := laws) env hgo
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, _, _, _⟩ := TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg
    (by rw [← hbts]; exact hrecv) hrep
  have hsg_rst : (Flags.ofNat sg.flags.val).rst = false := by rw [← hseg.flags]; exact hrst
  have hsg_syn : (Flags.ofNat sg.flags.val).syn = false := by rw [← hseg.flags]; exact hsyn
  have hsg_ack : (Flags.ofNat sg.flags.val).ack = true := by rw [← hseg.flags]; exact hack
  obtain ⟨s_agr, s_una⟩ := TcpLayerTopOpenGoSettle.open_go_una_agreed (bufLaw laws) (runsLaw laws)
    env hst hsg_rst hchecks hsg_syn hsg_ack hgo hrun result.not_closed
  have hsettle := TcpLayerTopDataGeneralGoRttInputs.settle_of_rttOf hmatch0 hft
    (TcpLayerTopDataGeneralGoRttInputs.entries_time_le_now hrel hR hmatch0 hcs_nm hnow)
    (by rw [s_agr]) (s_una ack hlift) (result.rtt ack tv hlift htv)
  exact ⟨{
    honored_ecn := arv.ce && ecnOn c
    receive_queue := result.q
    timestamp_sample := result.sampled_timestamp
    events := _
    record := _
    urgent_offset := result.urgent_offset
    output := procOut_of_adv (hloss := result.loss_sequence)
      (hsettle := fun off cl act a cov => Or.inl (hsettle off cl act a cov))
      (x := x) (m := m) (optRtt := result.rtt_report) (optUrg := result.urgent_offset)
      (optCong := result.congestion) (emitCwndRed := result.emit_cwnd_reduced)
      (rs := result.reactions) hrel hR hRows hcs_nm hmatch0 hnow rfl hsyn hfresh
      result.reaction_entries hreads result.generation result.ends result.not_closed
      result.not_listen result.clock result.deferred_mask result.negative_advice
      result.pending_without_urgent result.urgent_set result.row_ok result.rto_estimate
  }⟩

#print axioms peerFinGoStep_of_inputs

end GoProducer
end TcpLayerTopCloseArrivePeerFin
