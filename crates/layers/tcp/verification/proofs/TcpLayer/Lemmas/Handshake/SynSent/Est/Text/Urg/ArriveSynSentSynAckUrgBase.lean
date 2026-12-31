import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRoute
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.Text.Gate
import TcpLayer.Lemmas.Arrive.Text.Iw
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.PeerFin.GoRow.Walk
import TcpLayer.Lemmas.Close.Arrive.Rfc.ActiveCloseOfOurFinSeqSomePeerFinSeqNone
import TcpLayer.Lemmas.Close.Arrive.Rfc.SnocReceivedCloseReads
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Data.PhaseSelect.Plus
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Trace
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.CrossingHostReads
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive.Records.ArriveProcessStepRecordsOfOut
import TcpLayer.Lemmas.Handshake.SynSent.Est.Burst
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.ArmIdleResult
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckAgreedSackSync
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Host
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Log
import TcpLayer.Lemmas.Handshake.SynSent.Est.NoProc
import TcpLayer.Lemmas.Handshake.SynSent.Est.PreLog
import TcpLayer.Lemmas.Handshake.SynSent.Est.Records.RowRecordsSynAck
import TcpLayer.Lemmas.Handshake.SynSent.Est.Records.SynAckEcnMayMark
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Arrive.SynAckTextProcRowOk
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Compose
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Row.SynAckUnackedRxLe
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Run.SynAckFinRunRowMatchesInc
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Run.SynAckUrgFinRunRowMatchesInc
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Run.SynAckUrgRunRowMatchesInc
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.SynAckOfferedReady
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.TakeGeneralSynSentSynAckText
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Urg.LeafArriveOkSplit
import TcpLayer.Lemmas.Handshake.SynSent.UnsentEcho
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Frame
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.SynSentResend
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.PathRetry.Unacked
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentAgreedBase
open TcpLayerArrive (ok_inj ofNat32 le32_nat)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerTopHandshakeEstRxTrace (estBurst estTail)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc synAckInc_proto synAckInc_agreed)
open TcpLayerTopHandshakeSynSentEstFacts (SynAckRowFacts)
open TcpLayerTopHandshakeSynSentEstFields (synAckSpecAgreed SynSentSnd)
open TcpLayerTopHandshakeSynSentCrossingArrive (crossingRx)
open TcpLayerTopDataGeneralGoReact (reactCall toHostLog_reactCalls)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstTextUrg

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopHandshakeSynSentEstArrive (SynSentFacts SynSentFactsOk SynAckReactOk congOf
  withSample synAckSample synAck_tsOkNow synAck_rttmOk recvOk_synAck_rttm)
open TcpLayerTopHandshakeSynSentEstTextArrive (SynWindowOk SynAckTextProcRowOk wire_bit
  localAddress_of_network peerSendMss_default)
open TcpLayerTopHandshakeSynSentEstTextCompose (SynSentSynAckLeafGuard SynAckLeafArriveOk
  urgTextLeaf urgZeroLeaf urgFinLeaf)

/-- `synAck_trace`'s urgent premises for the report `synAckUrg` of a
`<SYN,ACK>` with URG that is the first segment processed: the report is owed
exactly when the pointer is past the (empty) consumed data. -/
theorem synAckUrg_trace {a' : Agreed} {tr : List (Entry Msg)} {x : Rx}
    (hnp : NoProc (proj tr)) (hph : phase a' (proj tr) = .synSent)
    (hrs : receivedStream tr = []) (hurg : x.seg.header.flags.urg = true) :
    (∀ n, synAckUrg x.seg.header.urgent.toNat = some n →
      (peerFinSeq a' (proj tr)).isNone = true ∧
      let consumed := (receivedStream tr).length
      ∃ uOff, rxUrgentOffset a' (proj tr) x = some uOff ∧ consumed < uOff ∧
        (match rcvUpOffset a' (proj tr) with
         | none => true
         | some v => decide (v ≤ consumed) || decide (v < uOff)) = true ∧
        n = uOff - consumed) ∧
    (synAckUrg x.seg.header.urgent.toNat = none →
      (peerFinSeq a' (proj tr)).isNone = true →
      let consumed := (receivedStream tr).length
      ∀ uOff, rxUrgentOffset a' (proj tr) x = some uOff → consumed < uOff →
      (match rcvUpOffset a' (proj tr) with
       | none => true
       | some v => decide (v ≤ consumed) || decide (v < uOff)) = false) := by
  have hoff := rxUrgentOffset_synSent hnp hph hurg
  have hup := rcvUpOffset_noProc a' hnp
  have hpf : (peerFinSeq a' (proj tr)).isNone = true := by rw [peerFinSeq_noProc a' hnp]; rfl
  refine ⟨fun n hn => ⟨hpf, ?_⟩, fun hn _ => ?_⟩
  · obtain ⟨h2, rfl⟩ := synAckUrg_some hn
    dsimp only
    rw [hrs]
    refine ⟨_, hoff, by simp only [List.length_nil]; omega, by rw [hup], by simp⟩
  · have h2 := synAckUrg_none hn
    dsimp only
    rw [hrs]
    intro uOff hu hlt
    rw [hoff] at hu
    obtain rfl := Option.some.inj hu
    simp only [List.length_nil] at hlt
    omega

/-! ## The host events after the `<SYN,ACK>` and its `ProcOut` -/

/-- The host events after the `<SYN,ACK>`'s on record `nm`: its reactions,
then the urgent report `urg` when one is queued. -/
def synAckUrgRest (nm t : Nat) (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    List (CallsEv Msg) :=
  (estTail Msg t rtt cg none).map (reactCall nm) ++
    (match urg with | none => [] | some n => [.queueReport nm t (.urgent n)])

theorem toHostLog_synAckUrgRest (nm t : Nat) (rtt : Option Nat) (cg : CongestionVars)
    (urg : Option Nat) :
    toHostLog (synAckUrgRest nm t rtt cg urg) = (estTail Msg t rtt cg urg).map fun e =>
      HostEv.conn nm (TcpLayerTopDataGeneralGoReads.reactTag e) := by
  unfold synAckUrgRest
  rw [toHostLog_append, toHostLog_reactCalls]
  cases rtt <;> cases urg <;>
    simp [estTail, toHostLog, TcpLayerTopDataGeneralGoReads.reactTag]

/-- Named: `SynAckTextProcRowOk` for the record that also takes the urgent
report `urg` the run queued (`hrepNone`, `hrepSome`). -/
def SynAckUrgProcRowOk (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {clock : U64} {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat}
    {cg : CongestionVars} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {bytes : Slice U8}
    {shift : U8} {ack : U64} {rep : arrive.Reply} {dataRtt : fictionet_core.rtt.Tcp}
    {urg : Option Nat}
    -- the relation before the arrival, at the SYN-SENT row's slot
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row) (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hsack : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc)
    (hst : row.state = .SynSent)
    (far : row.incarnation.recv_cold.early_fin = seq.FAR)
    (hhold : row.ecn.timer_hold = false)
    (hclock : row.now.val ≤ clock.val)
    -- the native run on the row at the arrival's clock
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (lifted : seq.lift_seq row.send.una seg.ack = ok ack)
    (good : ((ack <= row.send.iss) || (ack > row.send.max)) = false)
    (echoOk : TcpEffect.echoesUnsent { row with now := clock } seg.stamps = false)
    (accepts : ((row.send.una < ack) && (ack <= row.send.max)) = true)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : ∀ v, arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { { row with now := clock } with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v → v ≠ 0#u64)
    (hshift : shift = row.agreed.receive_shift)
    (hlt : seg.text.val < 4294967296) (hfit : seg.at.val + seg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } mss ws sack seg bytes
      shift = ok (rep, after))
    (htextual : TcpLayerTopHandshakeSynSentEstText.Textual seg = true)
    -- the urgent report the run queued, if any (RFC 9293 section 3.10.7.4, sixth check)
    (hrepNone : urg = none → after.reports = row.reports)
    (hrepSome : ∀ n, urg = some n →
      after.reports =
        { row.reports with
          urgent := true, urgent_remaining := after.reports.urgent_remaining, pending := true } ∧
      after.reports.urgent_remaining.val = n)
    -- the estimator: `begin_data` (RFC 6298 section 5.7), then the ACK's sample if any
    (hdata : fictionet_core.rtt.Tcp.begin_data row.incarnation.rtt = ok dataRtt)
    (hobs : (rtt = none ∧ after.rtt = dataRtt) ∨
      ∃ (r : Nat) (obs : RttSpec.Tcp.Sample)
        (valid : (RttProofs.config row.incarnation.rtt_config).Valid),
        rtt = some r ∧ obs.Eligible ∧ obs.acknowledgedAt - obs.sentAt = r ∧
        RttProofs.tcp after.rtt = RttSpec.FiniteTcp.observe
          ⟨RttProofs.config row.incarnation.rtt_config, valid⟩ (RttProofs.tcp dataRtt) obs)
    -- the log before and after the arrival
    (hnp : NoProc inc.proto)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : ∀ net, network inc.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0 tcpEndpointConfig a'
        (entries inc.log ++ estBurst Msg x m rtt cg urg) inc.start.isReopened staleOffer handedOff cookie)
    (hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
        synAckUrgRest (slotRecordId at_ row) x.t rtt cg urg)
      (slotRecordId at_ row) after (synAckInc inc a' x m rtt cg urg)),
    ProcRowOk mem laws (config.places (slotRecordId at_ row)) key cookieKey deviceMtu s'
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
        synAckUrgRest (slotRecordId at_ row) x.t rtt cg urg)
      at_ after (synAckInc inc a' x m rtt cg urg)

variable {M Bf Rn Rw Ow : Type}

/-- The `ProcOut` of a processed `<SYN,ACK>` on a SYN-SENT row's record, the
urgent report `urg` queued after the reactions (RFC 9293 section 3.10.7.4,
sixth check); `synAck_procOut` with the report. -/
theorem synAck_urgProcOut
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {t : Nat}
    {at_ : Usize} {row after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (a' : Agreed)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hnm : slotRecordId at_ row ∈ names (toHostLog l))
    (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hstart : inc.start = .fresh ∨ inc.start = .listen)
    (hnp : NoProc inc.proto)
    (hend : ended inc.proto = false)
    (hph : phase inc.agreed inc.proto ≠ .start)
    (htime : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t)
    (hact : x.d.action = .process) (values : TcpLayerTopInv.FirstOf a' x.seg)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (htr : ∀ net, network inc.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0 tcpEndpointConfig a'
        (entries inc.log ++ estBurst Msg x m rtt cg urg) inc.start.isReopened
        (hostStaleOffer (toHostLog l) cs (slotRecordId at_ row) inc)
        (hostHandedOff (toHostLog l) cs (slotRecordId at_ row) inc) (cookie := inc.own.any Ev.isRebuilt))
    (hxt : x.t = t)
    (hours : crossingSyns inc.proto = false →
      ∀ s1 ∈ ourSyns inc.proto, ∀ s2 ∈ ourSyns inc.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty)
    (hgen : after.generation = row.generation) (hends : after.ends = row.ends)
    (hstate : after.state = .Established ∨ after.state = .CloseWait) (hnow : after.now.val = t)
    (step : TcpEffect.TimerStep after { row with now := after.now })
    (hdeferred : (after.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hrepNone : urg = none → after.reports = row.reports)
    (hrepSome : ∀ n, urg = some n →
      after.reports =
        { row.reports with
          urgent := true, urgent_remaining := after.reports.urgent_remaining, pending := true } ∧
      after.reports.urgent_remaining.val = n)
    (hadvice : after.retrans.negative_advice_owed = row.retrans.negative_advice_owed)
    (hok : ProcRowOk mem laws (config.places (slotRecordId at_ row)) key cookieKey deviceMtu s'
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
        synAckUrgRest (slotRecordId at_ row) x.t rtt cg urg)
      at_ after (synAckInc inc a' x m rtt cg urg))
    (est : TcpLayerTopRowRecovery.RtoEst after (synAckInc inc a' x m rtt cg urg))
    (hsettle : after.agreed.stamps = .Off → after.karn.active = false → row.karn.active = true →
      ∃ r, rtt = some r) :
    TcpLayerTopDataGeneralGo.ProcOut mem laws config key cookieKey deviceMtu s' cs l t at_ row after init inc x m
      (synAckUrgRest (slotRecordId at_ row) x.t rtt cg urg) (synAckInc inc a' x m rtt cg urg)
      urg := by
  exact {
    time := hxt
    taken := hact
    rest_internal := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp he
        refine Or.inl ⟨en, rfl,
          (TcpLayerTopHandshakeSynSentEstHost.estTail_react x.t rtt cg none en hen).2, ?_⟩
        cases rtt <;> simp only [estTail, List.nil_append, List.append_nil, List.cons_append,
          List.mem_cons, List.not_mem_nil, or_false] at hen
        · subst hen; exact Or.inl ⟨_, _, rfl⟩
        · rcases hen with rfl | rfl
          · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
          · exact Or.inl ⟨_, _, rfl⟩
      · cases urg with
        | none => cases he
        | some n =>
          obtain rfl := List.mem_singleton.mp he
          exact Or.inr (Or.inl ⟨_, rfl⟩)
    rest_reports := by
      intro e he r hr
      rcases List.mem_append.mp he with he | he
      · obtain ⟨en, -, rfl⟩ := List.mem_map.mp he
        exact absurd hr TcpLayerTopDataGeneralGoReact.reactCall_not_report
      · cases urg with
        | none => cases he
        | some n =>
          obtain rfl := List.mem_singleton.mp he
          cases hr
          exact ⟨n, rfl, rfl⟩
    rest_urgent := by
      intro n hn
      subst hn
      cases rtt <;> simp [synAckUrgRest, estTail, reactCall]
    reads := TcpLayerTopHandshakeSynSentEstHost.synAck_hostReads a' hR hnm hcs hstart hnp hend hph
      htime hact (toHostLog_synAckUrgRest _ _ _ _ _) hfits hdispatch complete
      (fun n hn => by exact_flag (htr n hn))
    carried := rfl
    agreed := fun hs => absurd hs
      (by rw [TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp]; simp)
    takesFirst := fun none_ => by rw [synAckInc_proto]; exact .of_arrival none_ values
    syns := by
      rw [synAckInc_proto]
      exact TcpLayerTopHandshakeSynSentCrossingStep.crossing_syns hnp x hours
    acks := fun _ => by
      rw [synAckInc_proto, synAckInc_agreed]
      obtain ⟨hdeadlines, hsent⟩ := TcpLayerTopHandshakeSynSentCrossingStep.crossing_acks _ _ _ hnp x t hxt
      exact ⟨hdeadlines, fun idx r hi hn hle => Or.inl (hsent idx r hi hn hle)⟩
    gen := hgen
    ends := hends
    not_closed := by rcases hstate with h | h <;> rw [h] <;> intro h' <;> cases h'
    not_listen := by rcases hstate with h | h <;> rw [h] <;> intro h' <;> cases h'
    now_eq := hnow
    timer := step
    deferred := hdeferred
    reports_none := fun hn => by
      have h := hrepNone hn
      exact ⟨by rw [h], by unfold rowPendingReports; rw [h]⟩
    reports_some := fun n hn => by
      obtain ⟨h1, h2⟩ := hrepSome n hn
      exact TcpLayerTopDataGeneralGo.UrgentSet.of_reports h1 h2
    advice := hadvice
    ok := hok
    rto_est := est
    burst := by
      refine ⟨TcpLayerTopHandshakeEstRxTrace.estTail Msg x.t rtt cg urg, ?_, ?_⟩
      · rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries,
          TcpLayerTopHandshakeEstRxTrace.estBurst_eq_cons]
      · intro e he
        simp only [TcpLayerTopHandshakeEstRxTrace.estTail, List.mem_append, List.mem_singleton] at he
        rcases he with (he | he) | he
        · cases rtt with
          | none => simp at he
          | some r => exact Or.inl ⟨x.t, r, List.mem_singleton.mp he⟩
        · exact Or.inr (Or.inr (Or.inl ⟨x.t, cg, he⟩))
        · cases urg with
          | none => simp at he
          | some n => exact Or.inr (Or.inl ⟨x.t, n, List.mem_singleton.mp he⟩)
    karn_settle := by
      intro off cleared act _ _ es hes
      obtain ⟨r, hr⟩ := hsettle off cleared act
      rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries,
        TcpLayerTopHandshakeEstRxTrace.estBurst_eq_cons] at hes
      have h2 := List.append_cancel_left hes
      injection h2 with _ h3
      subst h3
      refine ⟨.rtt x.t r, ?_, Or.inl ⟨_, _, rfl⟩⟩
      simp [TcpLayerTopHandshakeEstRxTrace.estTail, hr]
    loss_una := by
      intro es hes t y hy
      rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries,
        TcpLayerTopHandshakeEstRxTrace.estBurst_eq_cons] at hes
      have h2 := List.append_cancel_left hes
      injection h2 with _ h3
      subst h3
      cases rtt <;> cases urg <;> simp [TcpLayerTopHandshakeEstRxTrace.estTail] at hy
 }


end TcpLayerTopHandshakeSynSentEstTextUrg
