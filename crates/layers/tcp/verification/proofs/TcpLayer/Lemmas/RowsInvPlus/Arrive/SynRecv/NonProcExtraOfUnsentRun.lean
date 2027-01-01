import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.AckDeadlinesSnocRst
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Trace.ConnRstAfter
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Run
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx.OfTimeWait
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Effect.Arrive.ArriveReset
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.FirstSynAck
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Frame
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.R1.Sent
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.RowRecordsSynRecvNonProc
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvUnsentRfc TcpLayerTopHandshakeSynRecvUnsentEnv
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx rstTx)
open TcpLayerTopHandshakeSynRecvRstObs (QuietRst quietRst_rstTx rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerTopHandshakeConnRstStep (rstInc)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj bind_ok_inv)

section NonProcAndRstRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- `RowRecords` preserved across `rstInc inc x m tx more` (`replyRst` / `replyRst0`)
on a `SYN-RECEIVED` row. -/
theorem rowRecords_synRecv_rstInc {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    {netR : Network} {t : Nat} {stamp : Option UInt32} {hold : UInt32 → Bool} {more : SendMore}
    {tsval : UInt32}
    (eff : U64) (ow : Bool)
    (old : RowRecords deviceMtu (runsLaw laws) row inc)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (hsr : row.state = .SynReceived)
    (hle : row.now.val ≤ eff.val)
    (hact : x.d.action = .replyRst)
    (hack : x.seg.header.flags.ack = true)
    (hnc : crossingSynAck inc.proto x = false) :
    let tx := replyRstTx netR x.seg t stamp hold (tsval := tsval)
    RowRecords deviceMtu (runsLaw laws) { row with now := eff, owes := ow } (rstInc inc x m tx more) := by
  intro tx
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  let inc1 : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
  have hent1 : entries inc1.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
  have hproto1 : inc1.proto = inc.proto ++ [.received x] := by
    show proj (entries inc1.log) = proj (entries inc.log) ++ [.received x]
    rw [hent1, TcpLayerTopRowRecovery.proj_snoc_received]
  have hph0 : phase inc.agreed inc.proto = .synReceived := by
    rw [hm.phase_eq]; unfold rowPhase; rw [hsr]
  have hpeer := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph0
  have hrec1 : RowRecords deviceMtu (runsLaw laws) { row with now := eff, owes := ow } inc1 := by
    have heq_row : ({ row with now := eff, owes := ow } : conn.Conn Bf Rn) =
        owing { row with now := eff } row.ack_owed ow row.challenge row.ecn.ece_owed row.cold_mask
          row.incarnation.recv_cold.invalid_ack_at := rfl
    rw [heq_row]
    exact rowRecords_synRecv_nonProc eff row.ack_owed ow row.challenge row.ecn.ece_owed row.cold_mask
      row.incarnation.recv_cold.invalid_ack_at
      old hsr hle hne (.inr (.inr hact)) hnc (fun _ => TcpLayerEcnRefused.refusesEcn_of_ack hack) rfl hent1 rfl hpeer (fun act => nomatch hact.symm.trans act) id (fun _ => Or.inr ⟨Or.inr hact, id⟩) (Or.inl rfl) rfl
      (established_false_of_synReceived inc.agreed inc.proto hph0)
  let inc2 := rstInc inc x m tx more
  have htx_eq : tx = rstTx netR x.seg t stamp hold (tsval := tsval) :=
    (TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack netR x.seg t stamp hold hack tsval).symm
  have hq : QuietRst tx := by
    rw [htx_eq]; exact quietRst_rstTx netR x.seg t stamp hold tsval
  have hag2 : inc2.agreed = inc1.agreed := rfl
  have hent2 : entries inc2.log = entries inc1.log ++ [.sent tx more] := by
    show entries (TcpLayerTopRecoverable.extendLast inc1 (.entry (.sent tx more))).log = _
    rw [TcpLayerTopCloseHelpers.entries_extendLast_entry]
  have hproto2 : inc2.proto = inc1.proto ++ [.sent tx] := by
    show proj (entries inc2.log) = proj (entries inc1.log) ++ [.sent tx]
    rw [hent2, TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent]
  have queue1 : owedReplies inc1.agreed inc1.proto = owedReplies inc.agreed inc.proto ++ [.rst x.seg] := by
    rw [hproto1]
    exact TcpLayerTopHandshakeSynRecvRstTrace.owedReplies_snoc_rx_replyRst _ _ _ _ rfl hact
  have queue2 : owedReplies inc2.agreed inc2.proto = owedReplies inc.agreed inc.proto := by
    rw [hag2, hproto2, htx_eq]
    have answered := TcpLayerTopHandshakeSynRecvRstRfc.owedReplies_snoc_rstTx netR x.seg t stamp hold
      inc1.agreed inc1.proto (owedReplies inc.agreed inc.proto) [] queue1 hm.no_owed_rst tsval
    simpa only [List.append_nil] using answered
  have hest1 : established inc1.agreed inc1.proto = false := by
    rw [show inc1.agreed = inc.agreed from rfl, hproto1,
      TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne]
    exact established_false_of_synReceived inc.agreed inc.proto hph0
  have hest2 : established inc2.agreed inc2.proto = false := by
    rw [hag2, hproto2, TcpLayerTopHandshakeSynRecvRstObs.established_snoc_quiet _ _ tx hq]
    exact hest1
  have heo2 : earliestOutstanding inc1.agreed (proj (entries inc1.log) ++ [.sent tx]) =
      earliestOutstanding inc1.agreed (proj (entries inc1.log)) := by
    unfold earliestOutstanding
    rw [TcpLayerTopHandshakeSynRecvRstObs.sndState_snoc_quiet inc1.agreed _ tx hq]
  have hdef2 : deferredRtoOrigin inc1.agreed (entries inc1.log ++ [.sent tx more]) =
      deferredRtoOrigin inc1.agreed (entries inc1.log) :=
    deferredRtoOrigin_snoc_plain inc1.agreed _ tx more (isWindowProbe_false_of_reset hq.rst)
  have hpos2 : earliestRtoPosition inc1.agreed (entries inc1.log ++ [.sent tx more]) =
      earliestRtoPosition inc1.agreed (entries inc1.log) := by
    simp only [earliestRtoPosition, TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent, heo2, hdef2]
  have hord2 : ∀ y, earliestRtoPosition inc1.agreed (entries inc1.log) = some y →
      ordinaryRtoStallSince inc1.agreed (entries inc1.log ++ [.sent tx more]) y =
        ordinaryRtoStallSince inc1.agreed (entries inc1.log) y := by
    intro y hpos
    unfold ordinaryRtoStallSince
    dsimp only
    rw [hdef2]
    cases hd : ((deferredRtoOrigin inc1.agreed (entries inc1.log)).filter (fun o => o.seq == y)).map (·.time) with
    | some _ => rfl
    | none =>
      cases hout : earliestOutstanding inc1.agreed (proj (entries inc1.log)) with
      | some z =>
        have hzy : z = y := by
          simp only [earliestRtoPosition, hout, Option.some_or] at hpos
          exact Option.some.inj hpos
        subst hzy
        unfold stalledSince
        rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [TcpLayerTopHandshakeSynRecvRstObs.streamSend_quiet inc1.agreed tx hq]
      | none =>
        simp only [earliestRtoPosition, hout, Option.none_or] at hpos
        obtain ⟨o, ho, hseq⟩ := Option.map_eq_some_iff.mp hpos
        simp [ho, Option.filter, hseq] at hd
  have hcnt2 : ∀ y, earliestRtoPosition inc1.agreed (entries inc1.log) = some y →
      retransmissionTimeouts inc1.agreed (entries inc1.log ++ [.sent tx more]) y =
        retransmissionTimeouts inc1.agreed (entries inc1.log) y :=
    fun y hpos => retransmissionTimeouts_snoc_sent inc1.agreed _ tx more hq y hpos
  have hours2 : ourSyns inc2.proto = ourSyns inc1.proto := by
    rw [hproto2, TcpLayerTopHandshakeSynRecvRstObs.ourSyns_snoc_quiet _ tx hq]
  have hpeers2 : peerSyns inc2.proto = peerSyns inc1.proto := by
    rw [hproto2, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent]
  have hpassive2 : passiveOpen inc2.proto = passiveOpen inc1.proto := by
    rw [hproto2]; unfold passiveOpen
    rw [TcpLayerTopTimersSendRfc.peerSyn_snoc_sent]
  have hcas2 : crossingAckSeen inc2.proto = crossingAckSeen inc1.proto := by
    rw [hproto2, TcpLayerTopHandshakeSynRecvRstObs.crossingAckSeen_snoc_quiet _ tx hq]
  have hrecov2 : RowRecovery { row with now := eff, owes := ow } inc2 := by
    refine TcpLayerTopRowRecovery.rowRecovery_frame hrec1.1
      [.state, .sendIss, .sendNext, .sendWindow, .recover, .limitedSent, .retryClock, .handoff, .stamps, .karn, .rtt, .lastSend, .timerRetransmit, .timerHold, .probeSince, .largestFlight, .resentEnd, .repair, .sackAgreed, .limitedCredit, .epBudget, .epSent, .epPartial, .limitedBit] (by rr_parts_by [])
      [.una_since_far, .rxt_high, .lost_owed] (TcpLayerTopRowRecovery.RFld.logKept_rst hag2 _ hent2 (fun e he s n hs => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; subst he; cases hs; exact hq.rst)) ?_
    rr_fields
    case r1 =>
      exact hrec1.1.r1.snoc_sent_keep id rfl rfl rfl id rfl rfl rfl rfl rfl id hag2 hent2
        (fun hs => by
          rw [TcpLayerTopHandshakeSynRecvRstObs.streamSend_quiet inc1.agreed tx hq] at hs
          cases hs)
        (TcpLayerTopRowRecovery.Calm.single
          (by rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
            TcpLayerTopHandshakeSynRecvRstObs.sndState_snoc_quiet inc1.agreed _ tx hq])
          (fun x' m' h => by cases h) hdef2
          (fun y hy => ⟨by rw [hpos2]; exact hy, hord2 y hy⟩))
        (fun pa => by
          rw [hag2, hproto2, TcpLayerTopHandshakeSynRecvRstObs.probesAnswered_snoc_quiet _ _ tx hq]
            at pa
          exact pa)
        (fun s => by rw [hproto2, TcpLayerTopTimersSendRfc.peerSyn_snoc_sent]; exact s)
        hours2
    case newreno_sync =>
      exact fun hf hsyn => by
        rw [hag2, hent2, newRenoRecoveryEnd_snoc_sent _ _ _ _ hq]
        exact hrec1.1.newreno_sync hf hsyn
    case limited_sync =>
      exact fun _ hest => by rw [hest2] at hest; cases hest
    case retrans_origin_sync =>
      exact fun hf hflt => by
        obtain ⟨hp, hs, hc⟩ := hrec1.1.retrans_origin_sync hf hflt
        rw [hag2, hent2, hpos2, hord2 _ hp, hcnt2 _ hp]
        exact ⟨hp, hs, hc⟩
    case rto_sync =>
      exact fun hf hsyn rp hrp => by
        have hrtoq := (TcpLayerTopHandshakeSynRecvRstObsEnd.cong_observers_snoc_quiet inc1.agreed
            (entries inc1.log) tx more hq).2.2.2.2.1
        rw [hag2, hent2, hrtoq] at hrp
        exact hrec1.1.rto_sync hf hsyn rp hrp
    case handoff_sync =>
      exact fun hf hidle => by
        obtain ⟨hd, hn⟩ := hrec1.1.handoff_sync hf hidle
        refine ⟨fun held => ?_, fun hnone => by rw [hag2, hent2, hdef2]; exact hn hnone⟩
        obtain ⟨o, ho, hseq, htime, hpos, hcnt⟩ := hd held
        rw [hag2, hent2, hdef2, hpos2, hcnt2 _ hpos]
        exact ⟨o, ho, hseq, htime, hpos, hcnt⟩
    case syn_resent_timeout =>
      exact TcpLayerTopRowRecovery.synResentTimeout_of_same hrec1.1 id rfl hours2
    case karn_unsampled =>
      exact karnUnsampled_snoc_quiet hrec1.1.karn_unsampled hq hag2 hent2
    case rto_est_sync =>
      exact TcpLayerTopRowRecovery.rtoEst_of_same hrec1.1.rto_est_sync id rfl
        (by
          have hrtoq := (TcpLayerTopHandshakeSynRecvRstObsEnd.retrans_rto_snoc_quiet inc1.agreed
              (entries inc1.log) tx more hq tcpEndpointConfig.rto).2.2.2.2.1
          rw [hag2, hent2, hrtoq])
    case last_send_sync =>
      exact TcpLayerTopRowRecovery.lastSendLe_of_same hrec1.1.last_send_sync id rfl
        (by rw [hent2, lastTextSendAt_snoc_quiet _ tx more hq])
    case deferred_origin =>
      exact fun four =>
        (hrec1.1.deferred_origin four).of_origin rfl rfl rfl rfl rfl rfl
          (by
            intro pre hpre o ho
            rw [hent2] at hpre
            rw [hag2] at ho ⊢
            rcases TcpLayerTopRowRecovery.prefix_snoc_cases hpre with hp | rfl
            · exact (hrec1.1.deferred_origin four).syn_prefix_sync pre hp o ho
            · rw [hdef2] at ho
              rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
                TcpLayerTopTimersSendRfc.sndState_synAcked_snoc_sent]
              exact (hrec1.1.deferred_origin four).syn_prefix_sync _ (List.prefix_refl _) o ho)
          (by rw [hag2, hent2, hdef2])
    case timer_start =>
      exact hrec1.1.timer_start.log_append hag2 hent2 (by simp [List.takeWhile, Entry.isReaction])
    case hold_start =>
      exact hrec1.1.hold_start.log_append hag2 hent2 (by simp) (by simp [Entry.ecnHoldExpiry?])
        (by simp [List.takeWhile, Entry.isReaction])
    case una_since_far =>
      exact hrec1.1.una_since_far
    case flight_cover =>
      exact TcpLayerTopRowRecovery.flightCover_of_same hrec1.1.flight_cover id rfl rfl
        hag2 ⟨_, hent2⟩
    case resent_sync =>
      exact hrec1.1.resent_sync.of_same id rfl rfl rfl rfl rfl
        (fun y => by
          rw [hag2, hent2, TcpLayerTopRowRecovery.timerResentPosition_snoc_sent_rst _ _ _ _ _ hq])
        (fun y => by
          change outstanding (sndState inc2.agreed (proj (entries inc2.log))) y =
            outstanding (sndState inc1.agreed (proj (entries inc1.log))) y
          rw [hag2, hent2, TcpLayerTopRowRecovery.sndState_snoc_sent_rst _ _ _ _ hq])
    case dup_idle =>
      exact TcpLayerTopRowRecovery.DupIdle.of_same hrec1.1.dup_idle id rfl rfl (Or.inl (by
        rw [hag2, hent2, TcpLayerTopRowRecovery.dupAcks_snoc_nonrx _ _ _ (fun _ _ h => by cases h)
          (fun _ h => by cases h)]))
    case fast_gate =>
      exact hrec1.1.fast_gate.of_same id Iff.rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ _ he => by rw [hest2] at he; cases he)
    case spec_round =>
      intro _ he _ _
      rw [hest2] at he
      cases he
    case recover_cover =>
      exact TcpLayerTopRowRecovery.RecoverCover.of_same hrec1.1.recover_cover id rfl rfl rfl hag2 _ hent2
        (by simp)
    case go_back =>
      exact TcpLayerTopRowRecovery.GoBackCover.of_same hrec1.1.go_back id rfl hag2 _ hent2
        (by simp)
    case go_back_pending =>
      exact TcpLayerTopRowRecovery.GoBackPending.of_step_rst hrec1.1.go_back_pending
        (fun hf _ => ⟨hf, Nat.le_refl _, Nat.le_refl _, rfl, Nat.le_refl _⟩) hag2 _ hent2
        (fun e he s n hs => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
          subst he; cases hs; exact hq.rst)
        (fun hs => by rw [hours2]; exact hs)
        (.of_owed fun owed => by
          rw [queue1] at owed
          rw [queue2]
          simpa using owed)
    case iw_count => exact TcpLayerTopRowIwCount.IwCount.of_not_est hest2
    case lt_credit => exact TcpLayerTopRowIwCount.LtCredit.of_not_est hest2
  have hreads2 : RowReads deviceMtu { row with now := eff, owes := ow } inc2 := by
    refine TcpLayerTopRowReads.RowReads.frame hrec1.2.1 ([])
      (by parts_same)
      []
      (by xparts_same)
      [.challenge]
      (fun o ho => by
        obtain rfl := List.mem_singleton.mp ho
        exact TcpLayerTopRowReads.RObs.challenge_of_append hag2 _ hent2)
      [.SynReceived]
      (TcpLayerTopRowReads.state_mem_single hsr) ?_
    reads_rest
    case ecn_may_mark =>
      exact TcpLayerTopRowReads.ecnMayMark_of_mono hrec1.2.1.ecn_may_mark rfl rfl id (fun hm_ecn => by
        rw [hproto2, (TcpLayerTopHandshakeSynRecvRstObs.ecn_observers_snoc_quiet
          inc1.agreed inc1.proto tx hq).2.1]
        exact hm_ecn)
    case ecn_unrefused =>
      exact ecnUnrefused_of_same hrec1.2.1.ecn_unrefused rfl rfl (by
        rw [hproto2, TcpLayerEcnRefused.ecnRefused_snoc (TcpLayerTopTimersSendRfc.peerSyns_snoc_sent ..) rfl]
        exact id)
    case probe_sync =>
      have hold_p := hrec1.2.1.probe_sync
      exact probeSync_of_same hold_p rfl rfl rfl (by
          rw [hag2, hproto2]
          exact TcpLayerTopDataGeneralGoProcAlive.effProbeSent_snoc_quiet _ _ _
            (by simp [TcpLayerTopDataGeneralGoProcAlive.isEffProbeEv, isEffProbe, hq.data, hq.fin])
            rfl)
    case crossing_taken =>
      have hc := hrec1.2.1.crossing_taken
      exact crossingTaken_of_same hc rfl rfl (by rw [hours2]) (by rw [hpeers2]; exact id)
    case first_syn_ack =>
      exact firstSynAck_of_step hrec1.2.1.first_syn_ack rfl rfl rfl rfl rfl
        (by rw [hours2])
    case crossing_awaited =>
      have hc := hrec1.2.1.crossing_awaited
      exact crossingAwaited_of_same hc rfl rfl hpassive2 (by rw [hpeers2, hcas2]; exact id)
    case awaited_syns =>
      have ha := hrec1.2.1.awaited_syns
      exact awaitedSyns_of_same ha rfl rfl hpassive2 (fun ⟨hp, ho⟩ =>
          ⟨peerSynIrs_of_same hp rfl (by rw [hproto2]; simp [rxs, List.filterMap_append, Event.rx?]),
           fun ours hfind => by
             rw [hproto2, TcpLayerTopTimersSendRfc.txs_snoc_sent] at hfind ⊢
             have hinitF : tx.seg.isInitialSyn = false := by simp [Segment.isInitialSyn, hq.syn]
             have hsynF : tx.seg.isSyn = false := by simp [Segment.isSyn, hq.syn]
             rw [List.find?_append] at hfind
             cases hf : (txs inc1.proto).find? (·.seg.isInitialSyn) with
             | some _ =>
               rw [hf, Option.some_or] at hfind
               rw [List.filter_append, show [tx].filter _ = [] by simp [hsynF], List.append_nil]
               exact ho ours (hf.trans hfind)
             | none =>
               rw [hf, Option.none_or, List.find?_singleton, hinitF] at hfind
               cases hfind⟩)
    case awaited_fresh =>
      have hf := hrec1.2.1.awaited_fresh
      intro sr act aw off offer
      obtain ⟨hAck, hNext, hBytes, hCount, hAt, hTs, hSyn⟩ :=
        hf sr (hpassive2 ▸ act) aw off offer
      refine ⟨hAck, hNext, fun t0 => ?_, hCount, hAt, ?_, ?_⟩
      · rw [hproto2]
        unfold bytesSent at hBytes ⊢
        rw [TcpLayerTopTimersSendRfc.txs_snoc_sent, List.filter_append, List.map_append,
          List.sum_append, hBytes t0]
        by_cases ht : tx.t ≤ t0 <;> simp [ht, hq.data]
      · rw [hag2, hproto2, TcpLayerTopHandshakeSynRecvRstObs.tsState_snoc_quiet _ _ tx hq, hTs]
        rfl
      · rw [hours2]
        exact hSyn
    case awaited_open =>
      have h := hrec1.2.1.awaited_open
      exact awaitedOpen_of_same h rfl rfl rfl rfl (fun hlog => by
          rw [hproto2]
          exact awaitedLogOk_append [.sent tx] (by simp [rxs, Event.rx?]) hlog)
    case awaited_quiet =>
      have h := hrec1.2.1.awaited_quiet
      exact awaitedQuiet_of_same h rfl rfl hpassive2 rfl (by
          rw [hproto2, TcpLayerTopTimersSendRfc.ectEver_snoc_sent]
          simp [hq.ect])
    case synack_head =>
      intro four ntw
      exact (fun h => by
        unfold TcpLayerTopRowSynUnacked.SynAckOwedHead at h ⊢
        rw [hag2, hproto2]
        exact TcpLayerTopRowSynUnacked.head_snoc_sent h (fun _ => Or.inl hq.fin)) (hrec1.2.1.synack_head four ntw)
    case synack_ack =>
      have h := hrec1.2.1.synack_ack
      exact synAckAck_of_step h rfl
          (fun hm => by
            rw [hag2, hproto2] at hm
            exact TcpLayerTopRowSynUnacked.mem_snoc_sent hm) rfl rfl id rfl rfl
        (fun _ _ flag => Or.inr ⟨flag, fun n member => by
          rw [queue1] at member
          rw [queue2]
          rcases List.mem_append.mp member with before | reset
          · exact before
          · rw [List.mem_singleton] at reset; cases reset⟩)
    case isn_chosen =>
      exact hrec1.2.1.isn_chosen.of_same rfl rfl rfl rfl rfl rfl le_rfl (TcpLayerTopRowReads.created_of_append _ hent2)
    case seat_reads =>
      have h := hrec1.2.1.seat_reads
      exact seatReads_of_append h rfl rfl rfl rfl rfl rfl id rfl hag2 _ hent2 (fun _ _ _ => (TcpLayerTopRowReads.noRed_cons (by simp [TcpLayerTopRowReads.NoRedEntry, Segment.isSynAck, hq.syn]) TcpLayerTopRowReads.noRed_nil))
    case syn_recv_lost =>
      have h := hrec1.2.1.syn_recv_lost
      exact synRecvLost_of_log h rfl rfl rfl rfl rfl hours2
          (by rw [hproto2]; simp [rxs, List.filterMap_append, Event.rx?])
  exact ⟨hrecov2, hreads2,
    hrec1.2.2.1.of_append (RowPathCong.same_state rfl) rfl rfl rfl rfl hent2
      (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact ⟨nofun, nofun⟩),
    hrec1.2.2.2.of_same_hist id rfl (fun _ places => by
      rw [hag2, hent2]
      exact TcpLayerTopRowSack.sackReport_append places _ _ _
        (fun e he _ => by rw [List.mem_singleton.mp he]; nofun)
        (fun e he _ _ same => by rw [List.mem_singleton.mp he] at same; cases same)) rfl (Nat.le_refl _)
      (fun four hf hmax => (hrec1.2.2.2.first_owed four hf hmax).elim
        (fun fast => absurd fast.1 (old.2.1.syn_recv_fresh hsr).not_fast) Or.inr)
      (fun four => by
        rw [hag2, hent2, TcpLayerTopRowSackDup.sackDupAcks_snoc_nonrx _ _ _ (fun _ _ h => by cases h) (fun _ h => by cases h)]
        exact hrec1.2.2.2.sack_dups_le four)
      (Nat.le_refl _)⟩

end NonProcAndRstRecords

section NonProcNativeExtra

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- Extract `NonProcExtra` directly from an unsent `SYN-RECEIVED` `UnsentOutcome.nonProc`
and the native `arrive_open_general_with` run. -/
theorem nonProcExtra_of_unsent_run {M : Type}
    {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {c c' : conn.Conn B E} {a : Agreed} {tr : List (Entry M)} {rs : ReceiveState}
    {t : Nat} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {act : RxAction} {throttled off : Bool} (m : RecvMore)
    (env : UnsentEnv deviceMtu c a (proj tr) rs)
    (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hwin0 : c.incarnation.challenge.window_ms.val ≤ c.now.val)
    (hcnt0 : ∀ (rb0 : Usize) (k0 : Std.Array U8 32#usize),
      c.incarnation.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb0 deviceMtu k0) a tr
          c.incarnation.challenge.window_ms.val)
    (hgen : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (.None, c'))
    (hact : act = .dropSilent ∨ act = .replyAck)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hrecv : RecvOk net (tcpLocalConfigOf rb deviceMtu key) a (proj tr)
      (openRxWithThrottle (offRow c) t bts arv act false rs.queued none throttled))
    (hrow : NonProcRow (TcpEffect.ecnOffIf off c) c')
    (hthrottle : throttled = true → act = .dropSilent ∧
      ∃ challenged, conn.Conn.owe_challenge_ack iR iM eR eM c = ok challenged ∧
        challenged.incarnation.ack_owed = false) :
    NonProcExtra deviceMtu c c' a tr
      (openRxWithThrottle (offRow c) t bts arv act false rs.queued none throttled) m := by
  let x := openRxWithThrottle (offRow c) t bts arv act false rs.queued none throttled
  obtain ⟨hB, hB2, hW⟩ := env.recv_bounds
  have hst := env.state
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hv1 : x.d.verdict ≠ .rejectSendAck := rxVerd_off_ne_reject c arv.segment
  have hv2 : x.d.verdict ≠ .dropMissingTs := rxVerd_off_ne_missing c arv.segment
  have hrun := TcpLayerTopHandshakeSynRecvUnsentRun.unsent_run iR iM eR eM c sg bytes sack
    sack_len ce .None c' hst env.max_iss env.una_iss env.iss_lt hB2 hgen
  cases hrun with
  | rst hr _ hreset =>
    have hrs : arv.segment.header.flags.rst = true := by rw [hfl]; exact hr
    obtain ⟨_, a2, a3⟩ := TcpLayerArrive.arrive_reset_eq iR iM eR eM c c' sg.seq hB hB2 hW hreset
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseqeq : arv.segment.header.seq = rxRcvNxt c ↔ sg.seq.val = c.recv.next.val % 4294967296 := by
      rw [hseg.seq, rxRcvNxt, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hsq]
    have hsub : (UInt32.ofNat sg.seq.val - UInt32.ofNat c.recv.next.val) =
        arv.segment.header.seq - rxRcvNxt c := by rw [hseg.seq]; rfl
    by_cases hq : arv.segment.header.seq = rxRcvNxt c
    · exfalso
      have hq' : sg.seq.val = c.recv.next.val % 4294967296 := hseqeq.mp hq
      obtain ⟨pos, hpos, hposv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
      have hpn : pos = c.recv.next := UScalar.eq_of_val_eq (by
        rw [hposv]; exact (TcpLayerAcceptable.at_next _ _ hB hsq).mpr hq')
      have hc1 : arrive.Conn.reset iR iM eR eM c = ok c' := by
        match (TcpEffect.arrive_reset_effect iR iM eR eM c sg.seq c').mp hreset with
        | .reset _ reset_ok => exact reset_ok
        | .challenge_not_owed lift_ok not_next .. =>
          rw [hpos] at lift_ok; exact absurd ((ok_inj lift_ok).symm.trans hpn) not_next
        | .challenge_owed lift_ok not_next .. =>
          rw [hpos] at lift_ok; exact absurd ((ok_inj lift_ok).symm.trans hpn) not_next
        | .out_of_window lift_ok not_next .. =>
          rw [hpos] at lift_ok; exact absurd ((ok_inj lift_ok).symm.trans hpn) not_next
      obtain ⟨_, hpas_c, hact_c⟩ :=
        TcpLayerTopHandshakeSynRecvClassifyAck.reset_syn_recv_spec iR iM eR eM c c' hst hc1
      have hst' : c'.state = .SynReceived := (show c'.state = c.state from congrArg (·.state) hrow.eq).trans hst
      cases hop : TcpLayerReturnsToListen.returnsToListen c with
      | true =>
        obtain ⟨mask, rs, hc1', _, _, _⟩ := hpas_c hop
        rw [hc1'] at hst'
        by_cases hqueued : UScalar.cast .U64 c.send_buffer.len > 0#u64 <;>
          simp [passiveResetRow, hqueued, listenRow] at hst'
      | false => obtain ⟨_, _, hc1', _, _, _⟩ := hact_c hop; rw [hc1'] at hst'; cases hst'
    · have hq' : sg.seq.val ≠ c.recv.next.val % 4294967296 := fun e => hq (hseqeq.mpr e)
      by_cases hw : rstInCurrentWindow 0 (rxRcvWnd c)
          ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
      · obtain ⟨c1, howe, rfl⟩ := a2 hq' (by rw [hsub]; exact hw)
        refine nonProcExtra_of_challenge_owe howe ht hwin0 hcnt0 (fun hav rb0 k0 => ?_)
        have hact_eq : act = .replyAck := by
          have hthrF : throttled = false := by
            cases hth : throttled with
            | false => rfl
            | true =>
              obtain ⟨_, chd, hchd, hnoAck⟩ := hthrottle hth
              obtain ⟨res, hrd, _, _, hfr, _, _, _, hsentAv, _, _⟩ :=
                TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec iR iM eR eM c
              obtain rfl := ok_inj (hchd.symm.trans hrd)
              rw [hfr, hsentAv, hav] at hnoAck; simp at hnoAck
          rcases hact with rfl | rfl
          · exfalso
            have hrst : x.seg.header.flags.rst = true := hrs
            have haok := syncedAction_of_admitted hrecv hdisc env.phase env.time_wait hv1 hv2 (.inl hrst)
            have heff_w : effectiveRcvWnd a (proj tr) x = rxRcvWnd c := env.eff_wnd _ rfl rfl
            have hn : x.d.rcvNxt = rxRcvNxt c := rfl
            have hneq : x.seg.header.seq ≠ rxRcvNxt c := hq
            have hw' : rstInCurrentWindow 0 (rxRcvWnd c)
                ((x.seg.header.seq - rxRcvNxt c).toNat : Int) := hw
            have ht0 : x.d.throttled = false := hthrF
            have ha0 : x.d.action = .dropSilent := rfl
            change SyncedActionOk (tcpLocalConfigOf rb deviceMtu key) a (proj tr) x x.d.action at haok
            have outside : rxRcvWnd c ≤ (x.seg.header.seq - rxRcvNxt c).toNat := by
              simpa [SyncedActionOk, hrst, hn, hneq, heff_w, tcpLocalConfigOf, ChallengeOk, ht0, ha0]
                using haok
            have inside := hw'.2
            omega
          · rfl
        exact challengeAnswered_sr_rst rb0 k0 env.phase hact_eq hv1 hv2 hrs
      · obtain rfl := a3 hq' (by rw [hsub]; exact hw)
        exact Or.inl rfl
  | passiveRetry _ _ retry _ =>
    obtain ⟨_, rfl⟩ := TcpEffect.repeatedSynEcn_row iR iM eR eM
      (TcpEffect.retry_passive_syn_unsent iR iM eR eM retry)
    exact Or.inl rfl
  | outside _ _ _ _ _ _ _ _ _ _ _ _ _ hrow_eq =>
    rw [hrow_eq]; exact Or.inl (by rw [TcpEffect.oowAckRow_frame])
  | syn L W isAcc ls hr hL hW' hacc hls hgo hsyn _ _ _ hrow_run =>
    have hrs : arv.segment.header.flags.rst = false := by rw [hfl]; exact hr
    have hss : arv.segment.header.flags.syn = true := by rw [hfl]; exact hsyn
    obtain ⟨W', hW'', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    obtain rfl := ok_inj (hW'.symm.trans hW'')
    have hacc_eq : isAcc = rxInWin c arv.segment :=
      TcpLayerTopDataGeneralRxBridge.acceptable_eq c hseg hB hB2 hW L W isAcc hL hWv hacc
    have hzw_iff := TcpLayerTopDataGeneralRxBridge.zeroWindowAllow_iff c hseg hB hB2 W ls hWv hls
    have hin : rxInWin (offRow c) arv.segment = true := by
      rcases hgo with hg | hg
      · rw [rxInWin_off, ← hacc_eq]; exact hg
      · obtain ⟨-, hsy0, -⟩ := hzw_iff.mp hg; rw [hss] at hsy0; cases hsy0
    obtain ⟨hpascase, -⟩ :=
      TcpLayerTopHandshakeSynRecvClassifyAck.arrive_open_syn_syn_recv_spec iR iM eR eM c sg hst
    have hst' : c'.state = .SynReceived := (show c'.state = c.state from congrArg (·.state) hrow.eq).trans hst
    cases hop : TcpLayerReturnsToListen.returnsToListen c with
    | true =>
      exfalso
      obtain ⟨_, hsy2, _, _⟩ := hpascase hop
      obtain rfl := ok_inj (hrow_run.symm.trans hsy2)
      cases hst'
    | false =>
      have stays : relistens a (proj tr) = false := by
        exact env.relistens_row.trans hop
      obtain ⟨cc, hcc1, hmark⟩ :=
        TcpLayerTopHandshakeSynRecvClassifyAck.arrive_open_syn_active_run iR iM eR eM c sg hst hop env.iss_lt
      rcases hmark with same | ⟨_, _, _, _, ⟨ack, _, hlo, hhi⟩, _⟩
      · obtain rfl := ok_inj (hrow_run.symm.trans same)
        refine nonProcExtra_of_challenge_owe hcc1 ht hwin0 hcnt0 (fun hav rb0 k0 => ?_)
        have hact_eq : act = .replyAck := by
          have hthrF : throttled = false := by
            cases hth : throttled with
            | false => rfl
            | true =>
              obtain ⟨_, chd, hchd, hnoAck⟩ := hthrottle hth
              obtain ⟨res, hrd, _, _, hfr, _, _, _, hsentAv, _, _⟩ :=
                TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec iR iM eR eM c
              obtain rfl := ok_inj (hchd.symm.trans hrd)
              rw [hfr, hsentAv, hav] at hnoAck; simp at hnoAck
          rcases hact with rfl | rfl
          · exfalso
            have hx : x.seg.header.flags.syn = true := hss
            have hrst : x.seg.header.flags.rst = false := hrs
            have hin' : x.d.inWindow = true := hin
            have haok := syncedAction_of_admitted hrecv hdisc env.phase env.time_wait hv1 hv2 (.inr hin')
            have ht0 : x.d.throttled = false := hthrF
            have ha0 : x.d.action = .dropSilent := rfl
            change SyncedActionOk (tcpLocalConfigOf rb deviceMtu key) a (proj tr) x x.d.action at haok
            simp [SyncedActionOk, hrst, hx, stays, tcpLocalConfigOf, ChallengeOk, ht0, ha0] at haok
          · rfl
        exact challengeAnswered_sr_syn rb0 k0 env.phase stays hact_eq hv1 hv2 hrs hss
      · exfalso
        have hl : c.incarnation.send.iss.val < ack.val := hlo
        have hh : ack.val ≤ c.incarnation.send.max.val := hhi
        have hm : c.incarnation.send.max = c.incarnation.send.iss := env.max_iss
        rw [hm] at hh; omega
  | noAck _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrow_eq =>
    rw [hrow_eq]; exact Or.inl rfl
  | ack _ _ _ _ _ _ _ _ _ _ _ _ hrun_ack =>
    rw [TcpLayerTopHandshakeSynRecvUnsentRun.ack_before_syn_ack_eq] at hrun_ack
    by_cases h0 : sg.ack = 0#u32
    · simp only [h0, ↓reduceIte] at hrun_ack
      cases (Prod.mk.inj (ok_inj hrun_ack)).1
    · simp only [h0, ↓reduceIte] at hrun_ack
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrun_ack)
      exact Or.inl rfl

end NonProcNativeExtra

section HostStepPlusHelpers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-! ## 3. Carried host-step helpers (`TakenArriveOblPlus`, `close`, `endNext`, `connRst`, `nonProc`, `reset`, `process`) -/

/-- Carried counterpart of `TakenArriveObl`: the arrival is taken (`Arrival.Done`) and
preserves `TcpTopInvPlus`, `At`, and `OnTime`. -/
def TakenArriveOblPlus
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  ∃ (s' : Tcp M Bf Rn Rw Ow) (events : List (CallsEv Msg)),
    Tcp.arrive_ready mem s now b = ok (.Done, s') ∧
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ events) (h ++ .below b :: answer .Done) ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) events ∧
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)

theorem TakenArriveOblPlus.toArriveOblPlus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    (htaken : TakenArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b := by
  obtain ⟨s', events, harr, hPlus, hAt, hOT⟩ := htaken
  exact ⟨.Done, s', harr, trivial, Or.inl ⟨events, hPlus, hAt, hOT, nofun, nofun⟩⟩

end HostStepPlusHelpers

#print axioms rowRecords_synRecv_rstInc
#print axioms nonProcExtra_of_unsent_run
#print axioms TakenArriveOblPlus.toArriveOblPlus
end TcpLayerTopRowsInvPlusArriveSynRecv
