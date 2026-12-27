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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynRecv.Awaited.Agree
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx.OfTimeWait
import TcpLayer.Lemmas.Row.Iw.Count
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
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Recovery.TimeoutsOfPartialEpisode
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx rstTx)
open TcpLayerTopHandshakeSynRecvRstObs (QuietRst quietRst_rstTx rstHeld rstHeld_ok)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecv

open TcpLayerArrive (ok_inj bind_ok_inv)

section NonProcAndRstRecords

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # Matched `SYN-RECEIVED` Transport Arrival Over `TcpTopInvPlus`

Proves the carried (`TcpTopInvPlus` / `TakenArriveOblPlus` / `ArriveOblPlus`) building blocks
for matched `SYN-RECEIVED` transport arrivals:

1. `RowRecords` preservation across non-processing `SYN-RECEIVED` arrivals (`nonProc`)
   and `<RST>` replies (`replyRst`, `replyRst0`), unconditionally.
2. Native challenge-window extraction on `SYN-RECEIVED` `nonProc`
   outcomes (both sent and unsent), unconditionally.
3. Carried (`TcpTopInvPlus` / `TakenArriveOblPlus` / `ArriveOblPlus`) step lemmas for
   `SYN-RECEIVED` arrival sub-arms:
   * active `<RST>` refusal (`synRecv_reset_step_plus`),
   * quiet drop / ACK / challenge-ACK (`synRecv_nonProcess_step_plus`),
   * `<RST>` reply to an unacceptable `<ACK>` (`synRecv_connRst_step_plus`),
   * full-ring unsent `<SEQ=0><CTL=RST>` drop (`unsent_arm_replyRst0_full_plus`),
   * processed `<ACK>` advancing `SND.UNA` (`arrive_process_step_records_of_out`,
     `synRecv_of_outcome_taken_plus_full`),
   * simultaneous-open `crossing = .Awaited` marked `CrossingTimestampOutcome`
     (`synRecv_crossing_marked_taken_plus`, proving `CrossingStepFacts.fresh` from
     `RowReads.awaited_fresh` and `ReopenKept` from `from_tw_clear` unconditionally).
-/

/-! ## 1. `RowRecords` across `SYN-RECEIVED` non-processing arrivals and `<RST>` replies -/

theorem established_false_of_synReceived (a : Agreed) (p : List Event)
    (hph : phase a p = .synReceived) : established a p = false := by
  unfold phase at hph
  cases he : established a p
  · rfl
  · simp [he] at hph

private theorem stalledSince_snoc_np {M' : Type} {x : Rx} (hne : x.d.action ≠ .process)
    (a : Agreed) (tr : List (Entry M')) (m : RecvMore) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [.received x m]) y = stalledSince a tr y := by
  unfold stalledSince
  simp only [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil, TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx,
    TcpLayerTopHandshakeSynSentDropSpec.sndState_snoc_np hne, hout,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
    TcpLayerTopHandshakeSynSentDropSpec.beq_process_false hne,
    Bool.and_false, Bool.false_and, Bool.or_false]

theorem tsState_none_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) (hnc : crossingSynAck p x = false)
    (hnone : tsState a p = none) :
    tsState a (p ++ [.received x]) = none := by
  rw [TcpLayerTopDataGeneralRx.tsState_snoc_received, hnone]
  have hb : (x.d.action == .process) = false := beq_false_of_ne hne
  have hhs : isHandshakeSyn p x = false := by
    unfold isHandshakeSyn
    rw [hb, hnc]
    rfl
  cases hp : peerSyn p <;> simp [rxEffect, hb, hhs, hp]

theorem peerSynIrs_snoc_nonProcess {row : conn.Conn Bf Rn} (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process)
    (old : TcpLayerTopHandshakeSynRecvAwaitedAgree.PeerSynIrs row p) :
    TcpLayerTopHandshakeSynRecvAwaitedAgree.PeerSynIrs row (p ++ [.received x]) := by
  intro theirs hfind
  have hrxs : rxs (p ++ [.received x]) = rxs p ++ [x] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  have hpred : (x.seg.isInitialSyn && x.d.action == .process) = false := by
    rw [beq_false_of_ne hne, Bool.and_false]
  rw [hrxs, List.find?_append] at hfind
  cases hf : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) with
  | some _ =>
    rw [hf, Option.some_or] at hfind
    exact old theirs (hf.trans hfind)
  | none =>
    rw [hf, Option.none_or, List.find?_singleton, hpred] at hfind
    cases hfind

/-- `RowRecovery` preserved across any non-processing arrival (`x.d.action ≠ .process`)
on a `SYN-RECEIVED` row. -/
theorem rowRecovery_synRecv_nonProc
    {row : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (eff : U64) (ak ow : Bool) (ch : conn.ChallengeLimit) (ece : Bool) (cm : U8) (invAt : U64)
    (old : RowRecovery row inc)
    (hne : x.d.action ≠ .process)
    (keep : x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .replyRst)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m])
    (hlim : (cm.val &&& conn.COLD_LIMITED.val) = (row.cold_mask.val &&& conn.COLD_LIMITED.val))
    (hnest : established inc.agreed inc.proto = false)
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    RowRecovery (owing { row with now := eff } ak ow ch ece cm invAt) inc' := by
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hlog, TcpLayerTopRowRecovery.proj_snoc_received]
  have hsnd : sndState inc.agreed (proj (entries inc.log) ++ [.received x]) =
      sndState inc.agreed (proj (entries inc.log)) :=
    TcpLayerTopHandshakeSynSentDropSpec.sndState_snoc_np hne inc.agreed (proj (entries inc.log))
  have hno_ack : acksNew inc.agreed (proj (entries inc.log)) x = false := by
    unfold acksNew; rw [hsnd, TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]
  have hno_dup : isDuplicateAck inc.agreed (proj (entries inc.log)) x = false := by
    unfold isDuplicateAck; simp [TcpLayerTopHandshakeSynSentDropSpec.beq_process_false hne]
  have heo_eq : earliestOutstanding inc.agreed (proj (entries inc.log) ++ [.received x]) =
      earliestOutstanding inc.agreed (proj (entries inc.log)) := by
    unfold earliestOutstanding; rw [hsnd]
  have hdef_eq : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) =
      deferredRtoOrigin inc.agreed (entries inc.log) := by
    unfold deferredRtoOrigin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [TcpLayerTopRowRecovery.proj_snoc_received, heo_eq]
    simp [TcpLayerTopHandshakeSynSentDropSpec.beq_process_false hne]
  have hpos_eq : earliestRtoPosition inc.agreed (entries inc.log ++ [.received x m]) =
      earliestRtoPosition inc.agreed (entries inc.log) := by
    simp only [earliestRtoPosition, TcpLayerTopRowRecovery.proj_snoc_received, heo_eq, hdef_eq]
  have hord_eq : ∀ y, earliestRtoPosition inc.agreed (entries inc.log) = some y →
      ordinaryRtoStallSince inc.agreed (entries inc.log ++ [.received x m]) y =
        ordinaryRtoStallSince inc.agreed (entries inc.log) y := by
    intro y hpos
    unfold ordinaryRtoStallSince
    dsimp only
    rw [hdef_eq]
    cases hd : ((deferredRtoOrigin inc.agreed (entries inc.log)).filter (fun o => o.seq == y)).map (·.time) with
    | some _ => rfl
    | none =>
      cases hout : earliestOutstanding inc.agreed (proj (entries inc.log)) with
      | some z =>
        have hzy : z = y := by
          simp only [earliestRtoPosition, hout, Option.some_or] at hpos
          exact Option.some.inj hpos
        subst hzy
        exact stalledSince_snoc_np hne inc.agreed (entries inc.log) m z
          (TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding hout)
      | none =>
        simp only [earliestRtoPosition, hout, Option.none_or] at hpos
        obtain ⟨o, ho, hseq⟩ := Option.map_eq_some_iff.mp hpos
        simp [ho, Option.filter, hseq] at hd
  have hcnt_eq : ∀ y, earliestRtoPosition inc.agreed (entries inc.log) = some y →
      retransmissionTimeouts inc.agreed (entries inc.log ++ [.received x m]) y =
        retransmissionTimeouts inc.agreed (entries inc.log) y := by
    intro y hpos
    rw [retransmissionTimeouts_snoc_received, hpos_eq, hpos]
    simp [TcpLayerTopHandshakeSynSentDropSpec.beq_process_false hne]
  refine TcpLayerTopRowRecovery.rowRecovery_frame old
    [.state, .sendIss, .sendNext, .sendWindow, .recover, .limitedSent, .retryClock, .handoff, .stamps, .karn, .rtt, .lastSend, .timerRetransmit, .timerHold, .probeSince, .largestFlight, .resentEnd, .repair, .sackAgreed, .limitedCredit, .epBudget, .epSent, .epPartial, .limitedBit, .iwBit] (by rr_parts_by [])
    [.una_since_far, .rxt_high, .lost_owed] (TcpLayerTopRowRecovery.RFld.logKept_nosent hag _ hlog (by simp)) ?_
  rr_fields
  case r1 =>
    exact old.r1.append_calm id rfl rfl rfl rfl rfl rfl rfl rfl rfl id hag hlog
      (TcpLayerTopRowRecovery.Calm.single
        (by rw [TcpLayerTopRowRecovery.proj_snoc_received]; exact hsnd)
        (fun x' m' h hp => by cases h; exact hne hp.2) hdef_eq
        (fun y hy => ⟨by rw [hpos_eq]; exact hy, hord_eq y hy⟩))
      (by simp) (by simp)
      (fun pa => by
        rw [hproto, hag, TcpLayerTopDataArriveRfcCore.probesAnswered_snoc_nonProcess _ _ _ hne] at pa
        exact pa)
      (fun s => by
        rw [hproto, TcpLayerTopDataArriveRfcCore.peerSyn_snoc_nonProcess _ _ hne]; exact s)
      (by rw [hproto]; simp [ourSyns, txs, List.filterMap_append, Event.tx?])
  case newreno_sync =>
    exact fun hf hsyn => by
        rw [hag, hlog, TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_received, hno_ack, hno_dup]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and]
        exact old.newreno_sync hf hsyn
  case limited_sync =>
    exact fun hf hest hep hdup => by
        change established inc'.agreed (proj (entries inc'.log)) = true at hest
        rw [hag, hlog, TcpLayerTopRowRecovery.proj_snoc_received,
          TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne] at hest
        rw [hag, hlog, TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ x m hno_ack] at hep
        rw [hag, hlog, dupAcks_snoc_received, hno_ack, hno_dup] at hdup
        simp only [Bool.false_eq_true, ↓reduceIte] at hdup
        rw [hag, hlog, limitedSent_snoc_received_old _ _ x m hno_ack]
        exact old.limited_sync hf hest hep hdup
  case retrans_origin_sync =>
    exact fun hf hflt => by
        obtain ⟨hp, hs, hc⟩ := old.retrans_origin_sync hf hflt
        simp only [owing]
        rw [hag, hlog, hpos_eq, hord_eq _ hp, hcnt_eq _ hp]
        exact ⟨hp, hs, hc⟩
  case rto_sync =>
    exact fun hf hsyn rp hrp => by
        rw [hag, hlog, TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_received, hno_ack] at hrp
        cases hr0 : rtoRecoveryPoint inc.agreed (entries inc.log) with
        | none => rw [hr0] at hrp; cases hrp
        | some r0 =>
          rw [hr0] at hrp
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrp
          exact old.rto_sync hf hsyn rp (hr0.trans hrp)
  case handoff_sync =>
    exact fun hf hidle => by
        obtain ⟨hd, hn⟩ := old.handoff_sync hf hidle
        refine ⟨fun held => ?_, fun hnone => by rw [hag, hlog, hdef_eq]; exact hn hnone⟩
        obtain ⟨o, ho, hseq, htime, hpos, hcnt⟩ := hd held
        simp only [owing]
        rw [hag, hlog, hdef_eq, hpos_eq, hcnt_eq _ hpos]
        exact ⟨o, ho, hseq, htime, hpos, hcnt⟩
  case syn_resent_timeout =>
    exact TcpLayerTopRowRecovery.synResentTimeout_of_same old id rfl
        (by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx])
  case karn_unsampled =>
    exact TcpLayerTopRowRecovery.karnUnsampled_snoc (flag := flag) old.karn_unsampled id rfl rfl rfl rfl hag hlog
        (fun _ _ h0 => by cases h0)
  case rto_est_sync =>
    exact TcpLayerTopRowRecovery.rtoEst_of_same old.rto_est_sync id rfl
        (by
          rw [hag, hlog]
          have step (st : RtoState) :
              (rtoStep tcpEndpointConfig.rto inc.agreed st (entries inc.log, .received x m)).estimate =
                st.estimate := by
            unfold rtoStep
            dsimp only
            split <;> rfl
          unfold rtoAfter
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact step _)
  case last_send_sync =>
    exact TcpLayerTopRowRecovery.lastSendLe_of_same old.last_send_sync id rfl
        (by
          unfold TcpLayerTopRowRecovery.lastTextSendAt
          change ((txs inc'.proto).filter _).getLast?.map _ = ((txs inc.proto).filter _).getLast?.map _
          rw [hproto, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx])
  case deferred_origin =>
    exact fun four =>
      (old.deferred_origin four).snoc_received rfl rfl rfl rfl rfl rfl hag hlog hdef_eq
  case timer_start =>
    exact old.timer_start.of_append hag hlog (by simp [List.takeWhile, Entry.isReaction]) id
      rfl rfl rfl rfl rfl rfl (.arrival (TcpLayerTopDataArriveRfcCore.acksNew_false_of_ne_process _ _ _ hne) (by simp))
  case hold_start =>
    exact (old.hold_start.arrival hag hlog (fun echo => hne echo.1) (by simp) (by simp)).of_same id
      rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl
  case una_since_far =>
    exact old.una_since_far
  case flight_cover =>
    exact TcpLayerTopRowRecovery.flightCover_of_same old.flight_cover id rfl rfl hag
        ⟨_, hlog⟩
  case resent_sync =>
    exact old.resent_sync.received_same (es := []) id rfl rfl rfl rfl Iff.rfl hag
        (by rw [hlog, List.append_nil]) (fun _ => by rw [List.append_nil]) (by rw [List.append_nil])
        (fun _ => by rw [hsnd]) hno_ack
  case dup_idle =>
    exact fun hf hu => by
        rw [hag, hlog, dupAcks_snoc_received, hno_ack, hno_dup]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact old.dup_idle hf hu
  case fast_gate =>
    exact old.fast_gate.snoc_fst id Iff.rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hag
        hlog (TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ x m hno_ack)
        (fun _ _ h => by cases h) (fun he => by
          change established inc'.agreed (proj (entries inc'.log)) = true at he
          rw [hag, hlog, TcpLayerTopRowRecovery.proj_snoc_received,
            TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne] at he
          exact he) (fun hb => by
          change (cm.val &&& conn.COLD_LIMITED.val) ≠ 0
          rw [hlim]; exact hb)
  case spec_round =>
    exact TcpLayerTopRowRecovery.specRound_append_kept old.spec_round id rfl rfl rfl
      ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl hag hlog
      (fun he => by
        rw [hag, hproto, TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne] at he
        exact he)
      (fun hep => by
        rw [hag, hlog, TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ x m hno_ack] at hep
        exact hep)
      (by simp)
  case recover_cover =>
    exact TcpLayerTopRowRecovery.RecoverCover.of_same old.recover_cover id rfl rfl rfl hag _ hlog (by simp)
  case go_back =>
    exact TcpLayerTopRowRecovery.GoBackCover.of_same old.go_back id rfl hag _ hlog (by simp)
  case go_back_pending =>
    exact TcpLayerTopRowRecovery.GoBackPending.of_same old.go_back_pending id rfl hag _
        hlog (by simp) (by
          change ourSyns (proj (entries inc'.log)) = ourSyns (proj (entries inc.log))
          rw [hlog, TcpLayerTopRowRecovery.proj_snoc_received,
            TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx])
        (.of_received_nonProcess hag hlog keep)
  case iw_count =>
    exact TcpLayerTopRowIwCount.IwCount.of_not_est (by
      change established inc'.agreed (proj (entries inc'.log)) = false
      rw [hag, hlog, TcpLayerTopRowRecovery.proj_snoc_received,
        TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne]
      exact hnest)
  case lt_credit =>
    exact TcpLayerTopRowIwCount.LtCredit.of_not_est (by
      change established inc'.agreed (proj (entries inc'.log)) = false
      rw [hag, hlog, TcpLayerTopRowRecovery.proj_snoc_received,
        TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne]
      exact hnest)

/-- `RowReads` preserved across any non-processing arrival (`x.d.action ≠ .process`,
`crossingSynAck inc.proto x = false`) on a `SYN-RECEIVED` row. -/
theorem rowReads_synRecv_nonProc
    {row : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (eff : U64) (ak ow : Bool) (ch : conn.ChallengeLimit) (ece : Bool) (cm : U8) (invAt : U64)
    (old : RowReads deviceMtu row inc)
    (hsr : row.state = .SynReceived)
    (hle : row.now.val ≤ eff.val)
    (hne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (heard : row.agreed.ecn = .On → TcpLayerEcnRefused.refusesEcn inc.proto x = false)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m])
    (hece : ece = row.ecn.ece_owed)
    (hpeer : (peerSyn inc.proto).isSome = true)
    (ordinary : x.d.action = .replyAck → passiveSynRetry inc.agreed inc.proto x = false)
    (hak_mono : row.ack_owed = true → ak = true)
    (flagSource : row.send.max ≠ row.send.iss → x.d.action = .replyAck ∨
      ((x.d.action = .dropSilent ∨ x.d.action = .replyRst) ∧ (ak = true → row.ack_owed = true)))
    (hchal : ch = row.challenge ∨
      (ch.window_ms.val ≤ eff.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), ch.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu k) inc.agreed
            (entries inc.log ++ [.received x m]) ch.window_ms.val)) :
    RowReads deviceMtu (owing { row with now := eff } ak ow ch ece cm invAt) inc' := by
  let c' := owing { row with now := eff } ak ow ch ece cm invAt
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hlog, TcpLayerTopRowRecovery.proj_snoc_received]
  have hours : ourSyns inc'.proto = ourSyns inc.proto := by
    rw [hproto, TcpLayerTopDataRfcRx.ourSyns_snoc_received]
  have hpeers : peerSyns inc'.proto = peerSyns inc.proto := by
    rw [hproto, TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess _ _ hne hnc]
  have hpassive : passiveOpen inc'.proto = passiveOpen inc.proto := by
    rw [hproto]; unfold passiveOpen
    rw [TcpLayerTopDataArriveRfcCore.peerSyn_snoc_nonProcess _ _ hne]
  have hcas : crossingAckSeen inc'.proto = crossingAckSeen inc.proto := by
    rw [hproto, TcpLayerTopDataArriveRfcCore.crossingAckSeen_snoc_nonProcess _ _ hne]
  -- The row changes only in its clock and what it owes (`owing`); the log gains one arrival.
  refine RowReads.frame old [.ackOwed, .ecnState, .recvColdInvalidAck] (by parts_same) [.challenge, .eceOwed]
    (by xparts_same) [] RObs.kept_nil [.SynReceived] (state_mem_single hsr) ?_
  reads_rest
  case ecn_off_quiet =>
    exact ecnOffQuiet_of_same old.ecn_off_quiet rfl rfl hece
  case ecn_may_mark =>
    intro four notSynSent ready on
    rw [hproto, TcpLayerEcnRefused.ecnMayMark_snoc_kept
      (TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess _ _ hne hnc) (heard on)]
    exact old.ecn_may_mark four notSynSent ready on
  case ecn_unrefused =>
    intro _ on
    rw [hproto, TcpLayerEcnRefused.ecnRefused_snoc_kept
      (TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess _ _ hne hnc) (heard on)]
    exact old.ecn_unrefused hsr on
  case challenge_sync =>
      rw [hag, hlog]
      rcases hchal with rfl | hexact
      · exact challengeSync_of_append (row' := c') old.challenge_sync rfl hle rfl
      · intro _; exact hexact
  case probe_sync =>
    exact probeSync_of_same old.probe_sync rfl rfl rfl (by
      unfold effProbeAny
      rw [hag, hproto, TcpProtoSpec.Progress.withPrefix_append, List.any_append]
      simp)
  case crossing_taken =>
    exact crossingTaken_of_same old.crossing_taken rfl rfl (by rw [hours])
      (by rw [hpeers]; exact id)
  case first_syn_ack =>
    -- the arrival is past the peer's SYN: it owes no <SYN,ACK> the log did not, and sends none
    exact firstSynAck_of_step old.first_syn_ack rfl rfl rfl rfl rfl
      (by rw [hours])
  case crossing_awaited =>
    exact crossingAwaited_of_same old.crossing_awaited rfl rfl hpassive
      (by rw [hpeers, hcas]; exact id)
  case awaited_syns =>
    exact awaitedSyns_of_same old.awaited_syns rfl rfl hpassive (fun ⟨hp, ho⟩ =>
      ⟨by rw [hproto]; exact peerSynIrs_snoc_nonProcess inc.proto x hne hp,
       ourSynIss_of_same ho rfl rfl (by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx])⟩)
  case fin_ack_owed =>
    exact finAckOwed_of_same old.fin_ack_owed rfl rfl rfl hak_mono
  case awaited_fresh =>
    exact fun st act aw off on => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
        old.awaited_fresh st (hpassive ▸ act) aw off on
      refine ⟨h1, h2,
        fun t => by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.bytesSent_snoc_rx]; exact h3 t,
        h4, Nat.le_trans h5 hle,
        by rw [hag, hproto]; exact tsState_none_snoc_nonProcess inc.agreed inc.proto x hne hnc h6,
        by rw [hours]; exact h7⟩
  case awaited_open =>
    exact awaitedOpen_of_same old.awaited_open rfl rfl rfl rfl (fun h => by
      rw [hproto]
      apply awaitedLogOk_append [.received x] _ h
      intro y hy hp
      simp [rxs, Event.rx?] at hy
      subst y
      exact (hne hp).elim)
  case awaited_quiet =>
    exact awaitedQuiet_of_same old.awaited_quiet rfl rfl hpassive hece
      (by rw [hproto, TcpLayerTopCloseArriveOpenFinRfc.ectEver_snoc_received])
  case synack_head =>
    exact synackHead_of_synced old.synack_head rfl hag x hproto hpeer ordinary
  case synack_ack =>
    exact synAckAck_of_synced old.synack_ack rfl hag x hproto hpeer ordinary
      rfl rfl hak_mono rfl rfl (fun _ => flagSource)
  case seat_reads =>
    exact seatReads_of_append old.seat_reads rfl rfl rfl rfl rfl rfl id rfl hag _ hlog (fun _ _ _ => (TcpLayerTopRowReads.noRed_cons True.intro TcpLayerTopRowReads.noRed_nil))
  case syn_recv_lost =>
    exact synRecvLost_of_same old.syn_recv_lost rfl rfl rfl rfl rfl
      (by rw [hproto]; exact synLost_snoc_received _ _ (by rw [beq_false_of_ne hne, Bool.false_and]))
      (by rw [hours])

/-- `RowRecords` preserved across any non-processing arrival on a `SYN-RECEIVED` row. -/
theorem rowRecords_synRecv_nonProc
    {row : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (eff : U64) (ak ow : Bool) (ch : conn.ChallengeLimit) (ece : Bool) (cm : U8) (invAt : U64)
    (old : RowRecords deviceMtu (runsLaw laws) row inc)
    (hsr : row.state = .SynReceived)
    (hle : row.now.val ≤ eff.val)
    (hne : x.d.action ≠ .process)
    (keep : x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .replyRst)
    (hnc : crossingSynAck inc.proto x = false)
    (heard : row.agreed.ecn = .On → TcpLayerEcnRefused.refusesEcn inc.proto x = false)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m])
    (hece : ece = row.ecn.ece_owed)
    (hpeer : (peerSyn inc.proto).isSome = true)
    (ordinary : x.d.action = .replyAck → passiveSynRetry inc.agreed inc.proto x = false)
    (hak_mono : row.ack_owed = true → ak = true)
    (flagSource : row.send.max ≠ row.send.iss → x.d.action = .replyAck ∨
      ((x.d.action = .dropSilent ∨ x.d.action = .replyRst) ∧ (ak = true → row.ack_owed = true)))
    (hchal : ch = row.challenge ∨
      (ch.window_ms.val ≤ eff.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), ch.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu k) inc.agreed
            (entries inc.log ++ [.received x m]) ch.window_ms.val))
    (hlim : (cm.val &&& conn.COLD_LIMITED.val) = (row.cold_mask.val &&& conn.COLD_LIMITED.val))
    (hnest : established inc.agreed inc.proto = false)
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    RowRecords deviceMtu (runsLaw laws) (owing { row with now := eff } ak ow ch ece cm invAt) inc' :=
  ⟨rowRecovery_synRecv_nonProc (flag := flag) eff ak ow ch ece cm invAt old.1 hne keep hag hlog hlim hnest,
   rowReads_synRecv_nonProc eff ak ow ch ece cm invAt old.2.1 hsr hle hne hnc heard hag hlog hece hpeer ordinary hak_mono flagSource hchal,
   old.2.2.1.of_append (RowPathCong.same_state rfl) rfl rfl rfl rfl hlog
     (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact ⟨nofun, nofun⟩),
   old.2.2.2.of_same_hist id rfl (fun _ => by
     rw [hag, hlog, sackedBlocksSinceRto_snoc]
     simp [sackHistStep, beq_false_of_ne hne]) rfl (Nat.le_refl _) rfl
     (fun four hf hmax => (old.2.2.2.first_owed four hf hmax).elim
       (fun fast => absurd fast.1 (old.2.1.syn_recv_fresh hsr).not_fast) Or.inr)
     (fun four => by
       rw [hag, hlog, TcpLayerTopRowSackDup.sackDupAcks_snoc_received_not_process _ _ _ _ hne]
       exact old.2.2.2.sack_dups_le four)
     (Nat.le_refl _)⟩

theorem newRenoRecoveryEnd_snoc_sent (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) (hq : QuietRst tx) :
    newRenoRecoveryEnd a (tr ++ [.sent tx more]) = newRenoRecoveryEnd a tr := by
  unfold newRenoRecoveryEnd
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  simp [Segment.isSyn, hq.syn]

theorem deferredRtoOrigin_snoc_quiet (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) :
    deferredRtoOrigin a (tr ++ [.sent tx more]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem retransmissionTimeouts_snoc_sent (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) (hq : QuietRst tx) (y : UInt32)
    (hpos0 : earliestRtoPosition a tr = some y) :
    retransmissionTimeouts a (tr ++ [.sent tx more]) y = retransmissionTimeouts a tr y := by
  rw [retransmissionTimeouts_snoc_other a tr y (.sent tx more) (fun _ h0 => by cases h0)
    (fun _ _ h0 => by cases h0)]
  have hpos : earliestRtoPosition a (tr ++ [.sent tx more]) = some y := by
    unfold earliestRtoPosition earliestOutstanding
    rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
      TcpLayerTopHandshakeSynRecvRstObs.sndState_snoc_quiet a (proj tr) tx hq,
      deferredRtoOrigin_snoc_quiet a tr tx more]
    exact hpos0
  simp [hpos]

theorem karnUnsampled_snoc_quiet {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {tx : Tx} {more : SendMore} (old : KarnUnsampled row inc)
    (hq : QuietRst tx) (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.sent tx more])
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    KarnUnsampled row inc' :=
  TcpLayerTopRowRecovery.karnUnsampled_snoc_empty (flag := flag) old id rfl rfl rfl rfl hag hlog
    (TcpLayerTopHandshakeSynRecvRstObs.segLen_quiet tx hq)

theorem lastTextSendAt_snoc_quiet (tr : List (Entry Msg)) (tx : Tx) (more : SendMore)
    (hq : QuietRst tx) :
    lastTextSendAt (tr ++ [.sent tx more]) = lastTextSendAt tr := by
  unfold lastTextSendAt
  rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
    TcpLayerTopTimersSendRfc.txs_snoc_sent, List.filter_append]
  simp [hq.data]

end NonProcAndRstRecords

section NonProcNativeExtra

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## 2. Native challenge-window extraction on `SYN-RECEIVED` `nonProc` -/

/-- Extra native postcondition needed by `rowRecords_synRecv_nonProc`: the challenge-ACK
window/count either stays identical or stays within `challengeCountSince` after appending `.received x m`. -/
def NonProcExtra (deviceMtu : Aeneas.Std.U32) {M : Type} (c c' : conn.Conn B E) (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore) : Prop :=
  c'.challenge = c.challenge ∨
    (c'.challenge.window_ms.val ≤ c'.now.val ∧
      ∀ (rb0 : Usize) (k0 : Std.Array U8 32#usize),
        c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb0 deviceMtu k0) a
            (tr ++ [.received x m]) c'.challenge.window_ms.val)

theorem challengeAnswered_sr_rst (rb0 : Usize) (k0 : Std.Array U8 32#usize)
    {a : Agreed} {p : List Event} {x : Rx}
    (hph : phase a p = .synReceived)
    (hact : x.d.action = .replyAck)
    (hv1 : x.d.verdict ≠ .rejectSendAck) (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hrst : x.seg.header.flags.rst = true) :
    challengeAnswered (tcpLocalConfigOf rb0 deviceMtu k0) a p x = true := by
  unfold challengeAnswered tcpLocalConfigOf
  rw [hph, hact, bne_iff_ne.mpr hv1, bne_iff_ne.mpr hv2, hrst]
  rfl

theorem challengeAnswered_sr_syn (rb0 : Usize) (k0 : Std.Array U8 32#usize)
    {a : Agreed} {p : List Event} {x : Rx}
    (hph : phase a p = .synReceived) (stays : relistens a p = false)
    (hact : x.d.action = .replyAck)
    (hv1 : x.d.verdict ≠ .rejectSendAck) (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = true) :
    challengeAnswered (tcpLocalConfigOf rb0 deviceMtu k0) a p x = true := by
  unfold challengeAnswered tcpLocalConfigOf
  rw [hph, stays, hact, bne_iff_ne.mpr hv1, bne_iff_ne.mpr hv2, hrst, hsyn]
  rfl

theorem nonProcExtra_of_challenge_owe {M : Type}
    {c c1' : conn.Conn B E} {a : Agreed} {tr : List (Entry M)} {x : Rx} {m : RecvMore}
    (howe : conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1')
    (ht : x.t = c.now.val)
    (hwin0 : c.incarnation.challenge.window_ms.val ≤ c.now.val)
    (hcnt0 : ∀ (rb0 : Usize) (k0 : Std.Array U8 32#usize),
      c.incarnation.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb0 deviceMtu k0) a tr
          c.incarnation.challenge.window_ms.val)
    (hrec : TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c = true →
      ∀ (rb0 : Usize) (k0 : Std.Array U8 32#usize),
        challengeAnswered (tcpLocalConfigOf rb0 deviceMtu k0) a (proj tr) x = true) :
    let c' := if c1'.incarnation.ack_owed then { c1' with owes := true } else c1'
    NonProcExtra deviceMtu c c' a tr x m := by
  intro c'
  obtain ⟨res, hrd, _, _, _, _, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec iR iM eR eM c
  obtain rfl := ok_inj (howe.symm.trans hrd)
  have hch_eq : c'.challenge = c1'.incarnation.challenge := by
    dsimp only [c']
    split <;> rfl
  have hnow_eq : c'.now = c1'.now := by
    dsimp only [c']
    split <;> rfl
  refine Or.inr ⟨?_, fun rb0 k0 => ?_⟩
  · have hw := (TcpLayerTopCloseArriveSyncSpec.native_challenge_window_count_after
      (iR := iR) (iM := iM) (eR := eR) (eM := eM) (lcfg := tcpLocalConfigOf 0#usize deviceMtu (Array.repeat 32#usize 0#u8))
      (m := m) howe ht hwin0 (hcnt0 _ _) (fun hy => hrec hy _ _)).1
    rwa [hch_eq, hnow_eq]
  · have hc := (TcpLayerTopCloseArriveSyncSpec.native_challenge_window_count_after
      (iR := iR) (iM := iM) (eR := eR) (eM := eM) (lcfg := tcpLocalConfigOf rb0 deviceMtu k0)
      (m := m) howe ht hwin0 (hcnt0 rb0 k0) (fun hy => hrec hy rb0 k0)).2
    rwa [hch_eq]

theorem syncedAction_of_admitted {net : Network}
    {rb : Usize} {key : Std.Array U8 32#usize} {a : Agreed} {p : List Event} {x : Rx}
    (hrecv : RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p x)
    (hdisc : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = false)
    (hphase : phase a p = .synReceived) (htw : timeWait a p = false)
    (hv1 : x.d.verdict ≠ .rejectSendAck) (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hpass : x.seg.header.flags.rst = true ∨ x.d.inWindow = true) :
    SyncedActionOk (tcpLocalConfigOf rb deviceMtu key) a p x x.d.action := by
  have hgate := hrecv.2.2.2.2.2.2.2.1
  rw [hdisc] at hgate
  have hact : ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p x := hgate
  rw [TcpLayerTopHandshakeSynRecvClassifyRfc.actionOk_sr_iff rb key a p x hphase htw] at hact
  rcases hpass with hrst | hin
  · simpa [hv1, hv2, hrst, tcpLocalConfigOf] using hact
  · by_cases hrst : x.seg.header.flags.rst = true
    · simpa [hv1, hv2, hrst, tcpLocalConfigOf] using hact
    · simpa [hv1, hv2, hrst, hin] using hact

end NonProcNativeExtra

#print axioms rowRecovery_synRecv_nonProc
#print axioms rowReads_synRecv_nonProc
#print axioms rowRecords_synRecv_nonProc
end TcpLayerTopRowsInvPlusArriveSynRecv
