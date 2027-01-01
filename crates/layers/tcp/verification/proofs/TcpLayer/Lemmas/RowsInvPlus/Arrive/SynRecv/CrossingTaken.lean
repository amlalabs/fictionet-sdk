import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.QuietWaits
import TcpLayer.Lemmas.Data.EcnRefused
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
import TcpLayer.Lemmas.Flow.FlowsObs
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.AgreedSame.Event.Common
import TcpLayer.Lemmas.AgreedSame.User.Common
import TcpLayer.Lemmas.AgreedSame.User.Timers
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Data.AgreedIndep
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Agreed.CrossingStepLog
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Agreed.RecvOkCrossing
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Arm
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Arm.SynRecvCrossingProcRowOkOfArm
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Ece
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Fields.FSndSync
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Log
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Step
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FirstSynAck
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Due.Backoff
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.NonProcExtraOfSrRun
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.NonProcExtraOfUnsentRun
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.RowRecordsSynRecvNonProc
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Sent.Crossing
import TcpLayer.Lemmas.Data.General.Proc.Host.HandoffIssued
import TcpLayer.Lemmas.RowsInvPlus.Proc
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Retry
import TcpLayer.Lemmas.Cookie.Tag

/-! # The marked crossing SYN,ACK over the carried relation

RFC 9293 section 3.10.7.4 with RFC 7323 sections 2.2 and 3.2: a SYN-RECEIVED row awaiting
the crossing SYN,ACK answers it with an ACK and takes its options (`crossing_syn_ack`).

* `rowReads_crossing`: `RowReads` of the row the crossing leaves (`finalRow`) against the
  record's new last log (`crossingInc`), by the frame: the step changes the agreed options,
  what the row owes, its ECN-Echo bit, its challenge counter and the crossing marker
  (now `Settled`); the log gains one answered SYN,ACK, which joins the peer's SYNs.
* `rowRecords_crossing`: with `rowRecovery_crossing` and `pathSack_crossing`.
* `crossingTakenPlus`: `CrossingTakenPlus`, through
  `TcpLayerTopRowsInvPlusProc.arrive_process_step_records`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowReads
open TcpLayerTopAgreedSameBase (Same)
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc crossingInc_entries crossingInc_proto)
open TcpLayerTopHandshakeSynRecvCrossingRowFields (Took finalRow RowFacts)
open TcpLayerTopHandshakeSynRecvCrossingArm (crossingDecision)
open TcpLayerTopRowsInvPlusArriveSynRecv (TakenArriveOblPlus)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecvCrossingTaken

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## Spec facts of the crossing log -/

/-- The challenge count does not read the agreed options (`challengeAnswered` reads the phase,
which does not, `phase_agreed_indep`). -/
theorem challengeCountSince_agreed {M : Type} (lcfg : LocalConfig) (a a' : Agreed)
    (tr : List (Entry M)) (w : Nat) :
    TcpLayerTopDataRfcRx.challengeCountSince lcfg a tr w =
      TcpLayerTopDataRfcRx.challengeCountSince lcfg a' tr w := by
  unfold TcpLayerTopDataRfcRx.challengeCountSince challengeAnswered relistens
  simp only [TcpLayerTopDataAgreedIndep.phase_agreed_indep a a']

/-- An effective zero-window probe is read alike under two `Agreed`s that read the log alike. -/
theorem effProbeSent_agreed_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    TcpLayerTopDataGeneralGoProcAlive.effProbeSent a p = TcpLayerTopDataGeneralGoProcAlive.effProbeSent a' p := by
  apply TcpLayerTopDataGeneralGoProcAlive.effProbeSent_congr
  rintro ⟨q, e⟩ hm
  obtain ⟨h1, h2⟩ := TcpLayerTopAgreedSameUserCommon.same_mem_withPrefix h hm
  refine ⟨?_, TcpLayerTopAgreedSameUserTimers.opensWindow_same a a' h2⟩
  cases e <;> simp only [TcpLayerTopDataGeneralGoProcAlive.isEffProbeEv,
    TcpLayerTopAgreedSameUserCommon.effectiveProbe_same a a' h1]

/-- RFC 3168 section 6.1.1: an ECN-setup crossing SYN,ACK keeps ECN marking allowed (it joins
the peer's SYNs, `peerSyns_snoc_crossing`, and is no non-ECN-setup SYN). -/
theorem ecnMayMark_snoc_crossing_fwd (p : List Event) (x : Rx) (hne : x.d.action ≠ .process)
    (hc : crossingSynAck p x = true) (hsa : x.seg.isSynAck = true)
    (hn : x.seg.isNonEcnSetup = false) (h : ecnMayMark p = true) :
    ecnMayMark (p ++ [.received x]) = true := by
  have peers := TcpLayerTopHandshakeSynRecvCrossingRowLog.peerSyns_snoc_crossing p x hne hc hsa
  have ack : x.seg.header.flags.ack = true := (Bool.and_eq_true_iff.mp hsa).2
  unfold ecnMayMark at h ⊢
  rw [TcpLayerEcnRefused.ecnRefused_snoc_peerSyn peers (TcpLayerEcnRefused.refusesEcn_of_ack ack), peers,
    TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]
  simp only [List.any_append, List.any_cons, List.any_nil, hn, Bool.or_false]
  revert h
  cases (txs p).any (·.seg.isEcnSetup) <;> cases (peerSyns p).any (·.isEcnSetup) <;>
    cases (txs p).any (·.seg.isNonEcnSetup) <;> cases ecnRefused p <;>
    simp

/-! ## The row records across the crossing -/

section Records

variable {Bf Rn : Type}

/-- **`RowReads` across the crossing SYN,ACK** (see the module comment). `hchal`: the run's
challenge counter is the row's, or within the window of the record's log with the arrival. -/
theorem rowReads_crossing
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed} {x : Rx} {m : RecvMore}
    {eff : U64} {k : Took}
    (old : RowReads deviceMtu row inc) (RF : RowFacts lwB row x eff k)
    (hsame : Same inc.agreed a' inc.proto)
    (hne : x.d.action ≠ .process) (hreply : x.d.action = .replyAck)
    (hc : crossingSynAck inc.proto x = true)
    (hsa : x.seg.isSynAck = true) (hpeer : (peerSyn inc.proto).isSome = true)
    (hchal : k.ch = row.challenge ∨
      (k.ch.window_ms.val ≤ eff.val ∧
        ∀ (rb : Usize) (key : Std.Array U8 32#usize), k.ch.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu key) inc.agreed
            (entries inc.log ++ [.received x m]) k.ch.window_ms.val)) :
    RowReads deviceMtu (finalRow row eff k) (crossingInc inc a' x m) := by
  have hsr : row.state = .SynReceived := RF.state
  have hle : row.now.val ≤ eff.val := RF.now
  have hsent : row.send.iss.val < row.send.max.val := RF.sent
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hproto : (crossingInc inc a' x m).proto = inc.proto ++ [.received x] :=
    crossingInc_proto inc a' x m
  have hours : ourSyns (inc.proto ++ [.received x]) = ourSyns inc.proto :=
    TcpLayerTopDataRfcRx.ourSyns_snoc_received _ _
  have hpeers := TcpLayerTopHandshakeSynRecvCrossingRowLog.peerSyns_snoc_crossing inc.proto x hne hc hsa
  have notRetry (a : Agreed) : passiveSynRetry a inc.proto x = false := by
    have ackSet : x.seg.header.flags.ack = true := by
      have both := hsa
      simp only [Segment.isSynAck, Bool.and_eq_true] at both
      exact both.2
    simp [passiveSynRetry, ackSet]
  obtain ⟨ch, mask, ts, sm, ss, rsh, st, sc, cmss, ccwnd, kact, tsat, ecn, ece⟩ := k
  have hk : st = row.agreed.stamps ∧ ts = row.incarnation.ts_recent ∧
      tsat = row.recv_cold.ts_recent_at ∧ kact = row.karn.active ∧
      sm = row.agreed.send_mss ∧ cmss = row.congestion.mss := RF.ts_keep
  have hcw : ccwnd = row.congestion.cwnd := RF.cwnd_keep
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hk
  subst hcw
  refine RowReads.frame old [.agreed, .ackOwed, .ecnState, .crossing, .recvColdInvalidAck] (by parts_same)
    [.challenge, .eceOwed] (by xparts_same) [] RObs.kept_nil [.SynReceived]
    (state_mem_single hsr) ?_
  reads_rest
  case ecn_off_quiet =>
    intro _ off
    change ecn = .Off at off
    change ece = false
    cases hn : x.seg.isNonEcnSetup
    · have e1 : ecn = row.agreed.ecn ∧ ece = row.ecn.ece_owed := RF.ecn_keep hn
      rw [e1.2]
      rw [e1.1] at off
      exact old.ecn_off_quiet hft off
    · exact (RF.ecn_off hn).2
  case ecn_may_mark =>
    intro _ _ ready on
    change ecn = .On at on
    rw [hproto]
    cases hn : x.seg.isNonEcnSetup
    · have e1 : ecn = row.agreed.ecn := (RF.ecn_keep hn).1
      rw [e1] at on
      exact ecnMayMark_snoc_crossing_fwd inc.proto x hne hc hsa hn
        (old.ecn_may_mark hft (by rw [hsr]; intro e; cases e) ready on)
    · have e1 : ecn = .Off := (RF.ecn_off hn).1
      rw [e1] at on
      cases on
  case ecn_unrefused =>
    intro _ on
    change ecn = .On at on
    rw [hproto]
    cases hn : x.seg.isNonEcnSetup
    · have e1 : ecn = row.agreed.ecn := (RF.ecn_keep hn).1
      rw [e1] at on
      rw [TcpLayerEcnRefused.ecnRefused_snoc_peerSyn hpeers
        (TcpLayerEcnRefused.refusesEcn_of_ack (Bool.and_eq_true_iff.mp hsa).2), hn,
        old.ecn_unrefused hsr on]
      rfl
    · have e1 : ecn = .Off := (RF.ecn_off hn).1
      rw [e1] at on
      cases on
  case challenge_sync =>
    intro _
    change ch.window_ms.val ≤ eff.val ∧ ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      ch.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu key) a'
        (entries (crossingInc inc a' x m).log) ch.window_ms.val
    rw [crossingInc_entries]
    rcases hchal with e | ⟨hw, hcnt⟩
    · change ch = row.challenge at e
      subst e
      obtain ⟨hw, hcnt⟩ := old.challenge_sync hft
      refine ⟨Nat.le_trans hw hle, fun rb key => ?_⟩
      rw [← challengeCountSince_agreed _ inc.agreed a']
      exact Nat.le_trans (hcnt rb key)
        (TcpLayerTopDataRfcRx.challengeCountSince_le_append _ _ _ _ _)
    · refine ⟨hw, fun rb key => ?_⟩
      rw [← challengeCountSince_agreed _ inc.agreed a']
      exact hcnt rb key
  case probe_sync =>
    exact probeSync_of_same old.probe_sync rfl rfl rfl (by
      show TcpLayerTopDataGeneralGoProcAlive.effProbeSent a' (crossingInc inc a' x m).proto = TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto
      rw [hproto, TcpLayerTopRowReads.effProbeSent_snoc_received_quiet a' _ x (by simp [hne]),
        effProbeSent_agreed_same inc.agreed a' hsame])
  case crossing_taken =>
    intro _ _ _
    show (peerSyns (crossingInc inc a' x m).proto).any (·.isSynAck) = true
    rw [hproto, hpeers, List.any_append]
    simp [hsa]
  case crossing_awaited =>
    intro _ _ aw
    cases aw
  case unsent_crossing =>
    intro _ _ aw
    cases aw
  case awaited_syns =>
    intro _ _ aw
    cases aw
  case reopened_settled =>
    intro _ _ aw
    cases aw
  case fin_ack_owed =>
    intro _ _ _ _
    rfl
  case awaited_fresh =>
    intro _ _ aw
    cases aw
  case awaited_open =>
    intro _ aw
    cases aw
  case awaited_quiet =>
    intro _
    refine ⟨?_, fun _ aw => nomatch aw⟩
    rw [hproto, TcpLayerTopCloseArriveOpenFinRfc.ectEver_snoc_received]
    exact (old.awaited_quiet hsr).1
  case synack_head =>
    intro four ntw
    show TcpLayerTopRowSynUnacked.SynAckHeadLog a' (crossingInc inc a' x m).proto
    rw [hproto]
    have oldHead : TcpLayerTopRowSynUnacked.SynAckHeadLog inc.agreed inc.proto :=
      old.synack_head four ntw
    have same := TcpLayerTopAgreedSameEventCommon.owedReplies_agreed inc.agreed a' hsame
    have carried : TcpLayerTopRowSynUnacked.SynAckHeadLog a' inc.proto :=
      ⟨fun member => oldHead.before_fin (by rw [same]; exact member),
        fun prior member => by
          have first := oldHead.first_order prior (by rw [same]; exact member)
          rw [same] at first
          exact first⟩
    exact TcpLayerTopRowSynUnacked.head_snoc_received_synced hpeer (fun _ => notRetry a') carried
  case shift_off =>
    intro four ns off
    change sc = .Off at off
    change ss.val = 0
    have e1 : sc = row.agreed.scaling ∧ ss = row.agreed.send_shift ∧
        rsh = row.agreed.receive_shift := RF.ws_keep
    rw [e1.2.1]
    rw [e1.1] at off
    exact old.shift_off four ns off
  case synack_ack =>
    intro _ _
    refine ⟨fun _ _ => Or.inr rfl, fun _ _ _ _ => ⟨x.d.rcvNxt, ?_⟩⟩
    show Reply.ack x.d.rcvNxt ∈ owedReplies a' (crossingInc inc a' x m).proto
    rw [hproto, ResetProgress.owedReplies_append]
    simp [Replies.owedStep_replyAck _ hreply, notRetry a']
  case first_syn_ack =>
    -- the crossing SYN,ACK follows the peer's SYN: no <SYN,ACK> owed that was not, and none sent
    exact TcpLayerTopRowReads.firstSynAck_of_step old.first_syn_ack rfl rfl rfl rfl rfl
      (by rw [hproto, hours])
  case isn_chosen =>
    exact .of_sent fun he => by
      have e := congrArg UScalar.val he
      change row.send.max.val = row.send.iss.val at e
      omega
  case seat_reads =>
    intro _ hmax
    exfalso
    have e := congrArg UScalar.val hmax
    change row.send.max.val = row.send.iss.val at e
    omega
  case syn_recv_fresh =>
    exact synRecvFresh_of_same old.syn_recv_fresh rfl rfl rfl rfl rfl rfl rfl id
  case syn_recv_lost =>
    exact synRecvLost_of_same old.syn_recv_lost rfl rfl rfl rfl rfl
      (by rw [hproto]; exact synLost_snoc_received _ _ (by rw [beq_false_of_ne hne, Bool.false_and]))
      (by rw [hproto, hours])
  case fast_recover_lt_ru =>
    intro four on fast
    change ecn = .On at on
    cases hn : x.seg.isNonEcnSetup
    · have e1 : ecn = row.agreed.ecn := (RF.ecn_keep hn).1
      rw [e1] at on
      exact old.fast_recover_lt_ru four on fast
    · have e1 : ecn = .Off := (RF.ecn_off hn).1
      rw [e1] at on
      cases on

/-- **`RowRecords` across the crossing SYN,ACK.** -/
theorem rowRecords_crossing
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed} {x : Rx} {m : RecvMore}
    {eff : U64} {k : Took}
    (old : RowRecords deviceMtu lwE row inc) (RF : RowFacts lwB row x eff k)
    (hsame : Same inc.agreed a' inc.proto)
    (hne : x.d.action ≠ .process) (hreply : x.d.action = .replyAck)
    (hc : crossingSynAck inc.proto x = true)
    (hsa : x.seg.isSynAck = true) (hpeer : (peerSyn inc.proto).isSome = true)
    (hchal : k.ch = row.challenge ∨
      (k.ch.window_ms.val ≤ eff.val ∧
        ∀ (rb : Usize) (key : Std.Array U8 32#usize), k.ch.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu key) inc.agreed
            (entries inc.log ++ [.received x m]) k.ch.window_ms.val))
    (hnest : established inc.agreed inc.proto = false) :
    RowRecords deviceMtu lwE (finalRow row eff k) (crossingInc inc a' x m) := by
  obtain ⟨recovery, reads, path, sack⟩ := old
  obtain ⟨path', sack'⟩ :=
    TcpLayerTopRowsInvPlusArriveSynRecvSentCrossing.pathSack_crossing (m := m) path sack hsame hne RF
      (reads.syn_recv_fresh RF.state).not_fast
  exact ⟨TcpLayerTopRowsInvPlusArriveSynRecvSentCrossing.rowRecovery_crossing recovery hsame hne hreply RF
    (reads.syn_recv_fresh RF.state).not_fast hnest,
    rowReads_crossing reads RF hsame hne hreply hc hsa hpeer hchal, path', sack'⟩

end Records

/-! ## The carried arm -/

/-- **The marked crossing SYN,ACK over the carried relation** (see the module comment). -/
theorem crossingTakenPlus : (TcpLayerTopRowsInvPlusArriveSynRecvDueBackoff.CrossingTakenPlus cookieKey deviceMtu) := by
  unfold TcpLayerTopRowsInvPlusArriveSynRecvDueBackoff.CrossingTakenPlus
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn decoded
    seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c1 c' sack sack_len ce'
    F H hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hreads haddr hnet_of hbytes hsyns hce hce_eq hunicast
    hack_hdr hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env hseg hrep hopen hce' hgen
    crossing hfin hchallenge
  have hRel := H.toRel
  have hRows := hRowsPlus.rows
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hreply := crossing.reply_none
  subst hreply
  have heff_far : eff.val < seq.FAR.val := by
    have := TcpLayerStepClock.callTime_lt_far now
    have := hRel.clock_inv.clock_lt_far
    rw [F.eff_eq]; omega
  -- the record's log and the agreed options after the crossing
  obtain ⟨aw, hshift⟩ := TcpLayerTopHandshakeSynRecvCrossingStep.awaitedLog_of_reads hm hreads hsr
    crossing.awaited env.phase
  obtain ⟨hcross, hsame, hlog⟩ :=
    TcpLayerTopHandshakeSynRecvCrossingAgreed.crossing_step_log F hRel hR hRows hslot hsr hcs_nm hm
      hunicast hloc_eq hret hbelow_eq hnet_pair env hseg crossing hfin aw hshift heff_far
  have hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none := by
    obtain ⟨_, _, _, traceOld⟩ := (hR.1 _ hm.in_names).2.2.2.2.2.2.2.2 inc (by rw [hcs_nm]; simp)
    exact TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
      traceOld.congestion_records
      (TcpLayerTopHandshakeSynRecvCrossingRowStep.established_false_of_sr env.phase)
  have hok := TcpLayerTopHandshakeSynRecvCrossingRowArm.synRecvCrossing_procRowOk_of_arm
    (hnoCong := hnoCong) (a' := TcpLayerTopHandshakeSynRecvCrossingAgreed.crossingAgreed inc.agreed c') F hRel hRows
    hNB hDue hslot hsr hcs_nm hm env hseg hgen crossing hfin rfl rfl rfl rfl env.paws hsame hcross
    aw.active hreads.awaited_quiet
  obtain ⟨hsa, -⟩ := TcpLayerTopHandshakeSynRecvCrossingRowStep.crossing_spec_facts hcross
  -- the run's challenge counter (`nonProcExtra_of_sr_run`, marked branch)
  have hle : row.now.val ≤ eff.val := by
    have := hRel.clock_inv.row_now_le at_ row hslot
    rw [F.eff_eq]; omega
  obtain ⟨hwin, hcnt⟩ := hreads.challenge_sync hft
  have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
    (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot) hle
  have wf0 := timedSlot
  have sendRing := wf0.send_wf (LetGo.not_of_state hsr)
  have board := wf0.sack_board
  have hConnected := wf0.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rttConfig, rtt, _, _, _, _, _, _, _,
    congestion, _⟩ := hConnected (by show HasFourTuple row.state; exact hft)
  have hsent : row.send.iss.val < row.send.max.val := by
    obtain ⟨ack, -, hlt, hle'⟩ := crossing.covers
    have h1 : row.send.iss.val < ack.val := hlt
    have h2 : ack.val ≤ row.send.max.val := hle'
    omega
  have hdisc : (discardsSyn (arrOf srcA dstA segIn seg).arrival ||
      ((arrOf srcA dstA segIn seg).arrival.segment.header.flags.syn &&
        (netSwap (netOf net)).localGroup)) = false := by
    rw [F.disc, Bool.false_or]
    have localUnicast := (Bool.or_eq_false_iff.mp hunicast).2
    rw [localUnicast, Bool.and_false]
  have hextra := TcpLayerTopRowsInvPlusArriveSynRecv.nonProcExtra_of_sr_run
    (net := netSwap (netOf net)) (rb := config.receive_bytes (slotRecordId at_ row)) (key := key) (tr := entries inc.log)
    (act := .replyAck) (throttled := false) (bts := segIn.bytes)
    segIn.ip env sendRing wf0.planning board congestion rttConfig rtt hseg rfl hsent (Nat.le_trans hwin hle) hcnt
    hgen (Or.inr rfl) hdisc (fun e => by cases e)
    (congrArg (·.state) crossing.row.eq) (fun e => by cases e)
  have hn1 : c1.now = eff := congrArg (·.now) crossing.row.eq
  obtain ⟨k, rfl, RF, -, -, hkch⟩ := TcpLayerTopHandshakeSynRecvCrossingRowStep.finalRow_of
    (bufLaw laws) (bytes := segIn.bytes) (queued := rs.queued)
    crossing (TcpLayerTopHandshakeSynRecvCrossingRowEce.crossing_ece_kept (c := { row with now := eff }) env
      aw.active hseg hsa F.text_limit crossing hgen) hfin hseg hle heff_far hsr env.una_iss hsa
  have hpeer : (peerSyn inc.proto).isSome = true :=
    TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase
  have hchal : k.ch = row.challenge ∨
      (k.ch.window_ms.val ≤ eff.val ∧
        ∀ (rb : Usize) (key : Std.Array U8 32#usize), k.ch.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu key) inc.agreed
            (entries inc.log ++
              [.received (crossingDecision { row with now := eff } eff.val segIn.bytes
                (arrOf srcA dstA segIn seg).arrival rs.queued) segIn.ip]) k.ch.window_ms.val) := by
    rw [hkch]
    rcases hextra with e | ⟨hw, hc⟩
    · exact Or.inl e
    · refine Or.inr ⟨by rw [hn1] at hw; exact hw, fun rb key => ?_⟩
      refine Nat.le_trans (hc rb key) (Nat.le_of_eq ?_)
      rw [TcpLayerTopDataRfcRx.challengeCountSince_snoc, TcpLayerTopDataRfcRx.challengeCountSince_snoc]
      rfl
  have hrecords : RowRecords deviceMtu (runsLaw laws) row inc →
      RowRecords deviceMtu (runsLaw laws) (finalRow row eff k)
        (crossingInc inc (TcpLayerTopHandshakeSynRecvCrossingAgreed.crossingAgreed inc.agreed (finalRow row eff k))
          (crossingDecision { row with now := eff } eff.val segIn.bytes
            (arrOf srcA dstA segIn seg).arrival rs.queued) segIn.ip) :=
    fun old => rowRecords_crossing (m := segIn.ip) old RF hsame
    (by show RxAction.replyAck ≠ .process; decide) rfl hcross hsa hpeer hchal
    (TcpLayerTopHandshakeSynRecvCrossingRowStep.established_false_of_sr env.phase)
  -- the host step, carried
  obtain ⟨hgen', hends', hst', hnow', hrep', hretr', -, hdef', -, -, -⟩ :=
    TcpLayerTopHandshakeSynRecvCrossingArm.crossing_final_frame crossing.row hfin
  have hst'' : (finalRow row eff k).state = .SynReceived := by rw [hst']; exact hsr
  obtain ⟨sfT, htk, hobsT⟩ := TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_take_none F hsr wr hrw hnot hopen
  have harr := htake_arr _ _ htk
  obtain ⟨hxt, hb, -, -, -, -⟩ :=
    TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F hR hRows
      hft hm hloc_eq hret hbelow_eq hnet_pair .replyAck false rs.queued none
  have hrepEq : (finalRow row eff k).reports.pending = row.reports.pending := by rw [hrep']
  obtain ⟨hR1, hAt, hOT, hstepRec⟩ :=
    TcpLayerTopRowsInvPlusProc.arrive_process_step_records (rest := []) (urg := none) (hs'_gen := F.generation)
      (hs'_ck := F.cookies2) (hs'_dev := F.device_mtu2)
      (handoffIssued := Or.inr fun _ => TcpLayerTopDataGeneralProcHost.iss_issued_of_sent hm hft hsent)
      (pawsKept := hok.paws (by rw [hst'']; trivial) (by rw [hst'']; nofun))
      (agreedKept := fun _ => hsame)
      (takesFirst := fun none_ => by
        have seen := TcpLayerTopDataGeneralGo.peerSyn_of_row hft (by rw [hsr]; nofun) hm
        rw [none_] at seen; cases seen)
      (step := ((by unfold finalRow; timer_row : TcpEffect.TimerKept (finalRow row eff k)
        { row with now := eff, incarnation.cold_mask := k.mask }).trans
          (TcpEffect.cold_mask_timer { row with now := eff } k.mask RF.deferred)).toStep)
      (refused := fun _ other => absurd hst'' other)
      (burst := ⟨[], crossingInc_entries _ _ _ _, fun _ h0 => nomatch h0⟩)
      (closing := fun _ => TcpLayerTopInv.TwLive.of_ne (by rw [hst'']; intro h0; cases h0))
      (cs' := Function.update cs (slotRecordId at_ row)
        (init ++ [crossingInc inc (TcpLayerTopHandshakeSynRecvCrossingAgreed.crossingAgreed inc.agreed (finalRow row eff k))
          (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
            rs.queued) segIn.ip]))
      (inc' := crossingInc inc
        (TcpLayerTopHandshakeSynRecvCrossingAgreed.crossingAgreed inc.agreed (finalRow row eff k))
        (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          rs.queued) segIn.ip)
      (x := crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        rs.queued)
      (m := segIn.ip)
      (s' := { ({ s2 with rows := back2 (some (TcpEffect.waitedRow (finalRow row eff k))) } : Tcp M Bf Rn Rw Ow) with
        reports_owed := (finalRow row eff k).reports.pending || s2.reports_owed })
      hRel hR hRows hNB hDue hslot hft hcs_nm hm hxt hb
      (fun _ h0 => by cases h0) (fun _ _ h0 => by cases h0) (fun _ h0 => by cases h0)
      (by simp) (fun n hn => by simp [Function.update, hn]) hlog.reads rfl hlog.syns hlog.acks
      (by show s2.clock.val = max (callTime now) s.clock.val; rw [F.clock2]; exact F.eff_eq)
      F.owed F.owed_start F.owed_len F.key_eq F.turn
      (by
        show ((finalRow row eff k).reports.pending || s2.reports_owed) =
          (s.reports_owed || row.reports.pending || (finalRow row eff k).reports.pending)
        rw [F.reports_owed, hrepEq]
        cases row.reports.pending <;> cases s.reports_owed <;> rfl)
      F.advice_owed F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) (F.back_at _)
      hgen' hends' (by rw [hst'']; intro h0; cases h0) (by rw [hst'']; intro h0; cases h0)
      (by
        show (finalRow row eff k).now.val = s2.clock.val
        rw [hnow', F.clock2])
      hdef'
      (fun _ => ⟨hrepEq, by unfold rowPendingReports; rw [hrep']⟩)
      (fun _ h0 => by cases h0)
      (by rw [hretr'])
      hok (fun old => ⟨hrecords old, .of_state (by rw [hst'']; exact conn.State.noConfusion)⟩)
      (TcpLayerTopHandshakeSynRecvCrossingRetry.crossing_retry (hRows.slot_wf at_ row hslot).flight
        hft env.una_iss (hreads.synrecv_max hsr) env.fin
        (by show RxAction.replyAck ≠ .process; decide))
  exact ⟨_, _, harr, (TcpLayerFlow.tcpTopInvPlus_of_flowsObs hobsT (TcpTopInvPlus.of_step hR1 hstepRec hRowsPlus.2)), hAt, hOT,
    TcpLayerTopRowsInvPlusArriveSynRecv.clears_waits_of_write hslot
      ((hobsT.2.2 at_).trans (F.back_at _)) (fun j ne => (hobsT.2.2 j).trans (F.back_other _ j ne))
      (TcpLayerTopRowsInvPlusArriveSynRecv.waitedRow_marker (fun _ => rfl))⟩

end TcpLayerTopRowsInvPlusArriveSynRecvCrossingTaken

#print axioms TcpLayerTopRowsInvPlusArriveSynRecvCrossingTaken.rowRecords_crossing
#print axioms TcpLayerTopRowsInvPlusArriveSynRecvCrossingTaken.crossingTakenPlus
