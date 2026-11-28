import TcpLayerTopHandshakeSynSentConnRstRow
import TcpLayerTopRowsInvPlusFolds
import TcpLayerTopRowsInvPlusProc
import TcpLayerTopRowsInvPlusClose
import TcpLayerTopHandshakeSynRecvDuePlus
import TcpLayerTopHandshakeSynRecvUnsentRoute
import TcpLayerTopHandshakeSynRecvKeepsAwaited
import TcpLayerTopHandshakeSynRecvCrossingStep
import TcpLayerTopHandshakeSynRecvGoSyn
import TcpLayerTopHandshakeSynRecvGoCong

/-! # Matched `SYN-RECEIVED` Transport Arrival Over `TcpTopInvPlus`

Proves the carried (`TcpTopInvPlus` / `TakenArriveOblPlus` / `ArriveOblPlus`) building blocks
for matched `SYN-RECEIVED` transport arrivals:

1. `RowRecords` preservation across non-processing `SYN-RECEIVED` arrivals (`nonProc`)
   and `<RST>` replies (`replyRst`, `replyRst0`), unconditionally.
2. Native challenge-window and ECN-Echo extraction on `SYN-RECEIVED` `nonProc`
   outcomes (both sent and unsent), unconditionally.
3. Carried (`TcpTopInvPlus` / `TakenArriveOblPlus` / `ArriveOblPlus`) step lemmas for
   `SYN-RECEIVED` arrival sub-arms:
   * passive return to `LISTEN` or conflicting close (`close_step_plus`, `endNext_step_plus`),
   * reopened return to saved `TIME-WAIT` (`endNext_step_plus`),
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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps TcpLayerTopRowsInvPlusArrive
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopHandshakeArriveBase TcpLayerTopHandshakeSynRecvFront
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopHandshakeSynRecvClassifyEnv TcpLayerTopHandshakeSynRecvClassify
open TcpLayerTopHandshakeSynRecvUnsentRfc TcpLayerTopHandshakeSynRecvUnsentEnv
open TcpLayerTopHandshakeSynRecvUnsentClassify TcpLayerTopHandshakeSynRecvUnsentArms
open TcpLayerTopHandshakeSynRecvArmOtherRx TcpLayerTopHandshakeSynRecvArmRstItem
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx rstTx)
open TcpLayerTopHandshakeSynRecvRstObs (QuietRst quietRst_rstTx rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerTopHandshakeSynRecvEndNextResumed (SavedTw savedTw_of_rowsInv restoredRow)
open TcpLayerTopHandshakeSynRecvResumed (resumedNext)
open TcpLayerTopHandshakeConnRstStep (rstInc)
open TcpLayerTopTimersChosen (effNow)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveSynRecv

open TcpLayerArrive (ok_inj bind_ok_inv)

/-! ## 1. `RowRecords` across `SYN-RECEIVED` non-processing arrivals and `<RST>` replies -/

section NonProcAndRstRecords

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem established_false_of_synReceived (a : Agreed) (p : List Event)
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

private theorem tsState_none_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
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

private theorem peerSynIrs_snoc_nonProcess {row : conn.Conn Bf Rn} (p : List Event) (x : Rx)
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
    (eff : U64) (ak ow : Bool) (ch : conn.ChallengeLimit) (ece : Bool) (cm : U8)
    (old : RowRecovery row inc)
    (hne : x.d.action ≠ .process)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m]) :
    RowRecovery (owing { row with now := eff } ak ow ch ece cm) inc' := by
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
  refine
    { newreno_sync := fun hf hsyn => by
        rw [hag, hlog, TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_received, hno_ack, hno_dup]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and]
        exact old.newreno_sync hf hsyn
      limited_sync := fun hf hest hep hdup => by
        change established inc'.agreed (proj (entries inc'.log)) = true at hest
        rw [hag, hlog, TcpLayerTopRowRecovery.proj_snoc_received,
          TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne] at hest
        rw [hag, hlog, TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ x m hno_ack] at hep
        rw [hag, hlog, dupAcks_snoc_received, hno_ack, hno_dup] at hdup
        simp only [Bool.false_eq_true, ↓reduceIte] at hdup
        rw [hag, hlog, limitedSent_snoc_received_old _ _ x m hno_ack]
        exact old.limited_sync hf hest hep hdup
      retrans_origin_sync := fun hf hflt => by
        obtain ⟨hp, hs, hc⟩ := old.retrans_origin_sync hf hflt
        simp only [owing]
        rw [hag, hlog, hpos_eq, hord_eq _ hp, hcnt_eq _ hp]
        exact ⟨hp, hs, hc⟩
      rto_sync := fun hf hsyn rp hrp => by
        rw [hag, hlog, TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_received, hno_ack] at hrp
        cases hr0 : rtoRecoveryPoint inc.agreed (entries inc.log) with
        | none => rw [hr0] at hrp; cases hrp
        | some r0 =>
          rw [hr0] at hrp
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrp
          exact old.rto_sync hf hsyn rp (hr0.trans hrp)
      handoff_sync := fun hf hidle => by
        obtain ⟨hd, hn⟩ := old.handoff_sync hf hidle
        refine ⟨fun held => ?_, fun hnone => by rw [hag, hlog, hdef_eq]; exact hn hnone⟩
        obtain ⟨o, ho, hseq, htime, hpos, hcnt⟩ := hd held
        simp only [owing]
        rw [hag, hlog, hdef_eq, hpos_eq, hcnt_eq _ hpos]
        exact ⟨o, ho, hseq, htime, hpos, hcnt⟩
      syn_resent_timeout := TcpLayerTopRowRecovery.synResentTimeout_of_same old id rfl
        (by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx])
      karn_before := TcpLayerTopRowRecovery.karnBefore_snoc old.karn_before id rfl rfl rfl rfl hag hlog
        (fun _ _ h0 => by cases h0)
      rto_est_sync := TcpLayerTopRowRecovery.rtoEst_of_same old.rto_est_sync id rfl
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
      last_send_sync := TcpLayerTopRowRecovery.lastSendLe_of_same old.last_send_sync id rfl
        (by
          unfold TcpLayerTopRowRecovery.lastTextSendAt
          change ((txs inc'.proto).filter _).getLast?.map _ = ((txs inc.proto).filter _).getLast?.map _
          rw [hproto, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx])
      karn_after := karnAfter_snoc old.karn_after id rfl rfl rfl rfl hag hlog
        (fun _ _ h => by cases h) }

/-- `RowReads` preserved across any non-processing arrival (`x.d.action ≠ .process`,
`crossingSynAck inc.proto x = false`) on a `SYN-RECEIVED` row. -/
theorem rowReads_synRecv_nonProc
    {row : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (eff : U64) (ak ow : Bool) (ch : conn.ChallengeLimit) (ece : Bool) (cm : U8)
    (old : RowReads row inc)
    (hsr : row.state = .SynReceived)
    (hle : row.now.val ≤ eff.val)
    (hne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m])
    (hece : ece = row.ecn.ece_owed)
    (hpeer : (peerSyn inc.proto).isSome = true)
    (hak_mono : row.ack_owed = true → ak = true)
    (hchal : ch = row.challenge ∨
      (ch.window_ms.val ≤ eff.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), ch.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc.agreed
            (entries inc.log ++ [.received x m]) ch.window_ms.val)) :
    RowReads (owing { row with now := eff } ak ow ch ece cm) inc' := by
  let c' := owing { row with now := eff } ak ow ch ece cm
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hlog, TcpLayerTopRowRecovery.proj_snoc_received]
  have hours : ourSyns inc'.proto = ourSyns inc.proto := by
    rw [hproto, TcpLayerTopDataRfcRx.ourSyns_snoc_received]
  have hpeers : peerSyns inc'.proto = peerSyns inc.proto := by
    rw [hproto, TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess _ _ hne hnc]
  have hpassive : passiveOpen inc'.proto = passiveOpen inc.proto := by
    unfold passiveOpen; rw [hours]
  have hcas : crossingAckSeen inc'.proto = crossingAckSeen inc.proto := by
    rw [hproto, TcpLayerTopDataArriveRfcCore.crossingAckSeen_snoc_nonProcess _ _ hne]
  refine
    { ka_off_probes := kaOffProbes_of_same old.ka_off_probes rfl rfl rfl
      tw_probes_zero := twProbesZero_of_same old.tw_probes_zero rfl rfl
      ecn_off_quiet := ecnOffQuiet_of_same old.ecn_off_quiet rfl rfl hece
      ecn_may_mark := ecnMayMark_of_mono old.ecn_may_mark rfl rfl (fun hm => by
        rw [hproto]
        unfold ecnMayMark
        rw [TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx,
          TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess _ _ hne hnc]
        exact hm)
      tw_no_handoff := twNoHandoff_of_same old.tw_no_handoff rfl rfl
      challenge_sync := by
        rw [hag, hlog]
        rcases hchal with rfl | hexact
        · exact challengeSync_of_append (row' := c') old.challenge_sync rfl hle rfl
        · intro _; exact hexact
      syn_sent := synSent_of_not_synSent (by change row.state ≠ .SynSent; rw [hsr]; exact conn.State.noConfusion)
      probe_sync := probeSync_of_same old.probe_sync rfl rfl rfl (by
        unfold effProbeAny
        rw [hag, hproto, TcpProtoSpec.Progress.withPrefix_append, List.any_append]
        simp)
      crossing_taken := crossingTaken_of_same old.crossing_taken rfl rfl hpassive (by rw [hpeers]; exact id)
      crossing_awaited := crossingAwaited_of_same old.crossing_awaited rfl rfl hpassive
        (by rw [hpeers, hcas]; exact id)
      unsent_wnd := unsentWnd_of_same old.unsent_wnd rfl rfl rfl rfl
      unsent_crossing := unsentCrossing_of_same old.unsent_crossing rfl rfl rfl
      awaited_syns := awaitedSyns_of_same old.awaited_syns rfl rfl hpassive (fun ⟨hp, ho⟩ =>
        ⟨by rw [hproto]; exact peerSynIrs_snoc_nonProcess inc.proto x hne hp,
         ourSynIss_of_same ho rfl rfl (by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx])⟩)
      reopened_settled := reopenedSettled_of_same old.reopened_settled rfl rfl rfl
      fin_ack_owed := finAckOwed_of_same old.fin_ack_owed rfl rfl rfl hak_mono
      awaited_fresh := fun st act aw off on => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
          old.awaited_fresh st (hpassive ▸ act) aw off on
        refine ⟨h1, h2,
          fun t => by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.bytesSent_snoc_rx]; exact h3 t,
          h4, Nat.le_trans h5 hle,
          by rw [hag, hproto]; exact tsState_none_snoc_nonProcess inc.agreed inc.proto x hne hnc h6,
          by rw [hours]; exact h7⟩
      synrecv_max := synRecvMaxLe_of_same old.synrecv_max rfl rfl rfl
      awaited_open := awaitedOpen_of_same old.awaited_open rfl rfl rfl rfl (fun h => by
        rw [hproto]
        apply awaitedLogOk_append [.received x] _ h
        intro y hy hp
        simp [rxs, Event.rx?] at hy
        subst y
        exact (hne hp).elim)
      awaited_quiet := awaitedQuiet_of_same old.awaited_quiet rfl rfl hpassive hece
        (by rw [hproto, TcpLayerTopCloseArriveOpenFinRfc.ectEver_snoc_received])
      syn_unseen := synUnseen_of_same old.syn_unseen rfl rfl rfl rfl
      synack_head := synackHead_of_synced old.synack_head rfl hag [.received x] hproto hpeer
      shift_off := shiftOff_of_agreed old.shift_off rfl rfl
      closing_no_text := closingNoText_of_same old.closing_no_text rfl rfl rfl rfl }

/-- `RowRecords` preserved across any non-processing arrival on a `SYN-RECEIVED` row. -/
theorem rowRecords_synRecv_nonProc
    {row : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (eff : U64) (ak ow : Bool) (ch : conn.ChallengeLimit) (ece : Bool) (cm : U8)
    (old : RowRecords (runsLaw laws) row inc)
    (hsr : row.state = .SynReceived)
    (hle : row.now.val ≤ eff.val)
    (hne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m])
    (hece : ece = row.ecn.ece_owed)
    (hpeer : (peerSyn inc.proto).isSome = true)
    (hak_mono : row.ack_owed = true → ak = true)
    (hchal : ch = row.challenge ∨
      (ch.window_ms.val ≤ eff.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), ch.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc.agreed
            (entries inc.log ++ [.received x m]) ch.window_ms.val)) :
    RowRecords (runsLaw laws) (owing { row with now := eff } ak ow ch ece cm) inc' :=
  ⟨rowRecovery_synRecv_nonProc eff ak ow ch ece cm old.1 hne hag hlog,
   rowReads_synRecv_nonProc eff ak ow ch ece cm old.2.1 hsr hle hne hnc hag hlog hece hpeer hak_mono hchal,
   old.2.2.1.of_append (RowPathCong.same_state rfl) rfl rfl rfl rfl hlog
     (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact ⟨nofun, nofun⟩),
   old.2.2.2.of_append id rfl hlog
     (fun e he _ => by rw [List.mem_singleton] at he; subst he; exact nofun)⟩

private theorem newRenoRecoveryEnd_snoc_sent (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) (hq : QuietRst tx) :
    newRenoRecoveryEnd a (tr ++ [.sent tx more]) = newRenoRecoveryEnd a tr := by
  unfold newRenoRecoveryEnd
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  simp [Segment.isSyn, hq.syn]

private theorem deferredRtoOrigin_snoc_quiet (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) :
    deferredRtoOrigin a (tr ++ [.sent tx more]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem retransmissionTimeouts_snoc_sent (a : Agreed) (tr : List (Entry Msg))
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

private theorem occupies_quiet_false (tx : Tx) (hq : QuietRst tx) (y : UInt32) :
    occupies tx.seg y = false := by
  have hlen : tx.seg.segLen = 0 := TcpLayerTopHandshakeSynRecvRstObs.segLen_quiet tx hq
  unfold occupies inRange32
  rw [hlen]
  cases SerialArithmetic.distance SerialArithmetic.tcpBits tx.seg.header.seq.toNat y.toNat with
  | none => rfl
  | some _ => simp

private theorem karnBefore_snoc_quiet {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {tx : Tx} {more : SendMore} (old : KarnBefore row inc)
    (hq : QuietRst tx) (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.sent tx more]) :
    KarnBefore row inc' := by
  intro four st act j sk nk hj hget htk hso hocc i s0 n0 hij hgi hss hso_i y hy1 hy2 hocc_i
  rw [hlog] at hj hget hso hgi hss hso_i ⊢
  rw [hag] at hso hss hso_i ⊢
  have hjlt : j < (entries inc.log).length := by
    by_contra hge
    have hjeq : j = (entries inc.log).length := by simp at hj; omega
    subst hjeq
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hget
    obtain ⟨rfl, -⟩ := hget
    rw [occupies_quiet_false tx hq] at hocc
    cases hocc
  have hilt : i < (entries inc.log).length := Nat.lt_trans hij hjlt
  rw [List.getElem?_append_left hjlt] at hget
  rw [List.getElem?_append_left hilt] at hgi
  rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
  have hso' := (TcpLayerTopHandshakeSynSentConnRstRow.sentOnce_snoc_quiet inc.agreed (entries inc.log) tx more hq hjlt sk).mp hso
  have hso_i' := (TcpLayerTopHandshakeSynSentConnRstRow.sentOnce_snoc_quiet inc.agreed (entries inc.log) tx more hq hilt s0).mp hso_i
  rcases old four st act j sk nk hjlt hget htk hso' hocc i s0 n0 hij hgi hss hso_i' y hy1 hy2
      hocc_i with ⟨k, t0, r0, hik, hklt, hgk⟩ | ⟨k, e, hik, hklt, hgk, hmatch⟩
  · left
    exact ⟨k, t0, r0, hik, by simp; omega, by rw [List.getElem?_append_left hklt]; exact hgk⟩
  · right
    refine ⟨k, e, hik, by simp; omega, by rw [List.getElem?_append_left hklt]; exact hgk, ?_⟩
    cases e with
    | lossDetected _ _ => trivial
    | timerExpired _ => trivial
    | sent _ _ =>
      rw [List.take_append_of_le_length (Nat.le_of_lt hklt)]
      exact hmatch
    | _ => exact hmatch

private theorem lastTextSendAt_snoc_quiet (tr : List (Entry Msg)) (tx : Tx) (more : SendMore)
    (hq : QuietRst tx) :
    lastTextSendAt (tr ++ [.sent tx more]) = lastTextSendAt tr := by
  unfold lastTextSendAt
  rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
    TcpLayerTopTimersSendRfc.txs_snoc_sent, List.filter_append]
  simp [hq.data]

/-- `RowRecords` preserved across `rstInc inc x m tx more` (`replyRst` / `replyRst0`)
on a `SYN-RECEIVED` row. -/
theorem rowRecords_synRecv_rstInc {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    {netR : Network} {t : Nat} {stamp : Option UInt32} {hold : UInt32 → Bool} {more : SendMore}
    (eff : U64) (ow : Bool)
    (old : RowRecords (runsLaw laws) row inc)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (hsr : row.state = .SynReceived)
    (hle : row.now.val ≤ eff.val)
    (hact : x.d.action = .replyRst)
    (hack : x.seg.header.flags.ack = true)
    (hnc : crossingSynAck inc.proto x = false) :
    let tx := replyRstTx netR x.seg t stamp hold
    RowRecords (runsLaw laws) { row with now := eff, owes := ow } (rstInc inc x m tx more) := by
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
  have hrec1 : RowRecords (runsLaw laws) { row with now := eff, owes := ow } inc1 := by
    have heq_row : ({ row with now := eff, owes := ow } : conn.Conn Bf Rn) =
        owing { row with now := eff } row.ack_owed ow row.challenge row.ecn.ece_owed row.cold_mask := rfl
    rw [heq_row]
    exact rowRecords_synRecv_nonProc eff row.ack_owed ow row.challenge row.ecn.ece_owed row.cold_mask
      old hsr hle hne hnc rfl hent1 rfl hpeer id (Or.inl rfl)
  let inc2 := rstInc inc x m tx more
  have htx_eq : tx = rstTx netR x.seg t stamp hold :=
    (TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack netR x.seg t stamp hold hack).symm
  have hq : QuietRst tx := by
    rw [htx_eq]; exact quietRst_rstTx netR x.seg t stamp hold
  have hag2 : inc2.agreed = inc1.agreed := rfl
  have hent2 : entries inc2.log = entries inc1.log ++ [.sent tx more] := by
    show entries (TcpLayerTopRecoverable.extendLast inc1 (.entry (.sent tx more))).log = _
    rw [TcpLayerTopCloseHelpers.entries_extendLast_entry]
  have hproto2 : inc2.proto = inc1.proto ++ [.sent tx] := by
    show proj (entries inc2.log) = proj (entries inc1.log) ++ [.sent tx]
    rw [hent2, TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent]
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
    deferredRtoOrigin_snoc_quiet inc1.agreed _ tx more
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
    unfold passiveOpen; rw [hours2]
  have hcas2 : crossingAckSeen inc2.proto = crossingAckSeen inc1.proto := by
    rw [hproto2, TcpLayerTopHandshakeSynRecvRstObs.crossingAckSeen_snoc_quiet _ tx hq]
  have hrecov2 : RowRecovery { row with now := eff, owes := ow } inc2 :=
    { newreno_sync := fun hf hsyn => by
        rw [hag2, hent2, newRenoRecoveryEnd_snoc_sent _ _ _ _ hq]
        exact hrec1.1.newreno_sync hf hsyn
      limited_sync := fun _ hest => by rw [hest2] at hest; cases hest
      retrans_origin_sync := fun hf hflt => by
        obtain ⟨hp, hs, hc⟩ := hrec1.1.retrans_origin_sync hf hflt
        rw [hag2, hent2, hpos2, hord2 _ hp, hcnt2 _ hp]
        exact ⟨hp, hs, hc⟩
      rto_sync := fun hf hsyn rp hrp => by
        have hrtoq := (TcpLayerTopHandshakeSynRecvRstObsEnd.cong_observers_snoc_quiet inc1.agreed
            (entries inc1.log) tx more hq).2.2.2.2.1
        rw [hag2, hent2, hrtoq] at hrp
        exact hrec1.1.rto_sync hf hsyn rp hrp
      handoff_sync := fun hf hidle => by
        obtain ⟨hd, hn⟩ := hrec1.1.handoff_sync hf hidle
        refine ⟨fun held => ?_, fun hnone => by rw [hag2, hent2, hdef2]; exact hn hnone⟩
        obtain ⟨o, ho, hseq, htime, hpos, hcnt⟩ := hd held
        rw [hag2, hent2, hdef2, hpos2, hcnt2 _ hpos]
        exact ⟨o, ho, hseq, htime, hpos, hcnt⟩
      syn_resent_timeout := TcpLayerTopRowRecovery.synResentTimeout_of_same hrec1.1 id rfl hours2
      karn_before := karnBefore_snoc_quiet hrec1.1.karn_before hq hag2 hent2
      rto_est_sync := TcpLayerTopRowRecovery.rtoEst_of_same hrec1.1.rto_est_sync id rfl
        (by
          have hrtoq := (TcpLayerTopHandshakeSynRecvRstObsEnd.retrans_rto_snoc_quiet inc1.agreed
              (entries inc1.log) tx more hq tcpEndpointConfig.rto).2.2.2.2.1
          rw [hag2, hent2, hrtoq])
      last_send_sync := TcpLayerTopRowRecovery.lastSendLe_of_same hrec1.1.last_send_sync id rfl
        (by rw [hent2, lastTextSendAt_snoc_quiet _ tx more hq])
      karn_after := by
        intro hf off act j sk nk hj hjs hskt hso hocc i sent sentMore hji his hss hsoi y hy1 hy2 hyocc
        rw [hag2] at hso hss hsoi
        rw [hent2] at hj hjs hso his hss hsoi
        by_cases hilt : i < (entries inc1.log).length
        · have hjlt := Nat.lt_trans hji hilt
          rw [List.getElem?_append_left hjlt] at hjs
          rw [List.getElem?_append_left hilt] at his
          rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
          exact hrec1.1.karn_after hf off act j sk nk hjlt hjs hskt
            ((TcpLayerTopHandshakeSynSentConnRstRow.sentOnce_snoc_quiet _ _ tx more hq hjlt sk).mp hso) hocc i sent sentMore hji his hss
            ((TcpLayerTopHandshakeSynSentConnRstRow.sentOnce_snoc_quiet _ _ tx more hq hilt sent).mp hsoi) y hy1 hy2 hyocc
        · have hilen : i = (entries inc1.log).length := by
            have hi := (List.getElem?_eq_some_iff.mp his).1
            simp only [List.length_append, List.length_singleton] at hi
            omega
          subst i
          have hlast : (entries inc1.log ++ [.sent tx more])[(entries inc1.log).length]? =
              some (.sent tx more) := by simp
          rw [hlast] at his
          obtain ⟨rfl, rfl⟩ := Entry.sent.inj (Option.some.inj his)
          rw [occupies_quiet_false tx hq] at hyocc
          cases hyocc }
  have hreads2 : RowReads { row with now := eff, owes := ow } inc2 :=
    hrec1.2.1.of_same rfl rfl rfl rfl rfl rfl (Nat.le_refl _) rfl hag2 [.sent tx more] hent2
      (fun hm_ecn => by
        rw [hproto2, (TcpLayerTopHandshakeSynRecvRstObs.ecn_observers_snoc_quiet
          inc1.agreed inc1.proto tx hq).2.1]
        exact hm_ecn)
      (fun _ hss => by change row.state = .SynSent at hss; rw [hsr] at hss; cases hss)
      (fun hold_p => probeSync_of_same hold_p rfl rfl rfl (by
        unfold effProbeAny
        rw [hag2, hproto2, TcpProtoSpec.Progress.withPrefix_append, List.any_append]
        have hpq : isEffProbe inc1.agreed inc1.proto tx.seg = false := by
          simp [isEffProbe, hq.data]
        simp [hpq]))
      (fun hc => crossingTaken_of_same hc rfl rfl hpassive2 (by rw [hpeers2]; exact id))
      (fun hc => crossingAwaited_of_same hc rfl rfl hpassive2 (by rw [hpeers2, hcas2]; exact id))
      (fun hw => unsentWnd_of_same hw rfl rfl rfl rfl)
      (fun hc => unsentCrossing_of_same hc rfl rfl rfl)
      (fun ha => awaitedSyns_of_same ha rfl rfl hpassive2 (fun ⟨hp, ho⟩ =>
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
             cases hfind⟩))
      (fun hr => reopenedSettled_of_same hr rfl rfl rfl)
      (fun hf => finAckOwed_of_same hf rfl rfl rfl id)
      (fun hf sr act aw off offer => by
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
          exact hSyn)
      (fun hm_max => synRecvMaxLe_of_same hm_max rfl rfl rfl)
      (fun h => awaitedOpen_of_same h rfl rfl rfl rfl (fun hlog => by
        rw [hproto2]
        exact awaitedLogOk_append [.sent tx] (by simp [rxs, Event.rx?]) hlog))
      (fun h => awaitedQuiet_of_same h rfl rfl hpassive2 rfl (by
        rw [hproto2, TcpLayerTopTimersSendRfc.ectEver_snoc_sent]
        simp [hq.ect]))
      id
      (fun h => by
        unfold TcpLayerTopRowSynUnacked.SynAckOwedHead at h ⊢
        rw [hag2, hproto2]
        exact TcpLayerTopRowSynUnacked.head_snoc_sent h)
      id id
  exact ⟨hrecov2, hreads2,
    hrec1.2.2.1.of_append (RowPathCong.same_state rfl) rfl rfl rfl rfl hent2
      (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact ⟨nofun, nofun⟩),
    hrec1.2.2.2.of_append id rfl hent2
      (fun e he _ => by rw [List.mem_singleton] at he; subst he; exact nofun)⟩

end NonProcAndRstRecords

/-! ## 2. Native challenge-window and ECN extraction on `SYN-RECEIVED` `nonProc` -/

section NonProcNativeExtra

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- Extra native postconditions needed by `rowRecords_synRecv_nonProc`: ECN-Echo
is unchanged, and the challenge-ACK window/count either stays
identical or stays within `challengeCountSince` after appending `.received x m`. -/
def NonProcExtra {M : Type} (c c' : conn.Conn B E) (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore) : Prop :=
  c'.ecn.ece_owed = c.ecn.ece_owed ∧
  (c'.challenge = c.challenge ∨
    (c'.challenge.window_ms.val ≤ c'.now.val ∧
      ∀ (rb0 : Usize) (k0 : Std.Array U8 32#usize),
        c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb0 k0) a
            (tr ++ [.received x m]) c'.challenge.window_ms.val))

private theorem challengeAnswered_sr_rst (rb0 : Usize) (k0 : Std.Array U8 32#usize)
    {a : Agreed} {p : List Event} {x : Rx}
    (hph : phase a p = .synReceived)
    (hact : x.d.action = .replyAck)
    (hv1 : x.d.verdict ≠ .rejectSendAck) (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hrst : x.seg.header.flags.rst = true) :
    challengeAnswered (tcpLocalConfigOf rb0 k0) a p x = true := by
  unfold challengeAnswered tcpLocalConfigOf
  rw [hph, hact, bne_iff_ne.mpr hv1, bne_iff_ne.mpr hv2, hrst]
  rfl

private theorem challengeAnswered_sr_syn (rb0 : Usize) (k0 : Std.Array U8 32#usize)
    {a : Agreed} {p : List Event} {x : Rx}
    (hph : phase a p = .synReceived) (hpo : passiveOpen p = false)
    (hact : x.d.action = .replyAck)
    (hv1 : x.d.verdict ≠ .rejectSendAck) (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = true) :
    challengeAnswered (tcpLocalConfigOf rb0 k0) a p x = true := by
  unfold challengeAnswered tcpLocalConfigOf
  rw [hph, hpo, hact, bne_iff_ne.mpr hv1, bne_iff_ne.mpr hv2, hrst, hsyn]
  rfl

private theorem nonProcExtra_of_challenge_owe {M : Type}
    {c c1' : conn.Conn B E} {a : Agreed} {tr : List (Entry M)} {x : Rx} {m : RecvMore}
    (howe : conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1')
    (ht : x.t = c.now.val)
    (hwin0 : c.incarnation.challenge.window_ms.val ≤ c.now.val)
    (hcnt0 : ∀ (rb0 : Usize) (k0 : Std.Array U8 32#usize),
      c.incarnation.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb0 k0) a tr
          c.incarnation.challenge.window_ms.val)
    (hrec : TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c = true →
      ∀ (rb0 : Usize) (k0 : Std.Array U8 32#usize),
        challengeAnswered (tcpLocalConfigOf rb0 k0) a (proj tr) x = true) :
    let c' := if c1'.incarnation.ack_owed then { c1' with owes := true } else c1'
    NonProcExtra c c' a tr x m := by
  intro c'
  obtain ⟨res, hrd, _, _, hframe, _, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec iR iM eR eM c
  obtain rfl := ok_inj (howe.symm.trans hrd)
  have hece_eq : c'.ecn.ece_owed = c.ecn.ece_owed := by
    dsimp only [c']
    split <;> rw [hframe]
  have hch_eq : c'.challenge = c1'.incarnation.challenge := by
    dsimp only [c']
    split <;> rfl
  have hnow_eq : c'.now = c1'.now := by
    dsimp only [c']
    split <;> rfl
  refine ⟨hece_eq, Or.inr ⟨?_, fun rb0 k0 => ?_⟩⟩
  · have hw := (TcpLayerTopCloseArriveSyncSpec.native_challenge_window_count_after
      (iR := iR) (iM := iM) (eR := eR) (eM := eM) (lcfg := tcpLocalConfigOf 0#usize (Array.repeat 32#usize 0#u8))
      (m := m) howe ht hwin0 (hcnt0 _ _) (fun hy => hrec hy _ _)).1
    rwa [hch_eq, hnow_eq]
  · have hc := (TcpLayerTopCloseArriveSyncSpec.native_challenge_window_count_after
      (iR := iR) (iM := iM) (eR := eR) (eM := eM) (lcfg := tcpLocalConfigOf rb0 k0)
      (m := m) howe ht hwin0 (hcnt0 rb0 k0) (fun hy => hrec hy rb0 k0)).2
    rwa [hch_eq]

private theorem syncedAction_of_admitted {net : Network}
    {rb : Usize} {key : Std.Array U8 32#usize} {a : Agreed} {p : List Event} {x : Rx}
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) a p x)
    (hdisc : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = false)
    (hphase : phase a p = .synReceived) (htw : timeWait a p = false)
    (hv1 : x.d.verdict ≠ .rejectSendAck) (hv2 : x.d.verdict ≠ .dropMissingTs)
    (hpass : x.seg.header.flags.rst = true ∨ x.d.inWindow = true) :
    SyncedActionOk (tcpLocalConfigOf rb key) a p x x.d.action := by
  have hgate := hrecv.2.2.2.2.2.2.2.1
  rw [hdisc] at hgate
  have hact : ActionOk (tcpLocalConfigOf rb key) a p x := hgate
  rw [TcpLayerTopHandshakeSynRecvClassifyRfc.actionOk_sr_iff rb key a p x hphase htw] at hact
  rcases hpass with hrst | hin
  · simpa [hv1, hv2, hrst, tcpLocalConfigOf] using hact
  · by_cases hrst : x.seg.header.flags.rst = true
    · simpa [hv1, hv2, hrst, tcpLocalConfigOf] using hact
    · simpa [hv1, hv2, hrst, hin] using hact

/-- Extract `NonProcExtra` directly from a sent `SYN-RECEIVED` `Outcome.nonProc`
and the native `arrive_open_general_with` run. -/
theorem nonProcExtra_of_sr_run {M : Type}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {c c' : conn.Conn B E} {a : Agreed} {tr : List (Entry M)} {rs : ReceiveState}
    {t : Nat} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {act : RxAction} {ceHon throttled : Bool} (m : RecvMore)
    (env : SynRecvEnv lwB lwE c a (proj tr) rs)
    (sendRing : RingWf lwB c.send_buffer) (board : TcpLayerSackInv.SackBoardInv lwE c)
    (cong : CongestionWf c.congestion c.cc.cubic)
    (rttConfig : (RttProofs.config c.rtt_config).Valid) (rtt : (RttProofs.tcp c.rtt).Bounded)
    (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hsent : c.send.iss.val < c.send.max.val)
    (hwin0 : c.incarnation.challenge.window_ms.val ≤ c.now.val)
    (hcnt0 : ∀ (rb0 : Usize) (k0 : Std.Array U8 32#usize),
      c.incarnation.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb0 k0) a tr
          c.incarnation.challenge.window_ms.val)
    (hgen : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (.None, c'))
    (hnotCross : ¬ CrossingTimestampOutcome c c' sg arv .None)
    (hact : act = .dropSilent ∨ act = .replyAck)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) a (proj tr)
      (openRxWithThrottle c t bts arv act ceHon rs.queued none throttled))
    (hrow : NonProcRow c c')
    (hwithheld : throttled = true → act = .dropSilent ∧ ceHon = false ∧
      ∃ challenged, conn.Conn.owe_challenge_ack iR iM eR eM c = ok challenged ∧
        challenged.incarnation.ack_owed = false) :
    NonProcExtra c c' a tr
      (openRxWithThrottle c t bts arv act ceHon rs.queued none throttled) m := by
  let x := openRxWithThrottle c t bts arv act ceHon rs.queued none throttled
  have hst := env.state
  have hB : 4294967296 ≤ c.recv.next.val := by
    have h1 := env.recv_cycle; have h2 := env.recv_irs_nxt
    have hc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; decide
    omega
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have h3 := env.recv_nxt_lim; have hl : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
    omega
  have hW : c.recv.edge.val - c.recv.next.val ≤ 1073741824 := env.recv_win
  have hU2 : c.send.una.val < 2 ^ 62 := by
    have h1 := env.send_una_nxt; have h2 := env.send_nxt_max; have h3 := env.send_max_lim
    have hl : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
    omega
  have hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false :=
    TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inr (fun e =>
      Nat.ne_of_gt hsent (congrArg UScalar.val e)))
  have hntw : c.state ≠ .TimeWait := by rw [hst]; nofun
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hact_of_avail : TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c = true →
      x.seg.header.flags.rst = true → x.seg.header.seq ≠ rxRcvNxt c →
      rstInCurrentWindow 0 (rxRcvWnd c) ((x.seg.header.seq - rxRcvNxt c).toNat : Int) →
      act = .replyAck := by
    intro havail hrs hneq hrw
    have hthrF : throttled = false := by
      cases hth : throttled with
      | false => rfl
      | true =>
        obtain ⟨_, _, chd, hchd, hnoAck⟩ := hwithheld hth
        obtain ⟨res, hrd, _, _, hfr, _, _, _, hsentAv, _, _⟩ :=
          TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec iR iM eR eM c
        obtain rfl := ok_inj (hchd.symm.trans hrd)
        rw [hfr, hsentAv, havail] at hnoAck
        simp at hnoAck
    rcases hact with rfl | rfl
    · exfalso
      have heff_w : effectiveRcvWnd a (proj tr) x = rxRcvWnd c := env.eff_wnd _ rfl rfl
      have hv1 : x.d.verdict ≠ .rejectSendAck := by
        show rxVerd c arv.segment ≠ .rejectSendAck
        have hr : arv.segment.header.flags.rst = true := hrs
        simp [rxVerd, rxMissing, rxPawsRej, hr]
        split <;> nofun
      have hv2 : x.d.verdict ≠ .dropMissingTs := by
        show rxVerd c arv.segment ≠ .dropMissingTs
        have hr : arv.segment.header.flags.rst = true := hrs
        simp [rxVerd, rxMissing, rxPawsRej, hr]
        split <;> nofun
      have haok := syncedAction_of_admitted hrecv hdisc env.phase env.time_wait hv1 hv2 (.inl hrs)
      have hn : x.d.rcvNxt = rxRcvNxt c := rfl
      have ht0 : x.d.throttled = false := hthrF
      have ha0 : x.d.action = .dropSilent := rfl
      change SyncedActionOk (tcpLocalConfigOf rb key) a (proj tr) x x.d.action at haok
      have outside : rxRcvWnd c ≤ (x.seg.header.seq - rxRcvNxt c).toNat := by
        simpa [SyncedActionOk, hrs, hn, hneq, heff_w, tcpLocalConfigOf, ChallengeOk, ht0, ha0] using haok
      have inside := hrw.2
      omega
    · rfl
  by_cases hr : (Flags.ofNat sg.flags.val).rst = true
  · have hrs : arv.segment.header.flags.rst = true := by rw [hfl]; exact hr
    obtain ⟨_, hreset⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst iR iM eR eM c sg bytes
      sack sack_len ce .None c' hgen hr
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
        unfold arrive.Conn.arrive_reset at hreset
        rw [hpos, bind_ok, hpn] at hreset; simpa only [↓reduceIte] using hreset
      obtain ⟨_, htw_c, hpas_c, hact_c⟩ :=
        TcpLayerTopHandshakeSynRecvClassifyAck.reset_syn_recv_spec iR iM eR eM c c' hst hc1
      have hst' : c'.state = .SynReceived := (show c'.state = c.state from congrArg (·.state) hrow.eq).trans hst
      cases hftw : c.reopen.from_tw with
      | true =>
        obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp (env.reopen_saved hftw)
        obtain ⟨mask, restore, _⟩ := TcpLayerTopTimersTickRto.restore_time_wait_spec iR iM eR eM c sv hsv
        have htw_st : c'.state = .TimeWait := by
          rw [ok_inj ((htw_c hftw (env.reopen_saved hftw)).symm.trans restore)]
          rfl
        rw [htw_st] at hst'; cases hst'
      | false =>
        have hn : ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) := by rw [hftw]; nofun
        cases hop : c.opened with
        | Passive =>
          obtain ⟨mask, rs, hc1', _, _, _⟩ := hpas_c hn hop
          rw [hc1'] at hst'
          by_cases hqueued : UScalar.cast .U64 c.send_buffer.len > 0#u64 <;>
            simp [passiveResetRow, hqueued, listenRow] at hst'
        | Active =>
          obtain ⟨_, _, hc1', _, _, _⟩ := hact_c hn hop
          rw [hc1'] at hst'; cases hst'
    · have hq' : sg.seq.val ≠ c.recv.next.val % 4294967296 := fun e => hq (hseqeq.mpr e)
      by_cases hw : rstInCurrentWindow 0 (rxRcvWnd c)
          ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
      · obtain ⟨c1, howe, rfl⟩ := a2 hq' (by rw [hsub]; exact hw)
        have hv1 : x.d.verdict ≠ .rejectSendAck := by
          show rxVerd c arv.segment ≠ .rejectSendAck
          simp [rxVerd, rxMissing, rxPawsRej, hrs]
          split <;> nofun
        have hv2 : x.d.verdict ≠ .dropMissingTs := by
          show rxVerd c arv.segment ≠ .dropMissingTs
          simp [rxVerd, rxMissing, rxPawsRej, hrs]
          split <;> nofun
        exact nonProcExtra_of_challenge_owe howe ht hwin0 hcnt0 (fun hav rb0 k0 =>
          challengeAnswered_sr_rst rb0 k0 env.phase
            (hact_of_avail hav hrs hq hw) hv1 hv2 hrs)
      · obtain rfl := a3 hq' (by rw [hsub]; exact hw)
        exact ⟨rfl, Or.inl rfl⟩
  · have hr' : (Flags.ofNat sg.flags.val).rst = false := Bool.eq_false_iff.mpr hr
    have hrs : arv.segment.header.flags.rst = false := by rw [hfl]; exact hr'
    by_cases hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = true
    · obtain ⟨_, rfl⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_missing iR iM eR eM c sg bytes
        sack sack_len ce .None c' hgen hr' hunsent hm
      exact ⟨rfl, Or.inl rfl⟩
    · have hm' : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false := Bool.eq_false_iff.mpr hm
      have hmiss : rxMissing c arv.segment = false := by
        rw [← TcpLayerTopDataGeneralRxBridge.missingStamp_eq c hseg hrs]; exact hm'
      obtain ⟨L, W, isAcc, ls, hL, hW', hacc, hls, hpaws_case, hout_case⟩ :=
        TcpLayerTopDataGeneralOpenBranch.aogw_checks iR iM eR eM c sg bytes sack sack_len ce .None c'
          hgen hr' hunsent hm'
      obtain ⟨W', hW'', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
      obtain rfl := ok_inj (hW'.symm.trans hW'')
      have hacc_eq : isAcc = rxInWin c arv.segment :=
        TcpLayerTopDataGeneralRxBridge.acceptable_eq c hseg hB hB2 hW L W isAcc hL hWv hacc
      have hzw_iff := TcpLayerTopDataGeneralRxBridge.zeroWindowAllow_iff c hseg hB hB2 W ls hWv hls
      have hprej := TcpLayerTopDataGeneralRxBridge.pawsRejects_eq c hseg
      by_cases hp : TcpLayerTopDataGeneralOpenBranch.pawsRejects c sg = true
      · obtain ⟨_, rfl⟩ := hpaws_case hp
        exact ⟨rfl, Or.inl rfl⟩
      · have hp' : TcpLayerTopDataGeneralOpenBranch.pawsRejects c sg = false := Bool.eq_false_iff.mpr hp
        have hrej : rxPawsRej c arv.segment = false := by rw [← hprej]; exact hp'
        have hv1 : x.d.verdict ≠ .rejectSendAck := by
          show rxVerd c arv.segment ≠ .rejectSendAck
          unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> nofun
        have hv2 : x.d.verdict ≠ .dropMissingTs := by
          show rxVerd c arv.segment ≠ .dropMissingTs
          unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> nofun
        by_cases hgo : isAcc = true ∨ TcpLayerTopDataGeneralOpenBranch.zeroWindowAllow c sg W ls = true
        · have hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg := by
            refine ⟨hp', fun L' W'' isAcc' ls' hL' hW''' hacc' hls' => ?_⟩
            obtain rfl := ok_inj (hL.symm.trans hL')
            obtain rfl := ok_inj (hW'.symm.trans hW''')
            obtain rfl := ok_inj (hacc.symm.trans hacc')
            obtain rfl := ok_inj (hls.symm.trans hls')
            exact hgo
          by_cases hsyn : (Flags.ofNat sg.flags.val).syn = true
          · have hss : arv.segment.header.flags.syn = true := by rw [hfl]; exact hsyn
            have hin : rxInWin c arv.segment = true := by
              rcases hgo with hg | hg
              · rw [← hacc_eq]; exact hg
              · obtain ⟨-, hsy0, -⟩ := hzw_iff.mp hg; rw [hss] at hsy0; cases hsy0
            obtain ⟨_, hsy1⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_syn_handled iR iM eR eM c sg
              bytes sack sack_len ce .None c' hgen hr' hunsent hm' hpass hsyn
            obtain ⟨htwcase, hpascase, _⟩ :=
              TcpLayerTopHandshakeSynRecvClassifyAck.arrive_open_syn_syn_recv_spec iR iM eR eM c sg hst
            have hst' : c'.state = .SynReceived := (show c'.state = c.state from congrArg (·.state) hrow.eq).trans hst
            cases hftw : c.reopen.from_tw with
            | true =>
              exfalso
              obtain ⟨c2, hrtw, hsy2⟩ := htwcase hftw (env.reopen_saved hftw)
              obtain rfl := ok_inj (hsy1.symm.trans hsy2)
              obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp (env.reopen_saved hftw)
              obtain ⟨mask, restore, _⟩ := TcpLayerTopTimersTickRto.restore_time_wait_spec iR iM eR eM c sv hsv
              have htw_st : c'.state = .TimeWait := by
                rw [ok_inj (hrtw.symm.trans restore)]
                rfl
              rw [htw_st] at hst'; cases hst'
            | false =>
              have hn : ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) := by rw [hftw]; nofun
              cases hop : c.opened with
              | Passive =>
                exfalso
                obtain ⟨_, hsy2, _, _⟩ := hpascase hn hop
                obtain rfl := ok_inj (hsy1.symm.trans hsy2)
                cases hst'
              | Active =>
                have hpo : passiveOpen (proj tr) = false := by
                  cases hpp : passiveOpen (proj tr) with
                  | false => rfl
                  | true =>
                    rcases env.passive.mp hpp with hh | hh
                    · rw [hop] at hh; cases hh
                    · rw [hftw] at hh; cases hh
                have hI : c.incarnation.send.iss.val < 2 ^ 62 := by rw [← env.una_iss]; exact hU2
                obtain ⟨cc, hcc1, hmark⟩ :=
                  TcpLayerTopHandshakeSynRecvClassifyAck.arrive_open_syn_active_run iR iM eR eM c sg hst hn hop hI
                rcases hmark with hsy2 | ⟨owedAck, hackf, haw, hpeer, ⟨ack, hlift, hlo, hhi⟩, hsy2⟩
                · obtain rfl := ok_inj (hsy1.symm.trans hsy2)
                  refine nonProcExtra_of_challenge_owe hcc1 ht hwin0 hcnt0 (fun hav rb0 k0 => ?_)
                  have hact_eq : act = .replyAck := by
                    have hthrF : throttled = false := by
                      cases hth : throttled with
                      | false => rfl
                      | true =>
                        obtain ⟨_, _, chd, hchd, hnoAck⟩ := hwithheld hth
                        obtain ⟨res, hrd, _, _, hfr, _, _, _, hsentAv, _, _⟩ :=
                          TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec iR iM eR eM c
                        obtain rfl := ok_inj (hchd.symm.trans hrd)
                        rw [hfr, hsentAv, hav] at hnoAck; simp at hnoAck
                    rcases hact with rfl | rfl
                    · exfalso
                      have hx : x.seg.header.flags.syn = true := hss
                      have hrst : x.seg.header.flags.rst = false := hrs
                      have hin' : x.d.inWindow = true := hin
                      have haok := syncedAction_of_admitted hrecv hdisc env.phase env.time_wait
                        hv1 hv2 (.inr hin')
                      have ht0 : x.d.throttled = false := hthrF
                      have ha0 : x.d.action = .dropSilent := rfl
                      change SyncedActionOk (tcpLocalConfigOf rb key) a (proj tr) x x.d.action at haok
                      simp [SyncedActionOk, env.phase, hrst, hx, hpo, tcpLocalConfigOf, ChallengeOk, ht0, ha0] at haok
                    · rfl
                  exact challengeAnswered_sr_syn rb0 k0 env.phase hpo hact_eq hv1 hv2 hrs hss
                · exfalso
                  obtain rfl := ok_inj (hsy1.symm.trans hsy2)
                  obtain ⟨res, hrd, sent, ch, hc1, _, _, hle, hsentAv, _, _⟩ :=
                    TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec iR iM eR eM c
                  obtain rfl := ok_inj (hcc1.symm.trans hrd)
                  have hb : (if sent then true else c.incarnation.ack_owed) = true :=
                    (congrArg (fun q : conn.Conn B E => q.incarnation.ack_owed) hc1).symm.trans owedAck
                  have answer : TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c = true ∨
                      c.incarnation.ack_owed = true := by
                    rw [hsentAv] at hb
                    cases havail : TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c
                    · exact Or.inr (by simpa [havail] using hb)
                    · exact Or.inl rfl
                  obtain ⟨hrowC, -, -⟩ := challenge_row (c := crossingMarked c) env.cold env.challenge_le sent ch hle
                  let X : conn.Conn B E := { crossingMarked c with
                    incarnation.ack_owed := if sent then true else (crossingMarked c).ack_owed,
                    incarnation.challenge := ch }
                  have hite : (if X.incarnation.ack_owed then { X with owes := true } else X) =
                      { X with owes := true } := by
                    simp only [show X.incarnation.ack_owed = true from hb, ↓reduceIte]
                  have hc'_eq : ({ crossingMarked cc with owes := true } : conn.Conn B E) = { X with owes := true } :=
                    congrArg (fun q => { crossingMarked q with owes := true }) hc1
                  have markedRow : NonProcRow (crossingMarked c) { crossingMarked cc with owes := true } := by
                    rw [hc'_eq, ← hite]
                    exact hrowC
                  have markedOwes : ({ crossingMarked cc with owes := true } : conn.Conn B E).owes = true ∧
                      ({ crossingMarked cc with owes := true } : conn.Conn B E).ack_owed = true :=
                    ⟨rfl, owedAck⟩
                  exact hnotCross ⟨rfl,
                    (by
                      have bits : (arrive.SYN ||| arrive.ACK).val = 18 := by
                        simp [UScalar.val_or, arrive.SYN, arrive.ACK]
                      have h1 : sg.flags.val.testBit 1 = true := hsyn
                      have h4 : sg.flags.val.testBit 4 = true := hackf
                      apply UScalar.eq_of_val_eq; rw [UScalar.val_and, bits]
                      apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
                      match k with
                      | 0 => simp [show (18 : Nat).testBit 0 = false by decide]
                      | 1 => simp [show (18 : Nat).testBit 1 = true by decide, h1]
                      | 2 => simp [show (18 : Nat).testBit 2 = false by decide]
                      | 3 => simp [show (18 : Nat).testBit 3 = false by decide]
                      | 4 => simp [show (18 : Nat).testBit 4 = true by decide, h4]
                      | k + 5 =>
                        have big : 18 < 2 ^ (k + 5) := by
                          have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 5 ≤ k + 5 by omega)
                          omega
                        simp [Nat.testBit_eq_false_of_lt big]),
                    hst, haw, hpeer, ⟨ack, hlift, hlo, hhi⟩, Or.inr ⟨hin, answer⟩,
                    markedRow, markedOwes, hrs, hv1, hv2⟩
          · have hsyn' : (Flags.ofNat sg.flags.val).syn = false := Bool.eq_false_iff.mpr hsyn
            have hpost : TcpLayerTopDataGeneralOpenBranch.PostSyn iR iM eR eM c sg c := ⟨hsyn', rfl⟩
            by_cases hack : (Flags.ofNat sg.flags.val).ack = true
            · obtain ⟨step, c2, hstep, hng, hgo_txt⟩ :=
                TcpLayerTopDataGeneralOpenBranch.aogw_ack_with_text iR iM eR eM c sg bytes sack sack_len ce
                  .None c' c hgen hr' hunsent hm' hpass hpost hack
              have hsh : c.agreed.send_shift.val ≤ 14 := env.send_shift
              obtain ⟨ack, _, hout, hrst_a, hproc⟩ :=
                TcpLayerTopHandshakeSynRecvClassifyAck.arrive_ack_with_syn_recv_spec
                  iR iM eR eM c sg sack sack_len hst hU2 hB2 hsh
              by_cases hrange : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack.val ∧
                  ack.val ≤ c.incarnation.send.max.val
              · by_cases hpast : c.incarnation.send.una.val < ack.val
                · exfalso
                  obtain ⟨w, mw, wl1, cm, _, _, _, _, hmask, heq⟩ := hproc hrange.1 hrange.2 hpast
                  rw [heq] at hstep
                  let opened := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow c w mw wl1 ack cm
                  have hOpened := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
                  have hOpenedState : opened.state ≠ .SynReceived := by
                    rcases hOpened with he | hf
                    · rw [he]; exact conn.State.noConfusion
                    · rw [hf]; exact conn.State.noConfusion
                  have hState := (TcpLayerTopHandshakeSynRecvKeepsAwaited.accept_ack_keeps
                    iR iM eR eM opened c2 sg sack sack_len ack step hstep).2 hOpenedState
                  have hst' : c'.state = .SynReceived :=
                    (show c'.state = c.state from congrArg (·.state) hrow.eq).trans hst
                  by_cases hg0 : step = .Go
                  · have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
                      change c.send.max.val - c.send.una.val < _
                      apply env.send_span.trans_lt
                      simp only [UScalarTy.numBits]
                      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
                    obtain ⟨step', next, run, receipt⟩ :=
                      TcpLayerTopCloseArriveAckSyncSpec.accept_ack_after_syn_spec iR iM eR eM lwB lwE
                        opened sg sack sack_len ack hpast hrange.2 hOpened hmask sendRing board
                        env.send_cycle env.send_iss_una env.send_max_lim env.recv_nxt_lim hsh cong rttConfig rtt flight
                    have same := Prod.mk.inj (ok_inj (run.symm.trans hstep))
                    have hRecvBound : c2.recv.next.val < seq.LIMIT.val := by
                      rw [← same.2, (receipt (same.1.trans hg0)).2.1]
                      exact env.recv_nxt_lim
                    obtain ⟨_, _, textInput, textOutput, hText, _, _, _, hEntered, hOutState, _⟩ := hgo_txt hg0
                    have hInputState : textInput.state ≠ .SynReceived := by
                      rw [(hEntered hRecvBound).2.2.2.2.1]
                      exact hState
                    have hTextState := (TcpLayerTopHandshakeSynRecvKeepsAwaited.arrive_text_keeps
                      iR iM eR eM textInput textOutput sg bytes hInputState hText).2 hInputState
                    exact hTextState (hOutState.symm.trans hst')
                  · obtain ⟨_, hstop⟩ := hng hg0
                    rw [hstop] at hst'
                    exact hState hst'
                · exfalso
                  have hrst_eq := hrst_a hrange.1 hrange.2 (Nat.le_of_not_gt hpast)
                  rw [hrst_eq] at hstep
                  obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hstep)
                  obtain ⟨hrep_eq, _⟩ := hng nofun
                  simp [TcpLayerTopDataGeneralOpenBranch.stepReply] at hrep_eq
              · have hout_eq := hout (by omega)
                rw [hout_eq] at hstep
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hstep)
                obtain ⟨_, rfl⟩ := hng nofun
                exact ⟨rfl, Or.inl rfl⟩
            · have hack' : (Flags.ofNat sg.flags.val).ack = false := Bool.eq_false_iff.mpr hack
              obtain ⟨_, rfl⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_no_ack iR iM eR eM c sg bytes
                sack sack_len ce .None c' c hgen hr' hunsent hm' hpass hpost hack'
              exact ⟨rfl, Or.inl rfl⟩
        · have hgo' : isAcc = false ∧ TcpLayerTopDataGeneralOpenBranch.zeroWindowAllow c sg W ls = false :=
            ⟨Bool.eq_false_iff.mpr (fun h0 => hgo (Or.inl h0)),
             Bool.eq_false_iff.mpr (fun h0 => hgo (Or.inr h0))⟩
          obtain ⟨_, crossed, hcrossed, htwa⟩ := hout_case hp' hgo'.1 hgo'.2
          let challenge : conn.Conn B E := { c with owes := true, incarnation.ack_owed := true }
          by_cases quiet : crossed = challenge
          · rw [quiet] at htwa
            obtain ⟨-, htw2⟩ := TcpLayerArrive.time_wait_again_eq iR iM eR eM challenge c'
              sg.flags sg.seq sg.text hB2 htwa
            rw [htw2 (fun hh => hntw hh.1)]
            exact ⟨rfl, Or.inl rfl⟩
          · have mask : sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) := by
              by_contra missing; simp only [missing, ↓reduceIte] at hcrossed
              exact quiet (ok_inj hcrossed).symm
            simp only [mask, ↓reduceIte] at hcrossed
            have bound : challenge.incarnation.send.iss.val < 2 ^ 62 := by
              change c.send.iss.val < 2 ^ 62; rw [← env.una_iss]; exact hU2
            obtain ⟨observed, run, guard⟩ :=
              TcpLayerArrive.crossing_arrived_run iR iM eR eM challenge sg bound
            obtain rfl := ok_inj (run.symm.trans hcrossed)
            rcases guard with unchanged | ⟨_, _, _, _, _, _, _, shape⟩
            · exact (quiet unchanged).elim
            have recvBound : observed.recv.next.val < 2 ^ 62 := by rw [shape]; exact hB2
            obtain ⟨_, unchanged⟩ := TcpLayerArrive.time_wait_again_eq iR iM eR eM
              observed c' sg.flags sg.seq sg.text recvBound htwa
            rw [unchanged (fun rejected => hntw (by simpa only [shape, challenge] using rejected.1)), shape]
            exact ⟨rfl, Or.inl rfl⟩

/-- Extract `NonProcExtra` directly from an unsent `SYN-RECEIVED` `UnsentOutcome.nonProc`
and the native `arrive_open_general_with` run. -/
theorem nonProcExtra_of_unsent_run {M : Type}
    {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {c c' : conn.Conn B E} {a : Agreed} {tr : List (Entry M)} {rs : ReceiveState}
    {t : Nat} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {act : RxAction} {throttled : Bool} (m : RecvMore)
    (env : UnsentEnv c a (proj tr) rs)
    (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hwin0 : c.incarnation.challenge.window_ms.val ≤ c.now.val)
    (hcnt0 : ∀ (rb0 : Usize) (k0 : Std.Array U8 32#usize),
      c.incarnation.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb0 k0) a tr
          c.incarnation.challenge.window_ms.val)
    (hgen : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (.None, c'))
    (hact : act = .dropSilent ∨ act = .replyAck)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) a (proj tr)
      (openRxWithThrottle (offRow c) t bts arv act false rs.queued none throttled))
    (hrow : NonProcRow c c')
    (hece : c'.ecn.ece_owed = (c.ecn.ece_owed || false))
    (hthrottle : throttled = true → act = .dropSilent ∧
      ∃ challenged, conn.Conn.owe_challenge_ack iR iM eR eM c = ok challenged ∧
        challenged.incarnation.ack_owed = false) :
    NonProcExtra c c' a tr
      (openRxWithThrottle (offRow c) t bts arv act false rs.queued none throttled) m := by
  let x := openRxWithThrottle (offRow c) t bts arv act false rs.queued none throttled
  obtain ⟨hB, hB2, hW⟩ := env.recv_bounds
  have hst := env.state
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hv1 : x.d.verdict ≠ .rejectSendAck := rxVerd_off_ne_reject c arv.segment
  have hv2 : x.d.verdict ≠ .dropMissingTs := rxVerd_off_ne_missing c arv.segment
  have hece_eq : c'.ecn.ece_owed = c.ecn.ece_owed := by rw [hece, Bool.or_false]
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
        unfold arrive.Conn.arrive_reset at hreset
        rw [hpos, bind_ok, hpn] at hreset; simpa only [↓reduceIte] using hreset
      obtain ⟨_, htw_c, hpas_c, hact_c⟩ :=
        TcpLayerTopHandshakeSynRecvClassifyAck.reset_syn_recv_spec iR iM eR eM c c' hst hc1
      have hst' : c'.state = .SynReceived := (show c'.state = c.state from congrArg (·.state) hrow.eq).trans hst
      cases hftw : c.reopen.from_tw with
      | true =>
        obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp (env.reopen_saved hftw)
        obtain ⟨mask, restore, _⟩ := TcpLayerTopTimersTickRto.restore_time_wait_spec iR iM eR eM c sv hsv
        have htw_st : c'.state = .TimeWait := by
          rw [ok_inj ((htw_c hftw (env.reopen_saved hftw)).symm.trans restore)]
          rfl
        rw [htw_st] at hst'; cases hst'
      | false =>
        have hn : ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) := by rw [hftw]; nofun
        cases hop : c.opened with
        | Passive =>
          obtain ⟨mask, rs, hc1', _, _, _⟩ := hpas_c hn hop
          rw [hc1'] at hst'
          by_cases hqueued : UScalar.cast .U64 c.send_buffer.len > 0#u64 <;>
            simp [passiveResetRow, hqueued, listenRow] at hst'
        | Active => obtain ⟨_, _, hc1', _, _, _⟩ := hact_c hn hop; rw [hc1'] at hst'; cases hst'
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
            change SyncedActionOk (tcpLocalConfigOf rb key) a (proj tr) x x.d.action at haok
            have outside : rxRcvWnd c ≤ (x.seg.header.seq - rxRcvNxt c).toNat := by
              simpa [SyncedActionOk, hrst, hn, hneq, heff_w, tcpLocalConfigOf, ChallengeOk, ht0, ha0]
                using haok
            have inside := hw'.2
            omega
          · rfl
        exact challengeAnswered_sr_rst rb0 k0 env.phase hact_eq hv1 hv2 hrs
      · obtain rfl := a3 hq' (by rw [hsub]; exact hw)
        exact ⟨hece_eq, Or.inl rfl⟩
  | outside _ _ _ _ _ _ _ _ _ _ _ _ hrow_eq =>
    rw [hrow_eq]; exact ⟨rfl, Or.inl rfl⟩
  | syn L W isAcc ls hr hL hW' hacc hls hgo hsyn _ hrow_run =>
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
    obtain ⟨htwcase, hpascase, -⟩ :=
      TcpLayerTopHandshakeSynRecvClassifyAck.arrive_open_syn_syn_recv_spec iR iM eR eM c sg hst
    have hst' : c'.state = .SynReceived := (show c'.state = c.state from congrArg (·.state) hrow.eq).trans hst
    cases hftw : c.reopen.from_tw with
    | true =>
      exfalso
      obtain ⟨c2, hrtw, hsy2⟩ := htwcase hftw (env.reopen_saved hftw)
      obtain rfl := ok_inj (hrow_run.symm.trans hsy2)
      obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp (env.reopen_saved hftw)
      obtain ⟨mask, restore, _⟩ := TcpLayerTopTimersTickRto.restore_time_wait_spec iR iM eR eM c sv hsv
      have htw_st : c'.state = .TimeWait := by
        rw [ok_inj (hrtw.symm.trans restore)]
        rfl
      rw [htw_st] at hst'; cases hst'
    | false =>
      have hn : ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) := by rw [hftw]; nofun
      cases hop : c.opened with
      | Passive =>
        exfalso
        obtain ⟨_, hsy2, _, _⟩ := hpascase hn hop
        obtain rfl := ok_inj (hrow_run.symm.trans hsy2)
        cases hst'
      | Active =>
        have hpo : passiveOpen (proj tr) = false := by
          cases hpp : passiveOpen (proj tr) with
          | false => rfl
          | true =>
            rcases env.passive.mp hpp with hh | hh
            · rw [hop] at hh; cases hh
            · rw [hftw] at hh; cases hh
        obtain ⟨cc, hcc1, hmark⟩ :=
          TcpLayerTopHandshakeSynRecvClassifyAck.arrive_open_syn_active_run iR iM eR eM c sg hst hn hop env.iss_lt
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
              change SyncedActionOk (tcpLocalConfigOf rb key) a (proj tr) x x.d.action at haok
              simp [SyncedActionOk, env.phase, hrst, hx, hpo, tcpLocalConfigOf, ChallengeOk, ht0, ha0] at haok
            · rfl
          exact challengeAnswered_sr_syn rb0 k0 env.phase hpo hact_eq hv1 hv2 hrs hss
        · exfalso
          have hl : c.incarnation.send.iss.val < ack.val := hlo
          have hh : ack.val ≤ c.incarnation.send.max.val := hhi
          have hm : c.incarnation.send.max = c.incarnation.send.iss := env.max_iss
          rw [hm] at hh; omega
  | noAck _ _ _ _ _ _ _ _ _ _ _ _ _ hrow_eq =>
    rw [hrow_eq]; exact ⟨rfl, Or.inl rfl⟩
  | ack _ _ _ _ _ _ _ _ _ _ _ _ hrun_ack =>
    rw [TcpLayerTopHandshakeSynRecvUnsentRun.ack_before_syn_ack_eq] at hrun_ack
    by_cases h0 : sg.ack = 0#u32
    · simp only [h0, ↓reduceIte] at hrun_ack
      cases (Prod.mk.inj (ok_inj hrun_ack)).1
    · simp only [h0, ↓reduceIte] at hrun_ack
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrun_ack)
      exact ⟨hece_eq, Or.inl rfl⟩

end NonProcNativeExtra

/-! ## 3. Carried host-step helpers (`TakenArriveOblPlus`, `close`, `endNext`, `connRst`, `nonProc`, `reset`, `process`) -/

section HostStepPlusHelpers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Carried counterpart of `TakenArriveObl`: the arrival is taken (`Arrival.Done`) and
preserves `TcpTopInvPlus`, `At`, and `OnTime`. -/
def TakenArriveOblPlus
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  ∃ (s' : Tcp M Bf Rn Rw Ow) (events : List (CallsEv Msg)),
    (tcpTakes mem).arrive s now b = ok (.Done, s') ∧
    TcpTopInvPlus mem laws config key s' (l ++ events) (h ++ .below b :: answer .Done) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) events ∧
    OnTime (tcpHostForm config.receive_bytes key) l events
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now)

theorem TakenArriveOblPlus.toArriveOblPlus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    (htaken : TakenArriveOblPlus mem laws config key s l h now b) :
    ArriveOblPlus mem laws config key s l h now b := by
  obtain ⟨s', events, harr, hPlus, hAt, hOT⟩ := htaken
  exact ⟨.Done, s', harr, trivial, Or.inl ⟨events, hPlus, hAt, hOT, nofun, nofun⟩⟩

/-- Carried `CloseStep`: combines `close_step_rel` with `close_rowsInvPlus`. -/
theorem close_step_plus
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {at_ : Usize} {row row2 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (H : TcpLayerTopHandshakeSynRecvCloseDefs.CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m)
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m))) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev := TcpLayerTopHandshakeSynRecvEndNextDefs.endEv (slotRecordId at_ row) inc.pair x m
    TcpTopInvPlus mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t ev
  obtain ⟨hRel', hAt, hOT⟩ :=
    TcpLayerTopHandshakeSynRecvCloseStep.close_step_rel H hrel hR hRowsPlus.1 hNB hDue hb
  have hR' := TcpLayerTopHandshakeSynRecvCloseStep.close_hostReads H hR hrel.clock_inv
  have hclk' := TcpLayerTopHandshakeSynRecvCloseDefs.close_clock H hrel.clock_inv
  have hRowsPlus' := close_rowsInvPlus H hR hRowsPlus hclk' hR'
  have hNB' := TcpLayerTopHandshakeSynRecvCloseRows.close_notBefore H hRowsPlus.1 hNB
  have hDue' := TcpLayerTopHandshakeSynRecvCloseRows.close_due H hRowsPlus.1 hDue
  exact ⟨⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue,
    ⟨_, hR', hRowsPlus', hNB', hDue'⟩, hRel'.no_wire_close, hRel'.open_first⟩, hAt, hOT⟩

/-- Carried `EndNextStep`: combines `endNext_step_rel` with `endNext_rowsInvPlus`. -/
theorem endNext_step_plus
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {d : Inc Msg}
    (H : TcpLayerTopHandshakeSynRecvEndNextDefs.EndNextStep mem laws config key s s' cs l now at_ row row' init inc x m d)
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hd_ack : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      AckDeadlinesOkCalls (l ++ [TcpLayerTopHandshakeSynRecvEndNextDefs.endEv (slotRecordId at_ row) inc.pair x m])
        (slotRecordId at_ row) d.agreed d.proto ∧
      ∀ idx r, d.proto[idx]? = some (.received r) →
        needsAck d.agreed (d.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < d.proto.length ∧ d.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx d.agreed (d.proto.take idx) r tx = true) ∨
        AckDeferredBelow
          (l ++ [TcpLayerTopHandshakeSynRecvEndNextDefs.endEv (slotRecordId at_ row) inc.pair x m])
          (slotRecordId at_ row) r)
    (hnew : RowRecords (runsLaw laws) row inc → RowRecords (runsLaw laws) row' d)
    (saved : SavedEst row' (init ++ [TcpLayerTopHandshakeSynRecvEndNextDefs.endInc inc x m, d])) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev := TcpLayerTopHandshakeSynRecvEndNextDefs.endEv (slotRecordId at_ row) inc.pair x m
    TcpTopInvPlus mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t ev
  obtain ⟨hRel', hAt, hOT⟩ :=
    TcpLayerTopHandshakeSynRecvEndNextRel.endNext_step_rel H hrel hR hRowsPlus.1 hNB hDue hb hd_ack
  have hR' := TcpLayerTopHandshakeSynRecvEndNextHost.endNext_hostReads H hR hrel.clock_inv
  have hclk' := TcpLayerTopHandshakeSynRecvEndNextHost.endNext_clock H hrel.clock_inv
  have hreop' := TcpLayerTopHandshakeSynRecvEndNextRows.endNext_reopClean H hRowsPlus.1
  have hRowsPlus' := endNext_rowsInvPlus H hR hRowsPlus
    (fun _ hnm0 _ hinc0 hend =>
      TcpLayerTopDataRelOnTime.closed_inc_ended_timed_of_rowsInv hclk' hR' hreop'
        (TcpLayerTopHandshakeSynRecvEndNextRows.endNext_listenClean H hRowsPlus.1) hnm0 hinc0 hend)
    hnew saved
  have hNB' := TcpLayerTopHandshakeSynRecvEndNextRows.endNext_notBefore H hRowsPlus.1 hNB
  have hDue' := TcpLayerTopHandshakeSynRecvEndNextRows.endNext_due H hRowsPlus.1 hDue
  exact ⟨⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue,
    ⟨_, hR', hRowsPlus', hNB', hDue'⟩, hRel'.no_wire_close, hRel'.open_first⟩, hAt, hOT⟩

/-- Carried `<RST>`-reply step on a `SYN-RECEIVED` row (`replyRst` or `replyRst0`). -/
theorem synRecv_connRst_step_plus
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {net : Network} {x : Rx} {m : RecvMore}
    {stamp : Option UInt32} {more : SendMore} {item : Owed}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hnet : network inc.pair = some net)
    (hact : x.d.action = .replyRst)
    (hack : x.seg.header.flags.ack = true)
    (hoff : stamp.isSome = true → tsOkNow inc.agreed inc.proto = false)
    (hnc : crossingSynAck inc.proto x = false)
    (hq : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.queued = rs.queued)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (hrecv : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (n' : U64) (ow : Bool) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    (how : row.owes = true → ow = true)
    (hts_sync' : row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < n'.val - row.recv_cold.ts_recent_at.val) ∧
        row.last_ack_sent.val ≤ row.recv.next.val ∧
        row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824)
    (hece_sync' : eceOn (inc.proto ++ [.received x]) = true ↔ row.ecn.ece_owed = true)
    (hmore_loc : more.localAddress = inc.pair.localSocket.address)
    (hipf : more.ttl = ttlNow tcpEndpointConfig (entries inc.log ++ [.received x m]) ∧
      match userRoute (entries inc.log ++ [.received x m]) with
      | some r => more.sourceRoute = some r
      | none =>
        openedPassively (entries inc.log ++ [.received x m]) = true →
          returnRoutes (entries inc.log ++ [.received x m]) ≠ [] →
          ∃ r ∈ returnRoutes (entries inc.log ++ [.received x m]), more.sourceRoute = some r)
    (hs'_clk : s'.clock.val = max now.val s.clock.val)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_cap : ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length)
    (hs'_len : s'.owed_len.val = s.owed_len.val + 1)
    (hs'_lt : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hs'_old : ∀ k, k < s.owed_len.val →
      ((owedLaw laws).view s'.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]? =
        ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]?)
    (hs'_new : ((owedLaw laws).view s'.owed).val[(s.owed_start.val + s.owed_len.val) %
        ((owedLaw laws).view s.owed).length]? = some item)
    (hitem : OwedItemMatches item (.conn inc.pair.localSocket.address inc.pair.remoteSocket.address
      (replyRstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now) stamp
        (rstHeld inc.agreed (inc.proto ++ [.received x]))) more))
    (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed) (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask) (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some { row with now := n', owes := ow })) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let tx := replyRstTx net x.seg t stamp (rstHeld inc.agreed (inc.proto ++ [.received x]))
    let ev : CallsEv Msg := .connRstOwe t nm inc.pair x m tx more
    TcpTopInvPlus mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t nm tx ev
  set hold := rstHeld inc.agreed (inc.proto ++ [.received x])
  have hRows := hRowsPlus.1
  have hclk := hrel.clock_inv
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  have hph : phase inc.agreed inc.proto ≠ .start := by
    rw [hmatch0.phase_eq]; unfold rowPhase; rw [hsr]; simp
  have ht_val : t = max now.val s.clock.val := by
    show (tcpHostForm config.receive_bytes key).clock l now = max now.val s.clock.val
    change max now.val ((tcpHostForm config.receive_bytes key).latest l) = _
    rw [← hclk.clock_eq]
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; omega
  have hss := hmatch0.state_sync hft
  have hntw : timeWait inc.agreed inc.proto = false := by rw [hss.1, hsr]
  have hnla : lastAck inc.agreed inc.proto = false := by rw [hss.2.2.1, hsr]
  have hwf0 := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hflt_row : row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.max.val ∧
      row.send.max.val - row.send.una.val ≤ 1073741826 :=
    ⟨hwf0.2.1, Nat.le_trans hwf0.2.2.1 hwf0.2.2.2.1, hwf0.2.2.2.2.2.1⟩
  have hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro hiss_some
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have hs := hmatch0.snd_sync hft hlt
      rw [hs.2.1, hs.2.2.1, UInt32.toNat_sub]; simp only [TcpLayerArrive.ofNat32, Nat.reducePow]; omega
    · have heq_im : row.send.max.val = row.send.iss.val := by
        have := hwf0.2.1; have := hwf0.2.2.1; have := hwf0.2.2.2.1; omega
      have hnone := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto
        (hmatch0.unsent_syn_no_syns hft heq_im)
      rw [hnone] at hiss_some; cases hiss_some
  have htime_L : ∀ e ∈ toHostLog l, ∀ te, e.time = some te → te ≤ t :=
    fun e he te hte => Nat.le_trans (hclk.host_time_le e he te hte) hnow_le_t
  have hhold : ∀ y, hold y = true → ∃ q, receiveState inc.agreed (inc.proto ++ [.received x]) = some q ∧
      y ∈ q.queued ∧ q.fin ≠ some y := rstHeld_ok _ _
  have htx_eq : tx = rstTx net x.seg t stamp hold :=
    (TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg t stamp hold hack).symm
  obtain ⟨hR'0, -, hno', hproto2⟩ := TcpLayerTopHandshakeConnRstLog.connRst_hostReads
    (stamp := stamp) (hold := hold) (more := more)
    hR hmatch0.in_names hcs_nm hnet htime_L hxt hmatch0.not_ended hmatch0.not_awaiting_rst
    hmatch0.not_pending_abort hnla hntw hmatch0.no_abort_call hmatch0.no_pending_obl hph hflt
    hmatch0.path_room
    (by cases net <;> simp [Network.version, LocalConfig.pathVersion, tcpLocalConfigOf, fixedHeaderLen]) rfl
    hchallenge hrecv hact hack hoff hnc hfits hretRoute hdispatch hhold hmore_loc hipf
  have hrn : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.rcvNxt = rs.next := by
    intro rs hrs
    have hsy : synced inc.agreed inc.proto = true := by
      unfold synced; rw [hmatch0.phase_eq]; unfold rowPhase; rw [hsr]
    have hro := (hrecv.2.2.2.2.2.2.2.2.2.2 hsy).2.1
    unfold RcvNxtOk at hro; rw [hrs] at hro; exact hro
  have hmatch' := TcpLayerTopHandshakeSynRecvRstMatch.rowMatchesInc_connRst_synRecv
    (bufLaw laws) (runsLaw laws) (row := { row with now := n' }) (net := net) (t := t)
    (stamp := stamp) (more := more)
    hsr (TcpLayerTopTimersTickRfc.rmi_now_bump hmatch0 hn) hact hack hnc hq hrn hflt_row
    (TcpLayerTopHandshakeSynRecvRstMatch.rstHeld_covers _ _) hno' hts_sync' hece_sync'
  obtain ⟨hRel', hAt, hOT⟩ := TcpLayerTopHandshakeConnRstStep.connRst_step_rel (ow := ow)
    hrel hR hRows hNB hDue hslot (Or.inr hsr) hcs_nm hmatch0 hph hnet hact hack hoff hnc hxt hb hfits
    hretRoute hdispatch hchallenge hrecv hhold hmore_loc hipf hs'_clk hs'_start hs'_cap hs'_len hs'_lt
    hs'_old hs'_new hitem hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt hs'_other n' hn hn' hs'_at
    how hmatch'
  let inc2 := rstInc inc x m tx more
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc2] else cs n
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [toHostLog_append, TcpLayerTopHandshakeConnRstHost.toHostLog_connRst]
    exact hR'0
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hquiet_tx : QuietRst tx := by rw [htx_eq]; exact quietRst_rstTx net x.seg t stamp hold
  obtain ⟨howed2, -, -, -, hsnd2⟩ := TcpLayerTopHandshakeSynRecvRstTrace.connRst_after_rstTx net
    inc.agreed inc.proto x t stamp hold _ rfl hmatch0.no_owed_rst hact hmatch0.not_ended
  have hsnd1 := TcpLayerTopHandshakeSynSentDropSpec.sndState_snoc_np hne inc.agreed inc.proto
  have hproto2' : inc2.proto = (inc.proto ++ [.received x]) ++ [.sent tx] := hproto2
  have hsyns : crossingSyns inc2.proto = false →
      (∀ s1 ∈ ourSyns inc2.proto, ∀ s2 ∈ ourSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns inc2.proto, ∀ s2 ∈ peerSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    rw [hproto2', TcpLayerTopHandshakeSynRecvRstObs.crossingSyns_snoc_quiet _ _ hquiet_tx,
      TcpLayerTopHandshakeSynRecvRstObs.ourSyns_snoc_quiet _ _ hquiet_tx,
      TcpLayerTopTimersSendRfc.peerSyns_snoc_sent,
      TcpLayerTopDataArriveRfcCore.crossingSyns_snoc_nonProcess _ _ hne,
      TcpLayerTopDataRfcRx.ourSyns_snoc_received,
      TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess _ _ hne hnc]
    exact hRows.all_syns_ws nm hmatch0.in_names inc hinc_mem
  have hmatch'' := TcpLayerTopFrameHost.rowMatchesInc_owes ow hmatch'
  have H : TcpLayerTopFrameHost.SlotStep mem laws s s' cs cs' l [ev] x.t at_ row
      { row with now := n', owes := ow } init inc inc2 :=
    { slot := hslot, at_row := hs'_at, count := hs'_cnt, other := hs'_other,
      generation_eq := rfl, cs_nm := hcs_nm, cs'_nm := ite_eq_left rfl,
      cs'_other := fun n hn0 => ite_eq_right hn0,
      start_eq := rfl, pair_eq := rfl, carried_eq := rfl, agreed_eq := rfl,
      match0 := hmatch0,
      quiet := TcpLayerTopHandshakeConnRstHost.quietOf_connRst hxt.symm,
      clk_le := by rw [hs'_clk]; exact Nat.le_max_right _ _,
      reports_owed := fun h0 => by rw [hs'_rep]; exact h0 }
  have hRows' := TcpLayerTopFrameHostRows.rowsInv_after H hR hRows hR' hRel'.clock_inv
    (TcpLayerTopFrameHostRows.changedRows_now_owes H hRows (by rw [hsr]; nofun) hn hmatch'' hsyns)
    (TcpLayerTopFrameHost.changedPairs_of_same H hRows rfl rfl rfl)
  have hNB' := TcpLayerTopFrameHostDue.notBefore_after H hRows hNB
    (TcpLayerTopFrameHostDue.changedNotBefore_now H hNB hn (by rw [hsr]; nofun))
  have hDue' := TcpLayerTopFrameHostDue.due_after H hRows hDue
    (TcpLayerTopFrameHostDue.changedDue_now_owes H hDue how
      (by rw [hproto2', htx_eq]; exact howed2)
      (by rw [hproto2', htx_eq]; exact hsnd2.trans hsnd1)
      (TcpLayerTopFrameHostDue.noNewAck_snoc_unprocessed (x := x) (tx := tx) rfl
        (by rw [hproto2']; simp) hne))
  have hRec' : RecordsInv laws s' cs' :=
    recordsInv_step hRowsPlus.2 hs'_cnt hs'_other (fun n hn0 => ite_eq_right hn0) hslot hs'_at
      (fun old => by
        change LastRecords (runsLaw laws) { row with now := n', owes := ow } (cs' nm)
        rw [show cs' nm = init ++ [inc2] from ite_eq_left rfl]
        rw [hcs_nm] at old
        exact old.of_snoc (ReopenKept.of_same rfl rfl hn) (fun holdRec =>
          rowRecords_synRecv_rstInc n' ow holdRec hmatch0 hsr hn hact hack hnc))
  exact ⟨⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue,
    ⟨cs', hR', ⟨hRows', hRec'⟩, hNB', hDue'⟩, hRel'.no_wire_close, hRel'.open_first⟩, hAt, hOT⟩

/-- Carried non-processing arrival step (`nonProc`) on a `SYN-RECEIVED` row. -/
theorem synRecv_nonProcess_step_plus
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (eff : U64) (ak ow : Bool) (ch : conn.ChallengeLimit) (ece : Bool) (cm : U8)
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : TcpLayerTopDataArriveRfcCore.IsNonProcessReply x.d.action)
    (hnc : crossingSynAck inc.proto x = false)
    (hq : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.queued = rs.queued)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hs'_clk : s'.clock.val = max now.val s.clock.val)
    (hs'_owed : s'.owed = s.owed) (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len) (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn) (hs'_rep : s'.reports_owed = s.reports_owed)
    (hs'_adv : s'.advice_owed = s.advice_owed) (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some (owing { row with now := eff } ak ow ch ece cm)))
    (hchal_le : ch.count.val ≤ row.settings.challenge_limit.val)
    (hnow' : eff.val ≤ s'.clock.val)
    (hle : row.now.val ≤ eff.val)
    (hdef' : (cm.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hcold' : ColdMaskSound (owing { row with now := eff } ak ow ch ece cm))
    (howes_mono : row.owes = true → ow = true)
    (hack_mono : row.ack_owed = true → ak = true)
    (hreply_owes : x.d.action = .replyAck → RowReadyOrDeferred (owing { row with now := eff } ak ow ch ece cm))
    (hreply_ack : x.d.action = .replyAck → ak = true)
    (hts_sync' : row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < eff.val - row.recv_cold.ts_recent_at.val) ∧
        row.last_ack_sent.val ≤ row.recv.next.val ∧
        row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824)
    (hece_sync' : eceOn (inc.proto ++ [.received x]) = true ↔ ece = true)
    (hextra : NonProcExtra { row with now := eff }
      (owing { row with now := eff } ak ow ch ece cm) inc.agreed (entries inc.log) x m) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    TcpTopInvPlus mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t nm ev
  let row' := owing { row with now := eff } ak ow ch ece cm
  have hRows := hRowsPlus.1
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hnot_tw : row.state ≠ .TimeWait := by rw [hsr]; nofun
  have hne_cl : row.state ≠ .Closed := by rw [hsr]; nofun
  have hphase : phase inc.agreed inc.proto = .synReceived := by
    rw [hmatch0.phase_eq]; simp [rowPhase, hsr]
  have hph_ne : phase inc.agreed inc.proto ≠ .start := by rw [hphase]; nofun
  have hpeer := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hphase
  have hne : x.d.action ≠ .process := TcpLayerTopDataArriveRfcCore.isNonProcessReply_ne_process hact
  obtain ⟨hRel', hAt, hOT⟩ := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel
    (x := x) (m := m) (s' := s') (row' := row') (now := now) (b := b)
    hrel hR hRows hNB hDue hslot hft hnot_tw hph_ne hcs_nm hmatch0 hact hnc hq hxt hb hfits
    hretRoute hdispatch hchallenge hrecv hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn
    hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt hs'_other hs'_at
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl hchal_le hnow' hle hdef' hcold' howes_mono hack_mono hreply_owes hreply_ack
    hts_sync' hece_sync'
  have hclk := hrel.clock_inv
  have ht_val : t = max now.val s.clock.val := by
    show (tcpHostForm config.receive_bytes key).clock l now = max now.val s.clock.val
    change max now.val ((tcpHostForm config.receive_bytes key).latest l) = _
    rw [← hclk.clock_eq]
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; exact Nat.le_max_right _ _
  let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hproto_inc' : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries (inc.carried ++ (inc.own ++ [.entry (.received x m)]))) =
      proj (entries (inc.carried ++ inc.own)) ++ [.received x]
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry, TcpLayerTopRowRecovery.proj_snoc_received]
  have hent_inc' : entries inc'.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
  have hflt_at : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro hiss_some
    have hwf0 := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have hs := hmatch0.snd_sync hft hlt
      rw [hs.2.1, hs.2.2.1, UInt32.toNat_sub]; simp only [TcpLayerArrive.ofNat32, Nat.reducePow]; omega
    · have heq_im : row.send.max.val = row.send.iss.val := by
        have := hwf0.2.1; have := hwf0.2.2.1; have := hwf0.2.2.2.1; omega
      have hnone := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto
        (hmatch0.unsent_syn_no_syns hft heq_im)
      rw [hnone] at hiss_some; cases hiss_some
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hR.1 nm hmatch0.in_names
  have hinc_ok0 : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    obtain ⟨net0, hnet0, hown_ok, htr0⟩ := hinc_ok0
    refine ⟨net0, hnet0, fun e0 he0 => ?_, ?_⟩
    · simp only [inc', List.mem_append, List.mem_singleton] at he0
      rcases he0 with he0 | rfl
      · exact hown_ok e0 he0
      · trivial
    · have htime_tr : ∀ y ∈ entries inc.log, y.time ≤ x.t := fun y hy => by
        rw [hxt]
        exact Nat.le_trans (TcpLayerTopDataRelOnTime.inc_entries_time_le_of_host_le hR
          hclk.host_time_le hmatch0.in_names inc hinc_mem y hy) hnow_le_t
      have htime_p : ∀ last0, inc.proto.getLast? = some last0 → last0.time ≤ x.t := fun last0 hl0 => by
        rw [hxt]
        exact Nat.le_trans (TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le hR
          hclk.host_time_le hmatch0.in_names inc hinc_mem last0 (List.mem_of_getLast? hl0)) hnow_le_t
      have hports' := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx hR hmatch0.in_names
        hinc_mem ⟨hfits.1, hfits.2.1⟩
      have hss := hmatch0.state_sync hft
      have hntw_p : timeWait inc.agreed inc.proto = false := by rw [hss.1, hsr]
      have hnla_p : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
        rw [hss.2.2.1, hsr]; simp
      have hvalid' := TcpLayerTopDataArriveRfcCore.validTraceUntimed_snoc_nonProcess_open htr0.2.2.2.2.1
        hmatch0.not_ended hmatch0.not_awaiting_rst hmatch0.not_pending_abort hnla_p hntw_p
        hports' rfl htime_p hne hnc (hrecv net0 hnet0)
      have hloc_net : m.localAddress = net0.localAddress :=
        hfits.2.2.trans (TcpLayerTopRecoverable.network_localAddress hnet0).symm
      rw [show entries inc'.toConn.log = entries inc.log ++ [.received x m] from hent_inc']
      exact TcpLayerTopDataArriveRfcCore.endpointTraceUntimed_snoc_nonProcess_open htr0
        hmatch0.no_pending_obl hmatch0.not_ended hntw_p hchallenge hph_ne htime_tr hvalid'
        hloc_net hretRoute hmatch0.no_abort_call hne hflt_at
  have hreop_nm' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc']) :=
    TcpLayerTopDataArriveRfcCore.incReopens_snoc_last_nonProcess
      (by rw [← hcs_nm]; exact hrec_nm.2.2.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.2.1)
      hact
      (fun net0 hnet0 => by
        obtain ⟨net1, hnet1, _, htr'⟩ := hinc'_ok
        obtain rfl := Option.some.inj (hnet0.symm.trans hnet1)
        have h0 := htr'.2.2.2.2.1
        rwa [show proj (entries inc'.log) = inc.proto ++ [.received x] from hproto_inc'] at h0)
      (fun prev hprev e0 he0 => by
        rw [hxt]
        exact Nat.le_trans (TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le hR
          hclk.host_time_le hmatch0.in_names prev (by rw [hcs_nm]; exact List.mem_append_left _ hprev)
          e0 (List.mem_of_getLast? he0)) hnow_le_t)
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [toHostLog_append]
    exact TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received hR hmatch0.in_names hcs_nm
      hmatch0.not_ended hph_ne
      (fun ev0 hev0 te hte => Nat.le_trans (hclk.host_time_le ev0 hev0 te hte) (by rw [hxt]; exact hnow_le_t))
      hinc'_ok hfits ⟨by rcases hact with h0 | h0 <;> simp [h0], by rcases hact with h0 | h0 <;> simp [h0]⟩
      hreop_nm' hdispatch
  have hwf0 := hRows.slot_wf at_ row hslot
  have hfw0 := hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hflt_row : row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.max.val ∧
      row.send.max.val - row.send.una.val ≤ 1073741826 :=
    ⟨hfw0.2.1, Nat.le_trans hfw0.2.2.1 hfw0.2.2.2.1, hfw0.2.2.2.2.2.1⟩
  have hrn : row.state ≠ .SynSent → ∀ rs, receiveState inc.agreed inc.proto = some rs →
      x.d.rcvNxt = rs.next := by
    intro _ rs hrs
    obtain ⟨net0, hnet0, _, _⟩ := hinc_ok0
    have hsy : synced inc.agreed inc.proto = true := by
      unfold synced; rw [hmatch0.phase_eq]; simp [rowPhase, hsr]
    have hro := ((hrecv net0 hnet0).2.2.2.2.2.2.2.2.2.2 hsy).2.1
    unfold RcvNxtOk at hro; rw [hrs] at hro; exact hro
  have hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc' :=
    TcpLayerTopDataArriveRfcCore.rowMatchesInc_snoc_nonProcess_open (bufLaw laws) (runsLaw laws)
      hft hmatch0 hact hnc hq hflt_at hflt_row hrn hack_mono
      (fun hrep => ⟨hreply_ack hrep, by rw [hsr]; nofun⟩)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl hle rfl rfl rfl hts_sync' hece_sync'
  have H : TcpLayerTopFrameHost.SlotStep mem laws s s' cs cs' l [ev] x.t at_ row row' init inc inc' :=
    { slot := hslot, at_row := hs'_at, count := hs'_cnt, other := hs'_other,
      generation_eq := rfl, cs_nm := hcs_nm, cs'_nm := ite_eq_left rfl,
      cs'_other := fun n hn0 => ite_eq_right hn0,
      start_eq := rfl, pair_eq := rfl, carried_eq := rfl, agreed_eq := rfl,
      match0 := hmatch0,
      quiet := fun h0 hh0 => by
        simp only [ev, toHostLog, List.mem_singleton] at hh0; subst hh0
        exact ⟨_, rfl, rfl, rfl⟩,
      clk_le := by rw [hs'_clk]; exact Nat.le_max_right _ _,
      reports_owed := fun h0 => by rw [hs'_rep]; exact h0 }
  have hsyns : crossingSyns inc'.proto = false →
      (∀ s1 ∈ ourSyns inc'.proto, ∀ s2 ∈ ourSyns inc'.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns inc'.proto, ∀ s2 ∈ peerSyns inc'.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    rw [hproto_inc', TcpLayerTopDataArriveRfcCore.crossingSyns_snoc_nonProcess _ _ hne,
      TcpLayerTopDataRfcRx.ourSyns_snoc_received,
      TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess _ _ hne hnc]
    exact hRows.all_syns_ws nm hmatch0.in_names inc hinc_mem
  have hC : TcpLayerTopFrameHostRows.ChangedRows mem laws config key s' cs' (l ++ [ev]) at_ row' inc' := by
    refine
      { cold_mask_sound := hcold'
        live_no_reset := hRows.live_no_reset at_ row hslot
        live_no_close_report := hRows.live_no_close_report at_ row hslot
        est_fin_none := hRows.est_fin_none at_ row hslot
        rx_shift_eq := hRows.rx_shift_eq at_ row hslot
        retrans_limits_wf := hRows.retrans_limits_wf at_ row hslot
        syn_una_iss_sync := hRows.syn_una_iss_sync at_ row hslot
        ts_offset_sync := hRows.ts_offset_sync at_ row hslot
        receive_shift_sync := hRows.receive_shift_sync at_ row hslot
        pre_sync_clean := hRows.pre_sync_clean at_ row hslot
        send_max_le_buf := hRows.send_max_le_buf at_ row hslot
        reopen_no_syn_data := fun y m0 hcar =>
          hRows.reopen_no_syn_data _ hmatch0.in_names inc hinc_mem y m0 hcar
        listen_start_clean := fun next =>
          (TcpLayerTopFrameHostRows.nextStart_ne_listen _ hmatch'.not_ended next).elim
        all_syns_ws := hsyns
        slot_wf := ?_
        closed_inc_ended := fun hno =>
          (hno ⟨at_, row', TcpLayerTopFrameHost.slot_at H, hne_cl, rfl, hmatch'⟩).elim
        reopen_saved_sync := ?_ }
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, _, a11, a12, a13, -, _, _⟩ := hwf0
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18,
          f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, -, -, -, hg⟩ := hfw0
      refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hchal_le, a11, a12, a13,
        fun hc => (hne_cl hc).elim,
        fun hl => absurd hl (by change row.state ≠ .Listen; rw [hsr]; nofun),
        fun _ => ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18,
          f19, f20, le_trans f21 hle, le_trans f22 hle, le_trans f23 hle, le_trans f24 hle,
          f25, f26, f27, f28, f29.imp_right (fun hp => le_trans hp hle),
          inc', TcpLayerTopFrameHost.getLast_at H, hmatch', hg⟩⟩
    · intro _ hftw
      obtain ⟨state, start, saved, pre, prev, found, hcs_pre, oldBody⟩ :=
        hRows.reopen_saved_sync at_ row inc (TcpLayerTopFrameHost.active_before H hne_cl) hftw
      have hinit : init = pre ++ [prev] :=
        List.append_cancel_right (by rw [← hcs_nm, hcs_pre]; simp)
      have retimed := TcpLayerTopTimersTickSlot.reopenBody_now_mono oldBody hle
      refine ⟨state, start, saved, pre, prev, found,
        by rw [TcpLayerTopFrameHost.recordId_eq H, H.cs'_nm, hinit]; simp, ?_⟩
      obtain ⟨nag, cub, r2, user, alive, interval, reports, tos, ttl, _⟩ := hmatch'.settings_sync
      obtain ⟨nag0, cub0, r20, user0, alive0, interval0, reports0, tos0, ttl0, _⟩ := hmatch0.settings_sync
      unfold TcpLayerTopTimersTickSlot.ReopenBody at retimed ⊢
      dsimp only at retimed ⊢
      rw [nag.trans nag0.symm, cub.trans cub0.symm, r2.trans r20.symm, user.trans user0.symm,
        alive.trans alive0.symm, Iff.intro (fun _ => interval0) (fun _ => interval),
        reports.trans reports0.symm, tos.trans tos0.symm, ttl.trans ttl0.symm]
      exact retimed
  have hRows' := TcpLayerTopFrameHostRows.rowsInv_after H hR hRows hR' hRel'.clock_inv hC
    (TcpLayerTopFrameHost.changedPairs_of_same H hRows rfl rfl rfl)
  have hact0 : ActiveRowInc mem laws s cs l at_ row inc := TcpLayerTopFrameHost.active_before H hne_cl
  have hsnd_eq : sndState inc'.agreed inc'.proto = sndState inc.agreed inc.proto := by
    rw [show inc'.agreed = inc.agreed from rfl, hproto_inc']
    exact TcpLayerTopDataArriveRfcCore.sndState_snoc_nonProcess _ _ _ hne
  have heo_eq : earliestOutstanding inc'.agreed inc'.proto = earliestOutstanding inc.agreed inc.proto :=
    TcpLayerTopFrameHostDue.earliestOutstanding_congr hsnd_eq
  have hpw_eq : peerAckWindow inc'.agreed inc'.proto = peerAckWindow inc.agreed inc.proto := by
    unfold peerAckWindow
    rw [hsnd_eq]
  have hNB' : NotBeforeInv mem laws s' cs' (l ++ [ev]) :=
    TcpLayerTopFrameHostDue.notBefore_after H hRows hNB
      { rto_floor := fun _ htimer => by
          obtain ⟨arm, ht, hfloor⟩ := hNB.rto_floor at_ row inc hact0 htimer
          exact ⟨arm, ht.trans hle, hfloor⟩
        persist_floor := fun _ htimer => by
          obtain ⟨arm, ht, hfloor⟩ := hNB.persist_floor at_ row inc hact0 htimer
          exact ⟨arm, ht.trans hle, hfloor⟩
        persist_at_una := fun _ => (hNB.persist_at_una at_ row inc hact0).clock_mono H.clk_le
        time_wait_exact := fun _ htw => absurd htw hnot_tw
        time_wait_only := hNB.time_wait_only at_ row hslot
        user_timeout_valid := hNB.user_timeout_valid at_ row hslot
        idle_positive_and_eligible := fun htimer => by
          obtain ⟨he, arm, ht, hin⟩ := hNB.idle_positive_and_eligible at_ row hslot htimer
          exact ⟨he, arm, ht.trans hle, hin⟩
        idle_deadlines_exact := hNB.idle_deadlines_exact at_ row hslot
        rtt_min_floor := hNB.rtt_min_floor at_ row hslot
        timers_wake_eq := hNB.timers_wake_eq at_ row hslot }
  have hrdy_mono : RowReadyOrDeferred row → RowReadyOrDeferred row' := by
    rintro (how0 | hcb0)
    · exact Or.inl (howes_mono how0)
    · exact Or.inr (by change (cm.val &&& _) ≠ 0; rw [hdef']; exact hcb0)
  have hDue' : DueInv mem laws s' cs' (l ++ [ev]) :=
    TcpLayerTopFrameHostDue.due_after H hRows hDue
      { owed_conn_replies := fun _ howed' => by
          rcases hact with hrep | hdrop
          · exact hreply_owes hrep
          · rw [show inc'.agreed = inc.agreed from rfl, hproto_inc',
              TcpLayerTopDataArriveRfcCore.owedReplies_snoc_dropSilent _ _ _ hdrop] at howed'
            exact hrdy_mono (hDue.owed_conn_replies at_ row inc hact0 howed')
        active_open_syn_due := fun _ hss => absurd hss (by change row.state ≠ .SynSent; rw [hsr]; nofun)
        ack_deadline_armed := fun idx rx _ hidx hneeds hno_ack => by
          rw [hproto_inc'] at hidx hneeds hno_ack
          have hlt_idx : idx < inc.proto.length := by
            have hle_i : idx ≤ inc.proto.length := by
              have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
            rcases Nat.lt_or_eq_of_le hle_i with hlt | rfl
            · exact hlt
            · simp at hidx; subst hidx
              unfold needsAck at hneeds
              rw [TcpLayerTopDataArriveRfcCore.rx_taken_false_of_ne_process hne] at hneeds
              cases hneeds
          rw [List.getElem?_append_left hlt_idx] at hidx
          rw [List.take_append_of_le_length (Nat.le_of_lt hlt_idx)] at hneeds hno_ack
          obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed at_ row inc idx rx hact0 hidx hneeds
            (fun k tx hik hk => hno_ack k tx hik (by
              rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]
              exact hk))
          refine ⟨h1, h2, h3, ?_⟩
          rcases hdisj with ⟨ha, ho⟩ | ⟨ha, hdef, hsub⟩ | h3'
          · exact Or.inl ⟨hack_mono ha, howes_mono ho⟩
          · exact Or.inr (Or.inl ⟨hack_mono ha, by change (cm.val &&& _) ≠ 0; rwa [hdef'],
              hsub.imp (TcpLayerTopDataKept.ackDeferredBelow_mono (fun _ h0 => List.mem_append_left _ h0))
                (fun hc => Nat.le_trans hc H.clk_le)⟩)
          · exact Or.inr (Or.inr h3')
        unacked_rto_armed := fun t0 _ heo => by
          rw [heo_eq] at heo
          obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed at_ row inc t0 hact0 heo
          exact ⟨hlt, hdisj.imp hrdy_mono (fun h2 => h2.imp id
            (fun hsat => Nat.le_trans hsat (Nat.add_le_add_right H.clk_le _)))⟩
        zwp_armed := fun b0 _ hpw hbuf => by
          rw [hpw_eq] at hpw
          obtain ⟨hz1, hz2⟩ := hDue.zwp_armed at_ row inc b0 hact0 hpw hbuf
          exact ⟨fun heq => (hz1 heq).imp hrdy_mono (fun h2 => h2.imp id (fun h3 => h3.imp id
            (fun hsat => Nat.le_trans hsat (Nat.add_le_add_right H.clk_le _)))),
            fun hlt => (hz2 hlt).imp hrdy_mono (fun h2 => h2.imp id
              (fun hsat => Nat.le_trans hsat (Nat.add_le_add_right H.clk_le _)))⟩
        fin_queued_progress := fun _ hfin =>
          (hDue.fin_queued_progress at_ row inc hact0 hfin).imp hrdy_mono (fun h2 => h2.imp id
            (fun h3 => h3.imp id (fun hsat => Nat.le_trans hsat (Nat.add_le_add_right H.clk_le _))))
        fin_queued_ready := fun _ hfin huna hlen =>
          hrdy_mono (hDue.fin_queued_ready at_ row inc hact0 hfin huna hlen)
        unsent_progress := fun _ hft0 hnss hbuf heq =>
          (hDue.unsent_progress at_ row inc hact0 hft0 hnss hbuf heq).imp hrdy_mono (fun h2 => h2.imp id
            (fun hsat => Nat.le_trans hsat (Nat.add_le_add_right H.clk_le _)))
        pending_reset_tracked := fun hr => howes_mono (hDue.pending_reset_tracked at_ row hslot hr) }
  have hRec' : RecordsInv laws s' cs' :=
    recordsInv_step hRowsPlus.2 hs'_cnt hs'_other (fun n hn0 => ite_eq_right hn0) hslot hs'_at
      (fun old => by
        change LastRecords (runsLaw laws) row' (cs' nm)
        rw [show cs' nm = init ++ [inc'] from ite_eq_left rfl]
        rw [hcs_nm] at old
        exact old.of_snoc (ReopenKept.of_same rfl rfl hle) (fun hold =>
          rowRecords_synRecv_nonProc eff ak ow ch ece cm hold hsr hle hne hnc
            rfl hent_inc' hextra.1 hpeer hack_mono hextra.2))
  exact ⟨⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue,
    ⟨cs', hR', ⟨hRows', hRec'⟩, hNB', hDue'⟩, hRel'.no_wire_close, hRel'.open_first⟩, hAt, hOT⟩

/-- Carried active `<RST>` refusal step (`reset`) on a `SYN-RECEIVED` row. -/
theorem synRecv_reset_step_plus
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hrst : x.d.action = .reset)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hs'_clk : s'.clock.val = max now.val s.clock.val)
    (hs'_owed : s'.owed = s.owed) (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len) (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn) (hs'_rep : s'.reports_owed = true)
    (hs'_adv : s'.advice_owed = s.advice_owed) (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    (hstate : row'.state = .Closed) (hgen : row'.generation = row.generation)
    (howes : row'.owes = false) (hreset : row'.reset = row.reset)
    (hadv_row : s.advice_owed = false → row'.retrans.negative_advice_owed = false)
    (hretrans_lim : row'.retrans.r2_syn_ms = row.retrans.r2_syn_ms)
    (htimers : row'.timers = conn.Timers.NONE)
    (hut_at : row'.user_timeout_at = seq.FAR) (hka_at : row'.keep_alive_at = seq.FAR)
    (hka_owed : row'.keep_alive_owed = conn.KeepAlive.No)
    (hrtt_cfg : row'.rtt_config = row.rtt_config)
    (hut_ms : row'.user_timeout_ms = row.user_timeout_ms)
    (hka_ms : row'.keep_alive_ms = row.keep_alive_ms)
    (hidle : row'.idle = row.idle) (hack_delay : row'.ack_delay_ms = row.ack_delay_ms)
    (hchal : row'.challenge.count.val ≤ row'.settings.challenge_limit.val)
    (hreopen_tw : row'.tw_at_far = false)
    (hreports : row'.reports = { row.reports with close := .Refused, pending := true })
    (hrx_edge : row'.recv.edge = row.recv.edge) (hrx_next : row'.recv.next = row.recv.next)
    (hrx_wf : RingWf (bufLaw laws) row'.recv_buffer)
    (htx_wf : RingWf (bufLaw laws) row'.send_buffer)
    (hrx_st : row'.recv_buffer.storage = row.recv_buffer.storage)
    (htx_st : row'.send_buffer.storage = row.send_buffer.storage)
    (hearly_rows : row'.early.rows = row.early.rows)
    (hsacked_rows : row'.sacked.rows = row.sacked.rows)
    (hearly_len : row'.early.len = 0#usize) (hsacked_len : row'.sacked.len = 0#usize)
    (hdef0 : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hcold' : ColdMaskSound row') (hnow' : row'.now.val ≤ s'.clock.val) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev1 : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    let ev2 : CallsEv Msg := .queueReport nm t .refused
    TcpTopInvPlus mem laws config key s' (l ++ [ev1, ev2]) (h ++ [.below b]) ∧
    r.At t [ev1, ev2] ∧
    OnTime r l [ev1, ev2] t t := by
  intro r t nm ev1 ev2
  have hRows := hRowsPlus.1
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hnot_tw : row.state ≠ .TimeWait := by rw [hsr]; nofun
  have hne_cl : row.state ≠ .Closed := by rw [hsr]; nofun
  have hph0 : phase inc.agreed inc.proto = .synReceived := by
    rw [hmatch0.phase_eq]; unfold rowPhase; rw [hsr]
  have hph_ne : phase inc.agreed inc.proto ≠ .start := by rw [hph0]; nofun
  have hrep_ph : Report.refused = TcpLayerTopDataArriveRst.resetReport inc.agreed inc.proto := by
    unfold TcpLayerTopDataArriveRst.resetReport; rw [hph0]; rfl
  obtain ⟨hRel', hAt, hOT⟩ := TcpLayerTopDataArriveRst.arrive_reset_step_rel
    (x := x) (m := m) (row' := row') (s' := s') (rep := .refused) (crep := .Refused) (now := now) (b := b)
    hrel hR hRows hNB hDue hslot hft hnot_tw hph_ne hcs_nm hmatch0 hrst hxt hb hfits hretRoute
    hdispatch hchallenge hrecv hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep hs'_adv
    hs'_dm hs'_da hs'_cnt hs'_other hs'_at hstate hgen howes hreset hadv_row hretrans_lim htimers
    hut_at hka_at hka_owed hrtt_cfg hut_ms hka_ms hidle hack_delay hchal hreopen_tw
    (Or.inr ⟨rfl, rfl⟩) hrep_ph hreports hrx_edge hrx_next hrx_wf htx_wf hrx_st htx_st
    hearly_rows hsacked_rows hearly_len hsacked_len hdef0 hcold' hnow'
  have hclk := hrel.clock_inv
  have ht_val : t = max now.val s.clock.val := by
    show (tcpHostForm config.receive_bytes key).clock l now = max now.val s.clock.val
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]; rw [← hclk.clock_eq]
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; exact Nat.le_max_right _ _
  have hne : x.d.action ≠ .process := by rw [hrst]; decide
  have hnc : crossingSynAck inc.proto x = false :=
    TcpLayerTopDataArriveRst.crossingSynAck_false_of_reset inc.proto x hrst
  let inc1 : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
  let inc2 : Inc Msg := { inc1 with own := inc1.own ++ [.entry (.report t .refused)] }
  let cs1 : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc1] else cs n
  let cs2 : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc2] else cs n
  have hent1 : entries inc1.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
  have hent2 : entries inc2.log = (entries inc.log ++ [.received x m]) ++ [.report t .refused] := by
    show entries (inc.carried ++ ((inc.own ++ [.entry (.received x m)]) ++ [.entry (.report t .refused)])) = _
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry,
      ← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
  have hproto1 : inc1.proto = inc.proto ++ [.received x] := by
    show proj (entries inc1.log) = proj (entries inc.log) ++ [.received x]
    rw [hent1, TcpLayerTopRowRecovery.proj_snoc_received]
  have hproto2 : inc2.proto = inc.proto ++ [.received x] := by
    show proj (entries inc2.log) = _
    rw [hent2]
    unfold proj; rw [List.filterMap_append]; simp [Entry.event?, TcpLayerTopRowRecovery.proj_snoc_received]
  have hend2 : ended inc2.proto = true := by
    rw [hproto2]; exact TcpLayerTopDataArriveRst.ended_snoc_reset inc.proto x hrst
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hR.1 nm hmatch0.in_names
  obtain ⟨net0, hnet0, hown_ok, htr0⟩ := hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have hflt_at : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro hiss_some
    have hwf0 := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have hs := hmatch0.snd_sync hft hlt
      rw [hs.2.1, hs.2.2.1, UInt32.toNat_sub]; simp only [TcpLayerArrive.ofNat32, Nat.reducePow]; omega
    · have heq_im : row.send.max.val = row.send.iss.val := by
        have := hwf0.2.1; have := hwf0.2.2.1; have := hwf0.2.2.2.1; omega
      have hnone := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto
        (hmatch0.unsent_syn_no_syns hft heq_im)
      rw [hnone] at hiss_some; cases hiss_some
  have htime_tr0 : ∀ y ∈ entries inc.log, y.time ≤ x.t := fun y hy => by
    rw [hxt]
    exact Nat.le_trans (TcpLayerTopDataRelOnTime.inc_entries_time_le_of_host_le hR
      hclk.host_time_le hmatch0.in_names inc hinc_mem y hy) hnow_le_t
  have htr1 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net0 0 tcpEndpointConfig
      inc.agreed (entries inc.log ++ [.received x m]) inc.start.isReopened := by
    have htime_p : ∀ last0, inc.proto.getLast? = some last0 → last0.time ≤ x.t := fun last0 hl0 => by
      rw [hxt]
      exact Nat.le_trans (TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le hR
        hclk.host_time_le hmatch0.in_names inc hinc_mem last0 (List.mem_of_getLast? hl0)) hnow_le_t
    have hports' := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx hR hmatch0.in_names
      hinc_mem ⟨hfits.1, hfits.2.1⟩
    have hss := hmatch0.state_sync hft
    have hvalid' := TcpLayerTopDataArriveRfcCore.validTraceUntimed_snoc_nonProcess_open htr0.2.2.2.2.1
      hmatch0.not_ended hmatch0.not_awaiting_rst hmatch0.not_pending_abort
      (by rw [hss.2.2.1, hsr]; simp) (by rw [hss.1, hsr]; rfl)
      hports' rfl htime_p hne hnc (hrecv net0 hnet0)
    exact TcpLayerTopDataArriveRfcCore.endpointTraceUntimed_snoc_nonProcess_open htr0
      hmatch0.no_pending_obl hmatch0.not_ended (by rw [hss.1, hsr]; rfl) hchallenge hph_ne htime_tr0
      hvalid' (hfits.2.2.trans (TcpLayerTopRecoverable.network_localAddress hnet0).symm)
      hretRoute hmatch0.no_abort_call hne hflt_at
  have hinc1_ok : inc1.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net0, hnet0, fun e0 he0 => ?_, by rwa [show entries inc1.toConn.log = _ from hent1]⟩
    simp only [inc1, List.mem_append, List.mem_singleton] at he0
    exact he0.elim (hown_ok e0) (fun h0 => h0 ▸ trivial)
  have htr2 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net0 0 tcpEndpointConfig
      inc.agreed ((entries inc.log ++ [.received x m]) ++ [.report t .refused]) inc.start.isReopened := by
    refine TcpLayerTopDataRfcReactTrace.endpointTraceUntimed_snoc_nonWireReact
      (Or.inr (Or.inr ⟨t, .refused, rfl⟩)) htr1
      (fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · have := htime_tr0 y hy; rwa [hxt] at this
        · simp only [List.mem_singleton] at hy; subst hy; exact Nat.le_refl t)
      (fun i hi_end => by
        have : i = (entries inc.log).length := by simp at hi_end; omega
        subst this
        refine ⟨fun _ _ _ _ => ⟨t, ?_⟩, fun _ _ hi _ => by simp at hi⟩
        rw [hrep_ph, List.take_left]; rfl)
      (fun i _ _ hi_end hi => by have : i = (entries inc.log).length := by simp at hi_end; omega; subst this; simp at hi)
      (fun i _ hi_end hi => by have : i = (entries inc.log).length := by simp at hi_end; omega; subst this; simp at hi)
      (fun i tu hi hlive hph => by
        have hlt : i < (entries inc.log).length := by
          have hlen := (List.getElem?_eq_some_iff.mp hi).1
          simp only [List.length_append, List.length_singleton] at hlen
          by_contra hge
          have hieq : i = (entries inc.log).length := by omega
          subst hieq; simp at hi
        rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hlive hph ⊢
        obtain ⟨_, hb0⟩ := hmatch0.no_pending_obl.2.2.2.2.1 i tu hi hlive hph
        exact ⟨by simp; omega, fun hq => by have := hb0 hq; simp; omega⟩)
      (fun i tu hi hut => by
        have hlt : i < (entries inc.log).length := by
          have hlen := (List.getElem?_eq_some_iff.mp hi).1
          simp only [List.length_append, List.length_singleton] at hlen
          by_contra hge
          have hieq : i = (entries inc.log).length := by omega
          subst hieq; simp at hi
        rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hut
        have := hmatch0.no_pending_obl.2.2.2.2.2.2.2.2.2.2.1 i tu hi hut; simp; omega)
      (fun i _ hi_end hi => by have : i = (entries inc.log).length := by simp at hi_end; omega; subst this; simp at hi)
      nofun nofun nofun nofun nofun
      (fun _ _ _ _ h0 => by injection h0 with _ h0; cases h0)
      (fun _ r0 hrep_eq => by
        injection hrep_eq with _ hr0; subst hr0
        refine Or.inr ⟨(entries inc.log).length, x, m, ?_, by simp, hrst, ?_⟩
        · have hlen : (entries inc.log ++ [Entry.received x m]).length = (entries inc.log).length + 1 := by simp
          rw [hlen]; exact TcpProtoSpec.inResponse_next _ _
        · rw [List.take_left]; exact hph0)
  have hinc2_ok : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net0, hnet0, fun e0 he0 => ?_, by rwa [show entries inc2.toConn.log = _ from hent2]⟩
    simp only [inc2, inc1, List.mem_append, List.mem_singleton] at he0
    rcases he0 with (he0 | rfl) | rfl
    · exact hown_ok e0 he0
    · trivial
    · trivial
  have hreop1 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc1]) :=
    TcpLayerTopDataArriveRst.incReopens_snoc_last_reset
      (by rw [← hcs_nm]; exact hrec_nm.2.2.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.2.1)
      hrst
      (fun net' hnet' => by
        obtain rfl := Option.some.inj (hnet0.symm.trans hnet')
        have h0 := htr1.2.2.2.2.1; rwa [TcpLayerTopRowRecovery.proj_snoc_received] at h0)
      (fun prev hprev e0 he0 => by
        rw [hxt]
        exact Nat.le_trans (TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le hR
          hclk.host_time_le hmatch0.in_names prev (by rw [hcs_nm]; exact List.mem_append_left _ hprev)
          e0 (List.mem_of_getLast? he0)) hnow_le_t)
  have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩]) cs1 :=
    TcpLayerTopDataArriveRfcCore.hostReads_snoc_conn_received hR hmatch0.in_names hcs_nm
      hmatch0.not_ended hph_ne
      (fun ev0 hev0 te hte => Nat.le_trans (hclk.host_time_le ev0 hev0 te hte) (by rw [hxt]; exact hnow_le_t))
      hinc1_ok hfits ⟨by rw [hrst]; decide, by rw [hrst]; decide⟩ hreop1 hdispatch
  have hcs2_fun : (fun n => if n = nm then init ++ [inc2] else cs1 n) = cs2 := by
    funext n; by_cases hn0 : n = nm <;> simp [cs2, cs1, hn0]
  have hR2 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev1, ev2])) cs2 := by
    have hlog_eq : toHostLog (l ++ [ev1, ev2]) =
        (toHostLog l ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩]) ++
        [.conn nm ⟨none, none, .entry (.report t .refused)⟩] := by
      rw [toHostLog_append]; simp [ev1, ev2, toHostLog, List.append_assoc]
    rw [hlog_eq, ← hcs2_fun]
    refine TcpLayerTopDataRfcReact.hostReads_snoc_conn_nonWireReact (nm := nm) (init := init) (last := inc1)
      (Or.inr (Or.inr ⟨t, .refused, rfl⟩)) hR1
      (by rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hmatch0.in_names)
      (by simp [cs1]) ?_ hinc2_ok ?_
    · intro ev0 hev0 te hte
      rcases List.mem_append.mp hev0 with hev0 | hev0
      · exact Nat.le_trans (hclk.host_time_le ev0 hev0 te hte) hnow_le_t
      · simp only [List.mem_singleton] at hev0; subst hev0
        simp only [HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hte
        rw [← hte, hxt]
    · show nextStart inc1.toConn ≠ .listen
      unfold nextStart
      rw [show inc1.toConn.proto = inc.proto ++ [.received x] from hproto1,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simp [hrst]
  have H : TcpLayerTopFrameHost.SlotStep mem laws s s' cs cs2 l [ev1, ev2] t at_ row row' init inc inc2 :=
    { slot := hslot, at_row := hs'_at, count := hs'_cnt, other := hs'_other,
      generation_eq := hgen, cs_nm := hcs_nm, cs'_nm := ite_eq_left rfl,
      cs'_other := fun n hn0 => ite_eq_right hn0,
      start_eq := rfl, pair_eq := rfl, carried_eq := rfl, agreed_eq := rfl,
      match0 := hmatch0,
      quiet := fun h0 hh0 => by
        simp only [ev1, ev2, toHostLog, List.mem_cons, List.not_mem_nil, or_false] at hh0
        rcases hh0 with rfl | rfl
        · exact ⟨_, rfl, rfl, by simp only [Ev.time, Entry.time]; exact congrArg some hxt⟩
        · exact ⟨_, rfl, rfl, rfl⟩,
      clk_le := by rw [hs'_clk]; exact Nat.le_max_right _ _,
      reports_owed := fun _ => hs'_rep }
  have hwf0 := hRows.slot_wf at_ row hslot
  have hfw0 := hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hlive_rst : row.reset = .None := hRows.live_no_reset at_ row hslot hne_cl
  have hsyns2 : crossingSyns inc2.proto = false →
      (∀ s1 ∈ ourSyns inc2.proto, ∀ s2 ∈ ourSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns inc2.proto, ∀ s2 ∈ peerSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    rw [hproto2, TcpLayerTopDataArriveRfcCore.crossingSyns_snoc_nonProcess _ _ hne,
      TcpLayerTopDataRfcRx.ourSyns_snoc_received,
      TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess _ _ hne hnc]
    exact hRows.all_syns_ws nm hmatch0.in_names inc hinc_mem
  have hnoListen2 : nextStart inc2.toConn ≠ .listen := by
    unfold nextStart
    rw [show inc2.toConn.proto = inc.proto ++ [.received x] from hproto2,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp [hrst]
  have hreopClean' : ∀ nm0 ∈ names (toHostLog (l ++ [ev1, ev2])), ∀ inc0 ∈ cs2 nm0,
      ∀ y m0, (inc0.start = .reopened ∧
        inc0.carried.getLast? = some (.entry (.received y m0))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro nm0 hnm0 inc0 hinc0 y m0 hcar
    have hnm_l := (TcpLayerTopFrameHost.names_after H nm0).mp hnm0
    rcases TcpLayerTopFrameHost.mem_cs' H hinc0 with ⟨rfl, hp⟩ | ⟨rfl, rfl⟩ | ⟨_, hold⟩
    · exact hRows.reopen_no_syn_data _ hnm_l inc0 (TcpLayerTopFrameHost.mem_init H hp) y m0 hcar
    · exact hRows.reopen_no_syn_data _ hnm_l inc hinc_mem y m0 hcar
    · exact hRows.reopen_no_syn_data _ hnm_l inc0 hold y m0 hcar
  have hlisClean' : ∀ nm0 ∈ names (toHostLog (l ++ [ev1, ev2])), ∀ inc0 ∈ cs2 nm0,
      nextStart inc0.toConn = .listen → proj (entries (startPrefix inc0.agreed inc0.log)) = [] := by
    intro nm0 hnm0 inc0 hinc0 hnl
    have hnm_l := (TcpLayerTopFrameHost.names_after H nm0).mp hnm0
    rcases TcpLayerTopFrameHost.mem_cs' H hinc0 with ⟨rfl, hp⟩ | ⟨rfl, rfl⟩ | ⟨_, hold⟩
    · exact hRows.listen_start_clean _ hnm_l inc0 (TcpLayerTopFrameHost.mem_init H hp) hnl
    · exact False.elim (hnoListen2 hnl)
    · exact hRows.listen_start_clean _ hnm_l inc0 hold hnl
  have hno_pend2 := TcpLayerTopDataArriveRst.noPendingEndpointObligations_snoc_reset_report
    tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened x m t .refused hrst hflt_at
    hmatch0.no_pending_obl
  have hno_four' : ¬ HasFourTuple row'.state := by rw [hstate]; exact id
  have hno_act' : ¬ ActiveRowInc mem laws s' cs2 (l ++ [ev1, ev2]) at_ row' inc2 :=
    fun ha => ha.2.1 hstate
  have hC : TcpLayerTopFrameHostRows.ChangedRows mem laws config key s' cs2 (l ++ [ev1, ev2]) at_ row' inc2 :=
    { cold_mask_sound := hcold'
      live_no_reset := fun hc => absurd hstate hc
      live_no_close_report := fun hc => absurd hstate hc
      est_fin_none := fun hc => absurd (hstate.symm.trans hc) nofun
      rx_shift_eq := by rw [hrx_st]; exact hRows.rx_shift_eq at_ row hslot
      retrans_limits_wf := by rw [hretrans_lim]; exact hRows.retrans_limits_wf at_ row hslot
      syn_una_iss_sync := fun hf => False.elim (hno_four' hf)
      ts_offset_sync := fun hf => False.elim (hno_four' hf)
      receive_shift_sync := fun hf => False.elim (hno_four' hf)
      pre_sync_clean := ⟨fun _ => by rw [hrx_edge, hrx_next]; exact hfw0.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun hl => absurd (hstate.symm.trans hl) nofun,
        fun hs => absurd (hstate.symm.trans hs) nofun⟩
      send_max_le_buf := fun hf => False.elim (hno_four' hf)
      reopen_no_syn_data := fun y m0 hcar =>
        hRows.reopen_no_syn_data _ hmatch0.in_names inc hinc_mem y m0 hcar
      listen_start_clean := fun hnl => False.elim (hnoListen2 hnl)
      all_syns_ws := hsyns2
      slot_wf := ⟨hrx_wf, htx_wf, by rw [hrx_st]; exact hwf0.2.2.1, by rw [htx_st]; exact hwf0.2.2.2.1,
        by rw [hearly_rows]; exact hwf0.2.2.2.2.1, by rw [hsacked_rows]; exact hwf0.2.2.2.2.2.1,
        TcpLayerTopCloseHelpers.runsInv_of_len_zero hsacked_len (by rw [hsacked_rows]; exact hwf0.2.2.2.2.2.2.1),
        TcpLayerTopCloseHelpers.runsInv_of_len_zero hearly_len (by rw [hearly_rows]; exact hwf0.2.2.2.2.2.2.2.1),
        by rw [hack_delay]; exact hwf0.2.2.2.2.2.2.2.2.1, hchal,
        by rw [hka_ms]; exact hwf0.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hut_ms]; exact hwf0.2.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hidle, hka_ms, hut_ms]; exact hwf0.2.2.2.2.2.2.2.2.2.2.2.2.1,
        fun _ => ⟨by rw [howes, hreset, hlive_rst], by rw [htimers]; rfl, hdef0⟩,
        fun hl => absurd (hstate.symm.trans hl) nofun,
        fun hf => False.elim (hno_four' hf)⟩
      closed_inc_ended := fun _ =>
        ⟨hend2, ⟨net0, hnet0, by rw [show entries inc2.toConn.log = _ from hent2]; exact htr2,
          by rw [hproto2]; exact TcpLayerTopDataArriveRst.owedReplies_snoc_reset inc.agreed inc.proto x hrst,
          by rw [hproto2]; exact TcpLayerTopDataArriveRfcCore.pendingAbort_snoc_rx inc.agreed inc.proto x,
          fun _ => hend2,
          by rw [show entries inc2.log = entries inc.log ++ [.received x m, .report t .refused] from by rw [hent2]; simp]; exact hno_pend2,
          fun _ => Or.inr hend2, fun _ => hend2,
          fun _ _ _ _ _ => Or.inr (Or.inr hend2), fun _ _ _ _ _ _ _ => Or.inr hend2⟩,
          TcpLayerTopDataRelOnTime.closed_inc_ended_timed_of_rowsInv hRel'.clock_inv hR2
            hreopClean' hlisClean' ((TcpLayerTopFrameHost.names_after H nm).mpr hmatch0.in_names)
            (by simp [cs2]) hend2⟩
      reopen_saved_sync := fun ha => False.elim (hno_act' ha) }
  have hPairs : TcpLayerTopFrameHost.ChangedPairs mem s' at_ row' :=
    { unique_tcb := fun _ _ _ _ hf1 _ => False.elim (hno_four' hf1)
      unique_listen_left := fun _ _ _ _ hl1 _ => absurd (hstate.symm.trans hl1) nofun
      unique_listen_right := fun _ _ _ _ _ hl2 => absurd (hstate.symm.trans hl2) nofun }
  have hRows' := TcpLayerTopFrameHostRows.rowsInv_after H hR hRows hR2 hRel'.clock_inv hC hPairs
  have hNB' : NotBeforeInv mem laws s' cs2 (l ++ [ev1, ev2]) :=
    TcpLayerTopFrameHostDue.notBefore_after H hRows hNB
      { rto_floor := fun ha => False.elim (hno_act' ha)
        persist_floor := fun ha => False.elim (hno_act' ha)
        persist_at_una := fun ha => False.elim (hno_act' ha)
        time_wait_exact := fun ha => False.elim (hno_act' ha)
        time_wait_only := fun _ => ⟨by rw [htimers]; rfl, hreopen_tw⟩
        user_timeout_valid := fun h0 => absurd hut_at h0
        idle_positive_and_eligible := fun h0 => absurd (by rw [htimers]; rfl) h0
        idle_deadlines_exact := ⟨by rw [htimers, hka_at, hut_at]; unfold conn.Timers.NONE; simp,
          fun _ => hka_owed,
          fun _ => ⟨hka_at, hut_at, hka_owed⟩,
          fun _ => ⟨by unfold keepAliveDeadline; rw [hka_at, hstate]; simp,
                    by unfold userTimeoutDeadline; rw [hut_at, hstate]; simp⟩⟩
        rtt_min_floor := by rw [hrtt_cfg]; exact hNB.rtt_min_floor at_ row hslot
        timers_wake_eq := by rw [htimers]; unfold conn.Timers.NONE; simp }
  have hDue' : DueInv mem laws s' cs2 (l ++ [ev1, ev2]) :=
    TcpLayerTopFrameHostDue.due_after H hRows hDue
      { owed_conn_replies := fun ha => False.elim (hno_act' ha)
        active_open_syn_due := fun ha => False.elim (hno_act' ha)
        ack_deadline_armed := fun _ _ ha => False.elim (hno_act' ha)
        unacked_rto_armed := fun _ ha => False.elim (hno_act' ha)
        zwp_armed := fun _ ha => False.elim (hno_act' ha)
        fin_queued_progress := fun ha => False.elim (hno_act' ha)
        fin_queued_ready := fun ha => False.elim (hno_act' ha)
        unsent_progress := fun ha => False.elim (hno_act' ha)
        pending_reset_tracked := fun h0 => absurd (hreset.trans hlive_rst) h0 }
  have hRec' : RecordsInv laws s' cs2 :=
    TcpLayerTopRowsInvPlusClose.recordsInv_arrive_reset hRowsPlus.2 hs'_cnt hs'_other hslot hs'_at hstate
      (fun n hn0 => ite_eq_right hn0)
  exact ⟨⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue,
    ⟨cs2, hR2, ⟨hRows', hRec'⟩, hNB', hDue'⟩, hRel'.no_wire_close, hRel'.open_first⟩, hAt, hOT⟩

/-- `TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out` upgraded with `RecordsStep`
via `TcpLayerTopRowsInvPlusProc.arrive_process_step_records`. -/
theorem arrive_process_step_records_of_out
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {rest : List (CallsEv Msg)} {urg : Option Nat}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hout : TcpLayerTopDataGeneralGo.ProcOut mem laws config key s' cs l
      ((tcpHostForm config.receive_bytes key).clock l now) at_ row row' init inc x m rest inc' urg)
    (hs'_clk : s'.clock.val = max now.val s.clock.val)
    (hs'_owed : s'.owed = s.owed) (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len) (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = (s.reports_owed || row.reports.pending || row'.reports.pending))
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask) (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    (hrecords : RowRecords (runsLaw laws) row inc → RowRecords (runsLaw laws) row' inc')
    (hkept : ReopenKept row row') :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let es := TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m :: rest
    TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
    r.At t es ∧ OnTime r l es t t ∧
    RecordsStep mem laws config key s cs s' (l ++ es) := by
  have hclk_t : (tcpHostForm config.receive_bytes key).clock l now = max now.val s.clock.val := by
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes key).latest l = s.clock.val :=
      hrel.clock_inv.clock_eq.symm
    change max now.val ((tcpHostForm config.receive_bytes key).latest l) = max now.val s.clock.val
    rw [hlat]
  refine TcpLayerTopRowsInvPlusProc.arrive_process_step_records
    (cs' := Function.update cs (slotRecordId at_ row) (init ++ [inc'])) (init := init) (urg := urg)
    hrel hR hRows hNB hDue hslot hft hcs_nm hmatch0 hout.time hb hout.rest_internal ?_ hout.rest_urgent
    (by simp) (fun n hn => by simp [Function.update, hn]) hout.reads hout.carried hout.syns
    hout.acks hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da
    hs'_cnt hs'_other hs'_at hout.gen hout.ends hout.not_closed hout.not_listen
    (by rw [hs'_clk, ← hclk_t]; exact hout.now_le) hout.deferred hout.reports_none hout.reports_some
    hout.advice hout.ok hrecords hkept
  intro hnone e he r0 hr
  obtain ⟨n, hn, -⟩ := hout.rest_reports e he r0 hr
  rw [hnone] at hn; cases hn

end HostStepPlusHelpers

#print axioms rowRecovery_synRecv_nonProc
#print axioms rowReads_synRecv_nonProc
#print axioms rowRecords_synRecv_nonProc
#print axioms rowRecords_synRecv_rstInc
#print axioms nonProcExtra_of_sr_run
#print axioms nonProcExtra_of_unsent_run
#print axioms TakenArriveOblPlus.toArriveOblPlus
#print axioms close_step_plus
#print axioms endNext_step_plus
#print axioms synRecv_connRst_step_plus
#print axioms synRecv_nonProcess_step_plus
#print axioms synRecv_reset_step_plus
#print axioms arrive_process_step_records_of_out

end TcpLayerTopRowsInvPlusArriveSynRecv
