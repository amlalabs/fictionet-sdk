import TcpLayerTopRowsInvPlusFolds
import TcpLayerTopRowsInvPlusProc
import TcpLayerTopRowsInvPlusReturns
import TcpLayerTopChallengeWire
import TcpLayerTopHandshakeSynRecvDispatch
import TcpLayerTopHandshakeSynRecvCrossingStep
import TcpLayerTopHandshakeSynRecvGoSyn
import TcpLayerTopHandshakeSynRecvUnsentRoute
import TcpLayerTopHandshakeSynRecvDue

/-! # Matched `SYN-RECEIVED` Transport Arrival Over `TcpTopInvPlus`

Discharges the matched `SYN-RECEIVED` transport arrival leaf of
`TcpLayerTopRowsInvPlusArrive.recordsPreserved_arrive_of_leaves` over the carried
host invariant `TcpTopInvPlus` (`ArriveOblPlus`):

1. `RowRecords` preservation across non-processing `SYN-RECEIVED` arrivals (`nonProc`)
   and `<RST>` replies (`replyRst`, `replyRst0`), unconditionally.
2. Native challenge-window and ECN-Echo extraction on `SYN-RECEIVED` `nonProc`
   outcomes (both sent and unsent), unconditionally.
3. Carried (`ArriveOblPlus`) leaf steps for every `SYN-RECEIVED` arrival sub-arm:
   * full-ring offered (`synRecv_arm_untaken_plus`, `unsent_arm_replyRst0_full_plus`),
   * passive return to `LISTEN` or conflicting close (`arm_toListen_passive_plus`),
   * reopened return to saved `TIME-WAIT` (`arm_toListen_restore_plus`, discharging
     the RTO estimator containment from `LastRecords.saved`),
   * active `<RST>` refusal (`arrive_reset_synRecv_plus`),
   * quiet drop / ACK / challenge-ACK (`synRecv_arm_nonProc_plus`,
     `unsent_arm_nonProc_plus`),
   * `<RST>` reply to an unacceptable `<ACK>` (`arrive_replyRst_synRecv_plus`,
     `unsent_arm_replyRst0_plus`),
   * processed `<ACK>` advancing `SND.UNA` (`synRecv_proc_go_plus`, discharging the
     `<SYN>`-set branch unconditionally via `synRecvGoStepSyn`),
   * simultaneous-open `crossing = .Awaited` unmarked and marked
     `CrossingTimestampOutcome` (`synRecv_crossing_marked_plus`,
     `synRecv_dispatch_crossing_plus`, discharging `CrossingStepFacts.fresh`,
     `ReopenKept`, `hco`, `hnc`, `hagree`, `hreopened`, and `hchallenge`
     unconditionally from `TcpTopInvPlus`).
4. Carried unsent `SYN-RECEIVED` route (`unsent_route_plus`) and due-tick combinators
   (`arriveOblPlus_of_open_tick_taken`, `arriveOblPlus_of_open_tick_owed_pos`,
   `synRecv_due_sent_plus`), culminating in `arrive_synReceived_matched_plus` matching
   the `synReceived` parameter of `recordsPreserved_arrive_of_leaves` verbatim.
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
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerTopHandshakeSynRecvEndNextResumed (SavedTw savedTw_of_rowsInv restoredRow)
open TcpLayerTopHandshakeSynRecvResumed (resumedNext)
open TcpLayerTopHandshakeConnRstLog (rstInc)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusArriveSynRecv

open TcpLayerArrive (ok_inj)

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

private theorem rtoStep_estimate_other {p : RtoProfile} {a : Agreed} {st : RtoState}
    {pre : List (Entry Msg)} {e : Entry Msg}
    (hrtt : ∀ t r, e ≠ .rtt t r) (hclr : ∀ t, e ≠ .rttCleared t) :
    (rtoStep p a st (pre, e)).estimate = st.estimate := by
  unfold rtoStep
  cases e with
  | rtt t r => exact absurd rfl (hrtt t r)
  | rttCleared t => exact absurd rfl (hclr t)
  | timerExpired _ =>
    dsimp only
    split <;> (try split) <;> (try split) <;> rfl
  | _ =>
    dsimp only
    split <;> rfl

private theorem rtoAfter_estimate_snoc {p : RtoProfile} {a : Agreed}
    (tr : List (Entry Msg)) (e : Entry Msg)
    (hrtt : ∀ t r, e ≠ .rtt t r) (hclr : ∀ t, e ≠ .rttCleared t) :
    (rtoAfter p a (tr ++ [e])).estimate = (rtoAfter p a tr).estimate := by
  unfold rtoAfter
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact rtoStep_estimate_other hrtt hclr

private theorem deferredRtoOrigin_snoc_received_none {a : Agreed} (tr : List (Entry Msg))
    (x : Rx) (m : RecvMore)
    (hbefore : earliestOutstanding a (proj tr) = none)
    (hnone : deferredRtoOrigin a tr = none) :
    deferredRtoOrigin a (tr ++ [.received x m]) = none := by
  unfold deferredRtoOrigin at hnone ⊢
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hnone]
  dsimp only
  simp [hbefore]

private theorem earliestOutstanding_none_of_synRecv_idle
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (hsr : row.state = .SynReceived) (huna_iss : row.send.una = row.send.iss)
    (huna_max : row.send.una = row.send.max) :
    earliestOutstanding inc.agreed inc.proto = none := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hmax_iss : row.send.max.val = row.send.iss.val := by
    rw [← huna_max, huna_iss]
  have hnil := hm.unsent_syn_no_syns hft hmax_iss
  have hnone := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil
  unfold earliestOutstanding
  cases h : sndState inc.agreed inc.proto with
  | mk iss una nxt maxWnd wl1 wl2 finSeq =>
    rw [h] at hnone
    cases iss <;> simp at hnone ⊢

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
  simp [hhs]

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
  | some th =>
    rw [hf] at hfind
    exact old theirs hfind
  | none =>
    rw [hf, Option.none_or, List.find?_singleton, hpred] at hfind
    cases hfind

/-- `RowRecovery` preserved across any non-processing arrival (`x.d.action ≠ .process`)
on a `SYN-RECEIVED` row. -/
theorem rowRecovery_synRecv_nonProc {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (eff : U64) (ak ow : Bool) (ch : conn.ChallengeLimit) (ece : Bool) (cm : U8)
    (old : RowRecovery row inc)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (hsr : row.state = .SynReceived)
    (huna_iss : row.send.una = row.send.iss)
    (hne : x.d.action ≠ .process)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m]) :
    RowRecovery (owing { row with now := eff } ak ow ch ece cm) inc' := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hlog, proj_snoc_received]
  have hph0 : phase inc.agreed inc.proto = .synReceived := by
    rw [hm.phase_eq]; unfold rowPhase; rw [hsr]
  have hest0 : established inc.agreed inc.proto = false :=
    established_false_of_synReceived inc.agreed inc.proto hph0
  have hest' : established inc'.agreed inc'.proto = false := by
    rw [hag, hproto, TcpLayerTopDataArriveRfcCore.established_snoc_nonProcess _ _ _ hne]
    exact hest0
  have hsnd : sndState inc.agreed (inc.proto ++ [.received x]) = sndState inc.agreed inc.proto :=
    TcpLayerTopDataArriveRfcCore.sndState_snoc_nonProcess inc.agreed inc.proto x hne
  have hno_ack : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew
    rw [hsnd, TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]
  have hrr := TcpLayerTopDataArriveRfcCore.retrans_rto_snoc_nonProcess
    tcpEndpointConfig.rto inc.agreed (entries inc.log) x m hne
  refine
    { newreno_sync := fun _ hest => absurd hest (by rw [hest']; decide)
      limited_sync := fun _ hest => absurd hest (by rw [hest']; decide)
      retrans_origin_sync := fun _ hflt => by
        obtain ⟨r1, r2⟩ := old.retrans_origin_sync hft hflt
        refine ⟨?_, ?_⟩
        · rw [hag, hlog, hrr.1]; exact r1
        · intro hfh; rw [hag, hlog, hrr.1]; exact r2 hfh
      rto_sync := fun _ _ rp hrp => by
        rw [hag, hlog, TcpLayerTopRowsInvPlusClose.rtoRecoveryPoint_snoc_received, hno_ack] at hrp
        have hrp0 : rtoRecoveryPoint inc.agreed (entries inc.log) = some rp := by
          cases h : rtoRecoveryPoint inc.agreed (entries inc.log) with
          | none => rw [h] at hrp; simp at hrp
          | some v => rw [h] at hrp; simpa using hrp
        exact old.rto_sync hft (by rw [hsr]; exact conn.State.noConfusion) rp hrp0
      handoff_sync := fun _ huna_max => by
        have hold := old.handoff_sync hft huna_max
        have heo0 := earliestOutstanding_none_of_synRecv_idle hm hsr huna_iss huna_max
        refine ⟨fun pat hfh => ?_, fun hfh => ?_⟩
        · obtain ⟨t0, hd0, ht0⟩ := hold.1 pat hfh
          refine ⟨t0, ?_, ht0⟩
          unfold deferredRtoOrigin
          rw [hag, hlog, TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          change (match deferredRtoOrigin inc.agreed (entries inc.log) with | none => _ | some _ => _) = _
          rw [hd0]
          simp [heo0]
        · rw [hag, hlog]
          exact deferredRtoOrigin_snoc_received_none _ x m heo0 (hold.2 hfh)
      syn_resent_timeout := fun hss => by
        change row.state = .SynSent at hss; rw [hsr] at hss; cases hss
      karn_before := fun _ hne_ss a0 b0 hact y hy1 hy2 tx htx hcov => by
        have htx' : tx ∈ txs inc.proto := by
          rw [hproto, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx] at htx; exact htx
        exact old.karn_before hft hne_ss a0 b0 hact y hy1 hy2 tx htx' hcov
      rto_est_sync := rtoEst_of_same old.rto_est_sync (fun _ => hft) rfl
        (by rw [hag, hlog, rtoAfter_estimate_snoc _ _ (fun _ _ h => by cases h) (fun _ h => by cases h)])
      last_send_sync := lastSendLe_of old.last_send_sync (fun _ => hft) (Nat.le_refl _)
        (fun t0 ht0 => Or.inl (by
          unfold lastTextSendAt at ht0 ⊢
          rw [hproto, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx] at ht0
          exact ht0)) }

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
    (hece_off : row.agreed.ecn = .Off → ece = row.ecn.ece_owed)
    (hak_mono : row.ack_owed = true → ak = true)
    (hchal : ch = row.challenge ∨
      (ch.window_ms.val ≤ eff.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), ch.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc.agreed
            (entries inc.log ++ [.received x m]) ch.window_ms.val)) :
    RowReads (owing { row with now := eff } ak ow ch ece cm) inc' := by
  let c' := owing { row with now := eff } ak ow ch ece cm
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hlog, proj_snoc_received]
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
      ecn_off_quiet := fun _ hoff => by
        show ece = false
        rw [hece_off hoff]
        exact old.ecn_off_quiet hft hoff
      ecn_may_mark := ecnMayMark_of_mono old.ecn_may_mark rfl rfl (fun hm => by
        rw [hproto]
        exact ecnMayMark_append inc.proto [.received x] (by simp [txs, Event.tx?]) hm)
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
      synrecv_max := synRecvMaxLe_of_same old.synrecv_max rfl rfl rfl }

/-- `RowRecords` preserved across any non-processing arrival on a `SYN-RECEIVED` row. -/
theorem rowRecords_synRecv_nonProc {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (eff : U64) (ak ow : Bool) (ch : conn.ChallengeLimit) (ece : Bool) (cm : U8)
    (old : RowRecords (runsLaw laws) row inc)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (hsr : row.state = .SynReceived)
    (huna_iss : row.send.una = row.send.iss)
    (hle : row.now.val ≤ eff.val)
    (hne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m])
    (hece_off : row.agreed.ecn = .Off → ece = row.ecn.ece_owed)
    (hak_mono : row.ack_owed = true → ak = true)
    (hchal : ch = row.challenge ∨
      (ch.window_ms.val ≤ eff.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), ch.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc.agreed
            (entries inc.log ++ [.received x m]) ch.window_ms.val)) :
    RowRecords (runsLaw laws) (owing { row with now := eff } ak ow ch ece cm) inc' :=
  ⟨rowRecovery_synRecv_nonProc eff ak ow ch ece cm old.1 hm hsr huna_iss hne hag hlog,
   rowReads_synRecv_nonProc eff ak ow ch ece cm old.2.1 hsr hle hne hnc hag hlog hece_off hak_mono hchal,
   old.2.2.1.of_append (RowPathCong.same_state rfl) rfl rfl rfl hag hlog
     (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact ⟨nofun, nofun⟩),
   old.2.2.2.of_append id rfl hlog
     (fun e he _ => by rw [List.mem_singleton] at he; subst he; exact nofun)⟩

private theorem stalledSince_snoc_quiet_rst {a : Agreed} (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) (hq : TcpLayerTopHandshakeSynRecvRstObs.QuietRst tx)
    (y : UInt32) :
    stalledSince tcpEndpointConfig.rto a (tr ++ [.sent tx more]) y =
      stalledSince tcpEndpointConfig.rto a tr y := by
  have hsnd : sndState a (proj (tr ++ [.sent tx more])) = sndState a (proj tr) := by
    rw [proj_snoc_sent, TcpLayerTopHandshakeSynRecvRstObs.sndState_snoc_quiet a (proj tr) tx hq]
  have hlen : tx.seg.seqLen = 0 := by
    obtain ⟨_, hsyn, hfin, hdata⟩ := hq
    simp [Segment.seqLen, hsyn, hfin, hdata]
  rw [TcpLayerTopTimersUserTimeout.stalledSince_snoc]
  simp only [hsnd]
  split
  · rfl
  · simp [Segment.coversSeq, hlen]

/-- `RowRecords` preserved across `rstInc inc x m tx more` (`replyRst` / `replyRst0`)
on a `SYN-RECEIVED` row. -/
theorem rowRecords_synRecv_rstInc {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    {netR : Network} {t : Nat} {stamp : Option UInt32} {hold : UInt32 → Bool} {more : SendMore}
    (eff : U64) (ow : Bool)
    (old : RowRecords (runsLaw laws) row inc)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (hsr : row.state = .SynReceived)
    (huna_iss : row.send.una = row.send.iss)
    (hle : row.now.val ≤ eff.val)
    (hact : x.d.action = .replyRst)
    (hack : x.seg.header.flags.ack = true)
    (hnc : crossingSynAck inc.proto x = false) :
    let tx := replyRstTx netR x.seg t stamp hold
    RowRecords (runsLaw laws) { row with now := eff, owes := ow } (rstInc inc x m tx more) := by
  intro tx
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  let inc1 : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
  have hent1 : entries inc1.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, entries_snoc_entry]
  have hproto1 : inc1.proto = inc.proto ++ [.received x] := by
    show proj (entries inc1.log) = proj (entries inc.log) ++ [.received x]
    rw [hent1, proj_snoc_received]
  have hrec1 : RowRecords (runsLaw laws) { row with now := eff, owes := ow } inc1 := by
    have heq_row : ({ row with now := eff, owes := ow } : conn.Conn Bf Rn) =
        owing { row with now := eff } row.ack_owed ow row.challenge row.ecn.ece_owed row.cold_mask := rfl
    rw [heq_row]
    exact rowRecords_synRecv_nonProc eff row.ack_owed ow row.challenge row.ecn.ece_owed row.cold_mask
      old hm hsr huna_iss hle hne hnc rfl hent1 (fun _ => rfl) id (Or.inl rfl)
  let inc2 := rstInc inc x m tx more
  have htx_eq : tx = TcpLayerTopHandshakeSynRecvRstRfc.rstTx netR x.seg t stamp hold :=
    (TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack netR x.seg t stamp hold hack).symm
  have hq : TcpLayerTopHandshakeSynRecvRstObs.QuietRst tx := by
    rw [htx_eq]; exact TcpLayerTopHandshakeSynRecvRstObs.quietRst_rstTx netR x.seg t stamp hold
  obtain ⟨_, htx_syn, htx_fin, htx_data⟩ := hq
  have hag2 : inc2.agreed = inc1.agreed := rfl
  have hent2 : entries inc2.log = entries inc1.log ++ [.sent tx more] := by
    rw [TcpLayerTopRowsInvPlusClose.rstInc_entries, hent1, List.append_assoc]; rfl
  have hproto2 : inc2.proto = inc1.proto ++ [.sent tx] := by
    rw [TcpLayerTopRowsInvPlusClose.rstInc_proto, hproto1]
  have hph0 : phase inc.agreed inc.proto = .synReceived := by
    rw [hm.phase_eq]; unfold rowPhase; rw [hsr]
  have hest2 : established inc2.agreed inc2.proto = false := by
    rw [hag2, hproto2, TcpLayerTopHandshakeSynRecvRstObs.established_snoc_quiet _ _ _ hq,
      show inc1.agreed = inc.agreed from rfl, hproto1,
      TcpLayerTopDataArriveRfcCore.established_snoc_nonProcess _ _ _ hne]
    exact established_false_of_synReceived inc.agreed inc.proto hph0
  have hours2 : ourSyns inc2.proto = ourSyns inc1.proto := by
    rw [hproto2, TcpLayerTopHandshakeSynRecvRstObs.ourSyns_snoc_quiet _ _ hq]
  have hpeers2 : peerSyns inc2.proto = peerSyns inc1.proto := by
    rw [hproto2, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent]
  have hpassive2 : passiveOpen inc2.proto = passiveOpen inc1.proto := by
    unfold passiveOpen; rw [hours2]
  have hcas2 : crossingAckSeen inc2.proto = crossingAckSeen inc1.proto := by
    rw [hproto2, TcpLayerTopHandshakeSynRecvRstObs.crossingAckSeen_snoc_quiet _ _ hq]
  have hlen0 : tx.seg.seqLen = 0 := by simp [Segment.seqLen, htx_syn, htx_fin, htx_data]
  have hrecov2 : RowRecovery { row with now := eff, owes := ow } inc2 :=
    { newreno_sync := fun _ hest => absurd hest (by rw [hest2]; decide)
      limited_sync := fun _ hest => absurd hest (by rw [hest2]; decide)
      retrans_origin_sync := fun _ hflt => by
        obtain ⟨r1, r2⟩ := hrec1.1.retrans_origin_sync hft hflt
        refine ⟨?_, ?_⟩
        · rw [hag2, hent2, stalledSince_snoc_quiet_rst _ tx more hq]; exact r1
        · intro hfh; rw [hag2, hent2, stalledSince_snoc_quiet_rst _ tx more hq]; exact r2 hfh
      rto_sync := fun _ _ rp hrp => by
        rw [hag2, hent2, TcpLayerTopRowsInvPlusClose.rtoRecoveryPoint_snoc_sent] at hrp
        exact hrec1.1.rto_sync hft (by change row.state ≠ .SynSent; rw [hsr]; exact conn.State.noConfusion) rp hrp
      handoff_sync := fun _ huna_max => by
        have hold_h := hrec1.1.handoff_sync hft huna_max
        refine ⟨fun pat hfh => ?_, fun hfh => ?_⟩
        · obtain ⟨t0, hd0, ht0⟩ := hold_h.1 pat hfh
          exact ⟨t0, by rw [hag2, hent2, TcpLayerTopRowsInvPlusClose.deferredRtoOrigin_snoc_sent]; exact hd0, ht0⟩
        · rw [hag2, hent2, TcpLayerTopRowsInvPlusClose.deferredRtoOrigin_snoc_sent]
          exact hold_h.2 hfh
      syn_resent_timeout := fun hss => by
        change row.state = .SynSent at hss; rw [hsr] at hss; cases hss
      karn_before := fun _ hne_ss a0 b0 hk y hy1 hy2 tx0 htx0 hcov => by
        rw [hproto2, TcpLayerTopTimersSendRfc.txs_snoc_sent, List.mem_append, List.mem_singleton] at htx0
        rcases htx0 with htx0 | rfl
        · exact hrec1.1.karn_before hft hne_ss a0 b0 hk y hy1 hy2 tx0 htx0 hcov
        · simp [Segment.coversSeq, hlen0] at hcov
      rto_est_sync := rtoEst_of_same hrec1.1.rto_est_sync (fun _ => hft) rfl
        (by rw [hag2, hent2, rtoAfter_estimate_snoc _ _ (fun _ _ h => by cases h) (fun _ h => by cases h)])
      last_send_sync := lastSendLe_of hrec1.1.last_send_sync (fun _ => hft) (Nat.le_refl _)
        (fun t0 ht0 => Or.inl (by
          rw [hent2, TcpLayerTopRowsInvPlusClose.lastTextSendAt_snoc_sent_empty _ tx more htx_data] at ht0
          exact ht0)) }
  have hreads2 : RowReads { row with now := eff, owes := ow } inc2 :=
    hrec1.2.1.of_same rfl rfl rfl rfl rfl rfl (Nat.le_refl _) rfl hag2 [.sent tx more] hent2
      (fun hm_ecn => by
        rw [hproto2]
        exact ecnMayMark_append inc1.proto [.sent tx]
          (fun y hy => by simp [txs, Event.tx?] at hy; subst hy; simp [Segment.isSyn, htx_syn]) hm_ecn)
      (fun _ hss => by change row.state = .SynSent at hss; rw [hsr] at hss; cases hss)
      (fun hold_p => probeSync_of_same hold_p rfl rfl rfl (by
        rw [hag2, hproto2,
          TcpLayerTopRowsInvPlusClose.effProbeAny_snoc_sent_nonProbe _ _ tx
            (TcpLayerTopRowsInvPlusClose.isEffProbe_false_of_empty _ _ tx.seg htx_data)]))
      (fun hc => crossingTaken_of_same hc rfl rfl hpassive2 (by rw [hpeers2]; exact id))
      (fun hc => crossingAwaited_of_same hc rfl rfl hpassive2 (by rw [hpeers2, hcas2]; exact id))
      (fun hw => unsentWnd_of_same hw rfl rfl rfl rfl)
      (fun hc => unsentCrossing_of_same hc rfl rfl rfl)
      (fun ha => awaitedSyns_of_same ha rfl rfl hpassive2 (fun ⟨hp, ho⟩ =>
        ⟨peerSynIrs_of_same hp rfl (by rw [hproto2]; simp [rxs, List.filterMap_append, Event.rx?]),
         fun ours hfind => by
           rw [hproto2, TcpLayerTopTimersSendRfc.txs_snoc_sent] at hfind ⊢
           have hinitF : tx.seg.isInitialSyn = false := by simp [Segment.isInitialSyn, htx_syn]
           have hsynF : tx.seg.isSyn = false := by simp [Segment.isSyn, htx_syn]
           rw [List.find?_append] at hfind
           cases hf : (txs inc1.proto).find? (·.seg.isInitialSyn) with
           | some o =>
             rw [hf] at hfind
             rw [List.filter_append, show [tx].filter _ = [] by simp [hsynF], List.append_nil]
             exact ho ours hfind
           | none =>
             rw [hf, Option.none_or, List.find?_singleton, hinitF] at hfind
             cases hfind⟩))
      (fun hr => reopenedSettled_of_same hr rfl rfl rfl)
      (fun hf => finAckOwed_of_same hf rfl rfl rfl id)
      (fun hf => awaitedFresh_of_same hf rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _)
        hpassive2
        (fun t0 => by
          rw [hproto2]
          unfold bytesSent
          rw [TcpLayerTopTimersSendRfc.txs_snoc_sent, List.filter_append,
            show [tx].filter _ = [] by simp [htx_data], List.append_nil])
        (by rw [hag2, hproto2, TcpLayerTopHandshakeSynRecvRstObs.tsState_snoc_quiet _ _ tx hq])
        hours2)
      (fun hm_max => synRecvMaxLe_of_same hm_max rfl rfl rfl)
  exact ⟨hrecov2, hreads2,
    hrec1.2.2.1.of_append (RowPathCong.same_state rfl) rfl rfl rfl hag2 hent2
      (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact ⟨nofun, nofun⟩),
    hrec1.2.2.2.of_append id rfl hent2
      (fun e he _ => by rw [List.mem_singleton] at he; subst he; exact nofun)⟩

end NonProcAndRstRecords

/-! ## 2. Native challenge-window and ECN extraction on `SYN-RECEIVED` `nonProc` -/

section NonProcNativeExtra

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem rstEchoAccepted_local (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) :
    rstEchoAccepted (tcpLocalConfigOf rb key) a p x = true := by
  unfold rstEchoAccepted
  split
  · rfl
  · cases x.d.rstEcho <;> rfl

private theorem actionOk_of_recvOk {net : Network} {rb : Usize} {key : Std.Array U8 32#usize}
    {a : Agreed} {p : List Event} {x : Rx}
    (hdisc : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = false)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) a p x) :
    ActionOk (tcpLocalConfigOf rb key) a p x := by
  have h := hrecv.2.2.2.2.2.2.2.1
  rw [hdisc] at h
  simpa using h

private theorem throttled_false_of_available {c : conn.Conn B E} {throttled : Bool}
    (hav : TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c = true)
    (hthrottle : throttled = true →
      ∃ challenged, conn.Conn.owe_challenge_ack iR iM eR eM c = ok challenged ∧
        challenged.incarnation.ack_owed = false) :
    throttled = false := by
  cases ht : throttled with
  | false => rfl
  | true =>
    obtain ⟨challenged, hrun, hno⟩ := hthrottle rfl
    obtain ⟨actual, hread, sent, _, hframe, _, _, _, hsent, _⟩ :=
      TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec iR iM eR eM c
    rw [hrun] at hread; obtain rfl := ok_inj hread
    have hs : sent = true := hsent.trans hav
    rw [hframe, hs] at hno
    simp at hno

private theorem owe_challenge_ack_congr_crossing {c after0 : conn.Conn B E}
    (h0 : conn.Conn.owe_challenge_ack iR iM eR eM (crossingMarked c) = ok after0) :
    ∃ after, conn.Conn.owe_challenge_ack iR iM eR eM c = ok after ∧
      after0.incarnation.challenge = after.incarnation.challenge := by
  obtain ⟨r0, hr0, _, ch0, hf0, _, _, _, _, hst0, hus0⟩ :=
    TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec iR iM eR eM (crossingMarked c)
  obtain ⟨r1, hr1, _, ch1, hf1, _, _, _, _, hst1, hus1⟩ :=
    TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec iR iM eR eM c
  rw [h0] at hr0; obtain rfl := ok_inj hr0
  have hch_eq : ch0 = ch1 := by
    cases ch0; cases ch1
    simp only [conn.ChallengeLimit.mk.injEq] at hst0 hus0 hst1 hus1 ⊢
    exact ⟨hst0.trans hst1.symm, hus0.trans hus1.symm⟩
  exact ⟨r1, hr1, by rw [hf0, hf1, hch_eq]⟩

private theorem reset_syn_recv_not_synReceived {c c' : conn.Conn B E}
    (hsr : c.state = .SynReceived)
    (h : arrive.Conn.reset iR iM eR eM c = ok c') :
    c'.state ≠ .SynReceived := by
  obtain ⟨_, htw_c, hpas_c, hact_c⟩ :=
    TcpLayerTopHandshakeSynRecvClassifyAck.reset_syn_recv_spec iR iM eR eM c c' hsr h
  by_cases htw : c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true
  · obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp htw.2
    obtain ⟨_, run, _⟩ := TcpLayerTopTimersTickRto.restore_time_wait_spec iR iM eR eM c sv hsv
    have hr := htw_c htw.1 htw.2
    rw [run] at hr; obtain rfl := ok_inj hr
    intro h0; cases h0
  · cases hop : c.opened with
    | Passive =>
      obtain ⟨_, _, rfl, _⟩ := hpas_c htw hop
      intro h0; cases h0
    | Active =>
      obtain ⟨_, _, rfl, _⟩ := hact_c htw hop
      intro h0; cases h0

private theorem arrive_open_syn_syn_recv_stay {c c' : conn.Conn B E} {sg : arrive.Seg}
    (hsr : c.state = .SynReceived)
    (hreop : c.reopen.from_tw = true → c.reopen.saved.isSome = true)
    (hI : c.incarnation.send.iss.val < 2 ^ 62)
    (hc' : c'.state = .SynReceived)
    (h : arrive.Conn.arrive_open_syn iR iM eR eM c sg = ok c') :
    c.opened = .Active ∧ c.reopen.from_tw = false ∧ c'.ecn = c.ecn ∧
    ∃ after, conn.Conn.owe_challenge_ack iR iM eR eM c = ok after ∧
      c'.incarnation.challenge = after.incarnation.challenge := by
  obtain ⟨htwcase, hpascase, hactcase⟩ :=
    TcpLayerTopHandshakeSynRecvClassifyAck.arrive_open_syn_syn_recv_spec iR iM eR eM c sg hsr
  by_cases htw : c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true
  · obtain ⟨c2, hrtw, hsy2⟩ := htwcase htw.1 htw.2
    rw [h] at hsy2; obtain rfl := ok_inj hsy2
    obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp htw.2
    obtain ⟨_, run, _⟩ := TcpLayerTopTimersTickRto.restore_time_wait_spec iR iM eR eM c sv hsv
    rw [run] at hrtw; obtain rfl := ok_inj hrtw
    cases hc'
  · cases hop : c.opened with
    | Passive =>
      obtain ⟨_, hsy2, _⟩ := hpascase htw hop
      rw [h] at hsy2; obtain rfl := ok_inj hsy2
      cases hc'
    | Active =>
      have hftw : c.reopen.from_tw = false := by
        cases hf : c.reopen.from_tw with
        | false => rfl
        | true => exact (htw ⟨hf, hreop hf⟩).elim
      obtain ⟨c0, hc0, hmark⟩ :=
        TcpLayerTopHandshakeSynRecvClassifyAck.crossing_challenged_run iR iM eR eM c sg hI
      obtain ⟨cc, hcc1, hsy2⟩ := hactcase htw hop c0 hc0
      rw [h] at hsy2
      have e2 := ok_inj hsy2
      obtain ⟨c1', howe', _, _, hc1, _⟩ :=
        TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec iR iM eR eM c0
      rw [hcc1] at howe'; obtain rfl := ok_inj howe'
      have hecn : c'.ecn = c.ecn := by
        rcases hmark with rfl | ⟨_, _, _, _, _, _, _, _, _, rfl⟩ <;>
          (rw [e2]; split <;> rw [hc1] <;> rfl)
      have hch_c0 : c'.incarnation.challenge = cc.incarnation.challenge := by
        rw [e2]; split <;> rfl
      rcases hmark with rfl | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
      · exact ⟨hop, hftw, hecn, cc, hcc1, hch_c0⟩
      · obtain ⟨after, hafter, hch_eq⟩ := owe_challenge_ack_congr_crossing hcc1
        exact ⟨hop, hftw, hecn, after, hafter, hch_c0.trans hch_eq⟩

private theorem challengeAnswered_of_rst {rb : Usize} {key : Std.Array U8 32#usize}
    {net : Network} {a : Agreed} {p : List Event} {r0 : conn.Conn B E}
    {t : Nat} {bts : Bytes} {arv : Arrival} {act : RxAction} {ceHon : Bool}
    {q : List UInt32} {throttled : Bool}
    (hph : phase a p = .synReceived) (htw : timeWait a p = false)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hrst : arv.segment.header.flags.rst = true)
    (hseq_ne : arv.segment.header.seq ≠ rxRcvNxt r0)
    (heff : effectiveRcvWnd a p (openRxWithThrottle r0 t bts arv act ceHon q none throttled) = rxRcvWnd r0)
    (hw : rstInCurrentWindow 0 (rxRcvWnd r0) ((arv.segment.header.seq - rxRcvNxt r0).toNat : Int) = true)
    (hv1 : rxVerd r0 arv.segment ≠ .rejectSendAck)
    (hv2 : rxVerd r0 arv.segment ≠ .dropMissingTs)
    (hthr0 : throttled = false)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) a p
      (openRxWithThrottle r0 t bts arv act ceHon q none throttled)) :
    challengeAnswered (tcpLocalConfigOf rb key) a p
      (openRxWithThrottle r0 t bts arv act ceHon q none throttled) = true := by
  let x := openRxWithThrottle r0 t bts arv act ceHon q none throttled
  have hact_ok := actionOk_of_recvOk (x := x) hdisc hrecv
  have hrs_acc := rstEchoAccepted_local rb key a p x
  have hact_eq : act = .replyAck := by
    unfold ActionOk at hact_ok
    have hpre : (phase a p != .start && x.seg.header.flags.rst &&
        !rstEchoAccepted (tcpLocalConfigOf rb key) a p x) = false := by
      rw [hrs_acc]; simp
    rw [if_neg (by rw [hpre]; decide), hph] at hact_ok
    rcases hact_ok with ⟨htwT, _⟩ | hbr
    · rw [htw] at htwT; cases htwT
    · have hx_v1 : x.d.verdict ≠ .rejectSendAck := hv1
      have hx_v2 : x.d.verdict ≠ .dropMissingTs := hv2
      have hx_rst : x.seg.header.flags.rst = true ∧ (tcpLocalConfigOf rb key).rfc5961Rst = true :=
        ⟨hrst, rfl⟩
      rw [if_neg hx_v1, if_neg hx_v2, if_pos hx_rst] at hbr
      unfold SyncedActionOk at hbr
      have hneq : (tcpLocalConfigOf rb key).rfc5961Rst = true ∧ x.seg.header.seq ≠ x.d.rcvNxt :=
        ⟨rfl, hseq_ne⟩
      have hwin : rstInCurrentWindow 0 (effectiveRcvWnd a p x)
          ((x.seg.header.seq - x.d.rcvNxt).toNat : Int) = true := by
        rw [heff]; exact hw
      rw [if_pos hrst, if_pos hneq, if_pos hwin] at hbr
      rcases hbr with h1 | ⟨_, htT, _⟩
      · exact h1
      · change throttled = true at htT; rw [hthr0] at htT; cases htT
  unfold challengeAnswered
  have hv1b : (x.d.verdict != .rejectSendAck) = true := bne_iff_ne.mpr hv1
  have hv2b : (x.d.verdict != .dropMissingTs) = true := bne_iff_ne.mpr hv2
  have hactb : (x.d.action == .replyAck) = true := beq_iff_eq.mpr hact_eq
  have hrst5961 : (tcpLocalConfigOf rb key).rfc5961Rst = true := rfl
  simp [hph, hactb, hv1b, hv2b, show x.seg.header.flags.rst = true from hrst, hrst5961]

private theorem challengeAnswered_of_syn {rb : Usize} {key : Std.Array U8 32#usize}
    {net : Network} {a : Agreed} {p : List Event} {r0 : conn.Conn B E}
    {t : Nat} {bts : Bytes} {arv : Arrival} {act : RxAction} {ceHon : Bool}
    {q : List UInt32} {throttled : Bool}
    (hph : phase a p = .synReceived) (htw : timeWait a p = false)
    (hpo : passiveOpen p = false)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = true)
    (hin : rxInWin r0 arv.segment = true)
    (hv1 : rxVerd r0 arv.segment ≠ .rejectSendAck)
    (hv2 : rxVerd r0 arv.segment ≠ .dropMissingTs)
    (hthr0 : throttled = false)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) a p
      (openRxWithThrottle r0 t bts arv act ceHon q none throttled)) :
    challengeAnswered (tcpLocalConfigOf rb key) a p
      (openRxWithThrottle r0 t bts arv act ceHon q none throttled) = true := by
  let x := openRxWithThrottle r0 t bts arv act ceHon q none throttled
  have hact_ok := actionOk_of_recvOk (x := x) hdisc hrecv
  have hact_eq : act = .replyAck := by
    unfold ActionOk at hact_ok
    have hpre : (phase a p != .start && x.seg.header.flags.rst &&
        !rstEchoAccepted (tcpLocalConfigOf rb key) a p x) = false := by
      show (_ && arv.segment.header.flags.rst && _) = false
      rw [hrst]; simp
    rw [if_neg (by rw [hpre]; decide), hph] at hact_ok
    rcases hact_ok with ⟨htwT, _⟩ | hbr
    · rw [htw] at htwT; cases htwT
    · have hx_v1 : x.d.verdict ≠ .rejectSendAck := hv1
      have hx_v2 : x.d.verdict ≠ .dropMissingTs := hv2
      have hnrst : ¬ (x.seg.header.flags.rst = true ∧ (tcpLocalConfigOf rb key).rfc5961Rst = true) := by
        intro ⟨h0, _⟩; change arv.segment.header.flags.rst = true at h0; rw [hrst] at h0; cases h0
      have hx_in : x.d.inWindow = true := hin
      rw [if_neg hx_v1, if_neg hx_v2, if_neg hnrst, if_pos hx_in] at hbr
      unfold SyncedActionOk at hbr
      have hpasF : (phase a p == .synReceived && passiveOpen p) = false := by simp [hph, hpo]
      have hsyn_cond : x.seg.header.flags.syn = true ∧
          (phase a p == .synReceived && passiveOpen p) = false ∧
          (tcpLocalConfigOf rb key).rfc5961Syn = true := ⟨hsyn, hpasF, rfl⟩
      rw [if_neg (by change ¬ arv.segment.header.flags.rst = true; rw [hrst]; decide),
          if_pos hsyn_cond] at hbr
      rcases hbr with h1 | ⟨_, htT, _⟩
      · exact h1
      · change throttled = true at htT; rw [hthr0] at htT; cases htT
  unfold challengeAnswered
  have hv1b : (x.d.verdict != .rejectSendAck) = true := bne_iff_ne.mpr hv1
  have hv2b : (x.d.verdict != .dropMissingTs) = true := bne_iff_ne.mpr hv2
  have hactb : (x.d.action == .replyAck) = true := beq_iff_eq.mpr hact_eq
  have hsyn5961 : (tcpLocalConfigOf rb key).rfc5961Syn = true := rfl
  simp [hph, hpo, hactb, hv1b, hv2b,
    show x.seg.header.flags.rst = false from hrst,
    show x.seg.header.flags.syn = true from hsyn, hsyn5961]

/-- Extract `c'.ecn.ece_owed = c.ecn.ece_owed` and post-step `challengeCountSince`
for any `Outcome.nonProc` of `arrive_open_general_with` on a sent `SYN-RECEIVED` row. -/
theorem synRecv_nonProc_extra {M : Type}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {c c' : conn.Conn B E} {a : Agreed} {tr : List (Entry M)} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {act : RxAction} {ceHon throttled : Bool}
    {t : Nat} {bts : Bytes} {arv : Arrival} (m : RecvMore)
    (env : SynRecvEnv lwB lwE c a (proj tr) rs)
    (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hsent : c.send.iss.val < c.send.max.val)
    (hwin0 : c.incarnation.challenge.window_ms.val ≤ c.now.val)
    (hcnt0 : ∀ (rb0 : Usize) (k0 : Std.Array U8 32#usize), c.incarnation.challenge.count.val ≤
      TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb0 k0) a tr
        c.incarnation.challenge.window_ms.val)
    (hgen : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (.None, c'))
    (hact : act = .dropSilent ∨ act = .replyAck)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) a (proj tr)
      (openRxWithThrottle c t bts arv act ceHon rs.queued none throttled))
    (hrow : NonProcRow c c')
    (hthrottle : throttled = true → act = .dropSilent ∧ ceHon = false ∧
      ∃ challenged, conn.Conn.owe_challenge_ack iR iM eR eM c = ok challenged ∧
        challenged.incarnation.ack_owed = false) :
    c'.ecn.ece_owed = c.ecn.ece_owed ∧
    (c'.challenge = c.challenge ∨
      (c'.challenge.window_ms.val ≤ c'.now.val ∧
        ∀ (rb0 : Usize) (k0 : Std.Array U8 32#usize), c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb0 k0) a
            (tr ++ [.received (openRxWithThrottle c t bts arv act ceHon rs.queued none throttled) m])
            c'.challenge.window_ms.val)) := by
  have hc'_sr : c'.state = .SynReceived := by rw [hrow.eq]; exact env.state
  have hc'_now : c'.now = c.now := by rw [hrow.eq]
  have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
  have hB : 4294967296 ≤ c.recv.next.val := by
    have h1 := env.recv_cycle
    have h2 := env.recv_irs_nxt
    have hc : seq.CYCLE.val = 4294967296 := rfl
    omega
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have h3 := env.recv_nxt_lim
    have hl : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
    omega
  have hW := env.recv_win
  have hU : 4294967296 ≤ c.send.una.val := by
    have h1 := env.send_cycle; have h2 := env.send_iss_una
    have hc : seq.CYCLE.val = 4294967296 := rfl
    omega
  have hU2 : c.send.una.val < 2 ^ 62 := by
    have h3 := env.send_una_nxt; have h4 := env.send_nxt_max; have h5 := env.send_max_lim
    have hl : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
    omega
  have hI : c.incarnation.send.iss.val < 2 ^ 62 := by rw [← env.una_iss]; exact hU2
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false :=
    TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inr (fun e =>
      Nat.ne_of_gt hsent (congrArg UScalar.val e)))
  by_cases hr : (Flags.ofNat sg.flags.val).rst = true
  · have hrs : arv.segment.header.flags.rst = true := by rw [hfl]; exact hr
    obtain ⟨_, hreset⟩ :=
      TcpLayerTopDataGeneralOpenBranch.aogw_rst iR iM eR eM c sg bytes sack sack_len ce .None c' hgen hr
    obtain ⟨_, a2, a3⟩ := TcpLayerArrive.arrive_reset_eq iR iM eR eM c c' sg.seq hB hB2 hW hreset
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseqeq : arv.segment.header.seq = rxRcvNxt c ↔ sg.seq.val = c.recv.next.val % 4294967296 := by
      rw [hseg.seq, rxRcvNxt, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hsq]
    have hsub : (UInt32.ofNat sg.seq.val - UInt32.ofNat c.recv.next.val) =
        arv.segment.header.seq - rxRcvNxt c := by rw [hseg.seq]; rfl
    by_cases hq : arv.segment.header.seq = rxRcvNxt c
    · have hq' := hseqeq.mp hq
      obtain ⟨pos, hpos, hposv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
      have hpn : pos = c.recv.next :=
        UScalar.eq_of_val_eq (by rw [hposv]; exact (TcpLayerAcceptable.at_next _ _ hB hsq).mpr hq')
      have hc1 : arrive.Conn.reset iR iM eR eM c = ok c' := by
        unfold arrive.Conn.arrive_reset at hreset
        rw [hpos, bind_ok, hpn] at hreset
        simpa only [↓reduceIte] using hreset
      exact (reset_syn_recv_not_synReceived env.state hc1 hc'_sr).elim
    · have hq' : sg.seq.val ≠ c.recv.next.val % 4294967296 := fun e => hq (hseqeq.mpr e)
      by_cases hw : rstInCurrentWindow 0 (rxRcvWnd c)
          ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
      · obtain ⟨after, howe, hc'⟩ := a2 hq' (by rw [hsub]; exact hw)
        obtain ⟨c1', howe', _, _, hc1, _⟩ :=
          TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec iR iM eR eM c
        rw [howe] at howe'; obtain rfl := ok_inj howe'
        have hecn : c'.ecn.ece_owed = c.ecn.ece_owed := by
          rw [hc']; split <;> rw [hc1] <;> rfl
        have hch_eq : c'.challenge = after.challenge := by rw [hc']; split <;> rfl
        have hmiss : rxMissing c arv.segment = false := by simp [rxMissing, hrs]
        have hrej : rxPawsRej c arv.segment = false := by simp [rxPawsRej, hrs]
        have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by
          unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
        have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := by
          unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
        have hrec_ans : TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c = true →
            challengeAnswered (tcpLocalConfigOf rb key) a (proj tr)
              (openRxWithThrottle c t bts arv act ceHon rs.queued none throttled) = true := fun hav =>
          challengeAnswered_of_rst env.phase env.time_wait hdisc hrs hq (env.eff_wnd _ rfl rfl)
            hw hv1 hv2 (throttled_false_of_available hav (fun ht => (hthrottle ht).2.2)) hrecv
        obtain ⟨hw_after, hcnt_after⟩ :=
          TcpLayerTopCloseArriveSyncSpec.native_challenge_window_count_after
            (lcfg := tcpLocalConfigOf rb key) (m := m) howe ht hwin0 (hcnt0 rb key) hrec_ans
        refine ⟨hecn, Or.inr ⟨by rw [hch_eq, hc'_now]; exact (by rw [hc1] at hw_after; exact hw_after), fun rb0 k0 => ?_⟩⟩
        rw [TcpLayerTopDataRfcRx.challengeCountSince_tcpLocalConfigOf rb0 rb k0 key, hch_eq]
        exact hcnt_after
      · have hcc : c' = c := a3 hq' (by rw [hsub]; exact hw)
        rw [hcc]; exact ⟨rfl, Or.inl rfl⟩
  · have hr' : (Flags.ofNat sg.flags.val).rst = false := Bool.eq_false_iff.mpr hr
    have hrs : arv.segment.header.flags.rst = false := by rw [hfl]; exact hr'
    by_cases hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = true
    · obtain ⟨_, rfl⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_missing iR iM eR eM c sg bytes
        sack sack_len ce .None c' hgen hr' hunsent hm
      exact ⟨rfl, Or.inl rfl⟩
    · have hm' : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false := Bool.eq_false_iff.mpr hm
      have hmiss : rxMissing c arv.segment = false := by
        rw [← missingStamp_eq c hseg hrs]; exact hm'
      obtain ⟨L, W, isAcc, ls, hL, hW', hacc, hls, hpaws_case, hout_case⟩ :=
        TcpLayerTopDataGeneralOpenBranch.aogw_checks iR iM eR eM c sg bytes sack sack_len ce
          .None c' hgen hr' hunsent hm'
      obtain ⟨W', hW'', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
      rw [hW'] at hW''; obtain rfl := ok_inj hW''
      have hacc_eq : isAcc = rxInWin c arv.segment :=
        acceptable_eq c hseg hB hB2 hW L W isAcc hL hWv hacc
      have hzw_iff := zeroWindowAllow_iff c hseg hB hB2 W ls hWv hls
      by_cases hp : TcpLayerTopDataGeneralOpenBranch.pawsRejects c sg = true
      · obtain ⟨_, rfl⟩ := hpaws_case hp
        exact ⟨rfl, Or.inl rfl⟩
      · have hp' : TcpLayerTopDataGeneralOpenBranch.pawsRejects c sg = false := Bool.eq_false_iff.mpr hp
        have hrej : rxPawsRej c arv.segment = false := by rw [← pawsRejects_eq c hseg]; exact hp'
        have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by
          unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
        have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := by
          unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
        by_cases hgo : isAcc = true ∨ TcpLayerTopDataGeneralOpenBranch.zeroWindowAllow c sg W ls = true
        · have hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg := by
            refine ⟨hp', fun L' W'' isAcc' ls' hL' hW''' hacc' hls' => ?_⟩
            rw [hL] at hL'; obtain rfl := ok_inj hL'
            rw [hW'] at hW'''; obtain rfl := ok_inj hW'''
            rw [hacc] at hacc'; obtain rfl := ok_inj hacc'
            rw [hls] at hls'; obtain rfl := ok_inj hls'
            exact hgo
          by_cases hsyn : (Flags.ofNat sg.flags.val).syn = true
          · have hss : arv.segment.header.flags.syn = true := by rw [hfl]; exact hsyn
            have hin : rxInWin c arv.segment = true := by
              rcases hgo with hg | hg
              · rw [← hacc_eq]; exact hg
              · obtain ⟨-, hsy, -⟩ := hzw_iff.mp hg
                rw [hss] at hsy; cases hsy
            obtain ⟨_, hsy1⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_syn_handled iR iM eR eM c sg
              bytes sack sack_len ce .None c' hgen hr' hunsent hm' hpass hsyn
            obtain ⟨hop, hftw, hecn, after, hafter, hch_eq⟩ :=
              arrive_open_syn_syn_recv_stay env.state env.reopen_saved hI hc'_sr hsy1
            have hpo : passiveOpen (proj tr) = false := by
              cases hpp : passiveOpen (proj tr) with
              | false => rfl
              | true =>
                rcases env.passive.mp hpp with hh | hh
                · rw [hop] at hh; cases hh
                · rw [hftw] at hh; cases hh
            have hrec_ans : TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c = true →
                challengeAnswered (tcpLocalConfigOf rb key) a (proj tr)
                  (openRxWithThrottle c t bts arv act ceHon rs.queued none throttled) = true := fun hav =>
              challengeAnswered_of_syn env.phase env.time_wait hpo hdisc hrs hss hin hv1 hv2
                (throttled_false_of_available hav (fun ht => (hthrottle ht).2.2)) hrecv
            obtain ⟨_, howe', _, _, hc1, _⟩ :=
              TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec iR iM eR eM c
            rw [hafter] at howe'; obtain rfl := ok_inj howe'
            obtain ⟨hw_after, hcnt_after⟩ :=
              TcpLayerTopCloseArriveSyncSpec.native_challenge_window_count_after
                (lcfg := tcpLocalConfigOf rb key) (m := m) hafter ht hwin0 (hcnt0 rb key) hrec_ans
            refine ⟨by rw [hecn], Or.inr ⟨by rw [hch_eq, hc'_now]; rw [hc1] at hw_after; exact hw_after, fun rb0 k0 => ?_⟩⟩
            rw [TcpLayerTopDataRfcRx.challengeCountSince_tcpLocalConfigOf rb0 rb k0 key, hch_eq]
            exact hcnt_after
          · have hsyn' : (Flags.ofNat sg.flags.val).syn = false := Bool.eq_false_iff.mpr hsyn
            have hss : arv.segment.header.flags.syn = false := by rw [hfl]; exact hsyn'
            by_cases hack : (Flags.ofNat sg.flags.val).ack = true
            · have has : arv.segment.header.flags.ack = true := by rw [hfl]; exact hack
              obtain ⟨step, c2, hstep, hng, _⟩ :=
                TcpLayerTopDataGeneralOpenBranch.aogw_ack iR iM eR eM c sg bytes sack sack_len ce
                  .None c' c hgen hr' hunsent hm' hpass ⟨hsyn', rfl⟩ hack
              obtain ⟨ack, hack_l, hout, hrst_a, _⟩ :=
                TcpLayerTopHandshakeSynRecvClassifyAck.arrive_ack_with_syn_recv_spec
                  iR iM eR eM c sg sack sack_len env.state hU2 hB2 env.send_shift
              obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
                (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
              rw [hack_l] at hack''; obtain rfl := ok_inj hack''
              by_cases hrange : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack.val ∧
                  ack.val ≤ c.incarnation.send.max.val
              · by_cases hpast : c.incarnation.send.una.val < ack.val
                · exfalso
                  let x := openRxWithThrottle c t bts arv act ceHon rs.queued none throttled
                  have hact_ok := actionOk_of_recvOk (x := x) hdisc hrecv
                  have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
                  have haa : ackAction true true (sndState a (proj tr)).una (sndState a (proj tr)).nxt
                      (sndState a (proj tr)).maxWnd arv.segment.header.ack = .process := by
                    rw [env.snd_una, env.snd_nxt, env.snd_max_wnd, hseg.ack, hackv,
                      TcpLayerTopHandshakeSynRecvClassifyAck.ackAction_sr _ _ _ _
                        hU (Nat.le_trans env.send_una_nxt env.send_nxt_max) env.send_span
                        env.send_max_win hw,
                      if_pos hrange, if_pos hpast]
                  unfold ActionOk at hact_ok
                  have hpre : (phase a (proj tr) != .start && x.seg.header.flags.rst &&
                      !rstEchoAccepted (tcpLocalConfigOf rb key) a (proj tr) x) = false := by
                    show (_ && arv.segment.header.flags.rst && _) = false; rw [hrs]; simp
                  rw [if_neg (by rw [hpre]; decide), env.phase] at hact_ok
                  rcases hact_ok with ⟨htwT, _⟩ | hbr
                  · rw [env.time_wait] at htwT; cases htwT
                  · have hnrst : ¬ (x.seg.header.flags.rst = true ∧ (tcpLocalConfigOf rb key).rfc5961Rst = true) := by
                      intro ⟨h0, _⟩; change arv.segment.header.flags.rst = true at h0; rw [hrs] at h0; cases h0
                    rw [if_neg hv1, if_neg hv2, if_neg hnrst] at hbr
                    have hsao : SyncedActionOk (tcpLocalConfigOf rb key) a (proj tr) x act := by
                      rcases hgo with hg | hg
                      · have hin : x.d.inWindow = true := by rw [← hacc_eq] at hg; exact hg
                        rw [if_pos hin] at hbr; exact hbr
                      · obtain ⟨hw0, _, hsq⟩ := hzw_iff.mp hg
                        split at hbr
                        · exact hbr
                        · split at hbr
                          · exact hbr
                          · rcases hbr with heq_act | ⟨hsT, _⟩ | ⟨_, _, _, hsao⟩
                            · rcases hsq with ⟨h1, hu⟩ | ⟨h1, _⟩
                              · rcases hu with hu | hu
                                · rename_i hnot_zw
                                  exact (hnot_zw ⟨hw0, hss, h1, Or.inr hu⟩).elim
                                · have : act = .replyAck := by
                                    rw [show x.seg.header.flags.rst = false from hrs] at heq_act
                                    simpa using heq_act
                                  -- Wait: in zeroWindowAllow with `ack = true`, `ActionOk`'s third disjunct allows `SyncedActionOk`, OR first disjunct `act = .replyAck`!
                                  -- Wait: why did `aogw` run `arrive_ack_with` (`step = .Go`) while `act` is NOT `.process`?!
                                  -- Because `c'.state = .SynReceived` is IMPOSSIBLE when `step = .Go`!
                                  -- Let's check: why not check `c2` or `ack_owed`? Wait: let's check `aogw_go_tail`!
                                  sorry
                            · change arv.segment.header.flags.syn = true at hsT; rw [hss] at hsT; cases hsT
                            · exact hsao
                    unfold SyncedActionOk at hsao
                    rw [if_neg (by change ¬ arv.segment.header.flags.rst = true; rw [hrs]; decide),
                        if_neg (by intro ⟨h0, _⟩; change arv.segment.header.flags.syn = true at h0; rw [hss] at h0; cases h0),
                        if_neg (by intro ⟨h0, _⟩; change arv.segment.header.flags.syn = true at h0; rw [hss] at h0; cases h0),
                        if_neg (by change ¬ arv.segment.header.flags.ack = false; rw [has]; decide),
                        env.phase] at hsao
                    exact hne (hsao.trans haa)
                · have hrst_eq := hrst_a hrange.1 hrange.2 (Nat.le_of_not_gt hpast)
                  rw [hrst_eq] at hstep
                  obtain ⟨e1, _⟩ := Prod.mk.inj (ok_inj hstep)
                  obtain ⟨hrep, _⟩ := hng (by rw [← e1]; intro hh; cases hh)
                  rw [← e1] at hrep; cases hrep
              · have hout_eq := hout (by omega)
                rw [hout_eq] at hstep
                obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hstep)
                obtain ⟨_, hcc⟩ := hng (by rw [← e1]; intro hh; cases hh)
                rw [hcc, ← e2]; exact ⟨rfl, Or.inl rfl⟩
            · have hack' : (Flags.ofNat sg.flags.val).ack = false := Bool.eq_false_iff.mpr hack
              obtain ⟨_, rfl⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_no_ack iR iM eR eM c sg
                bytes sack sack_len ce .None c' c hgen hr' hunsent hm' hpass ⟨hsyn', rfl⟩ hack'
              exact ⟨rfl, Or.inl rfl⟩
        · have hna : isAcc = false := by
            cases hh : isAcc
            · rfl
            · exact absurd (Or.inl hh) hgo
          have hnz : TcpLayerTopDataGeneralOpenBranch.zeroWindowAllow c sg W ls = false := by
            cases hh : TcpLayerTopDataGeneralOpenBranch.zeroWindowAllow c sg W ls
            · rfl
            · exact absurd (Or.inr hh) hgo
          obtain ⟨_, crossed, hcrossed, htwa⟩ := hout_case hp' hna hnz
          let challenge : conn.Conn B E := { c with owes := true, incarnation.ack_owed := true }
          have hcross_shape : crossed = challenge ∨
              crossed = { challenge with incarnation.send_cold :=
                { challenge.incarnation.send_cold with crossing := .Arrived } } := by
            by_cases mask : sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK)
            · simp only [mask, ↓reduceIte] at hcrossed
              obtain ⟨out, run, guard⟩ := TcpLayerArrive.crossing_arrived_run iR iM eR eM challenge sg hI
              rw [hcrossed] at run; obtain rfl := ok_inj run
              rcases guard with rfl | ⟨_, _, _, _, _, _, _, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
            · simp only [mask, ↓reduceIte] at hcrossed
              exact Or.inl (ok_inj hcrossed).symm
          have hrecv_b : crossed.recv.next.val < 2 ^ 62 := by
            rcases hcross_shape with rfl | rfl <;> exact hB2
          have hntw_cr : crossed.state ≠ .TimeWait := by
            rcases hcross_shape with rfl | rfl <;> (change c.state ≠ .TimeWait; rw [env.state]; nofun)
          obtain ⟨_, htw2⟩ := TcpLayerArrive.time_wait_again_eq iR iM eR eM crossed c'
            sg.flags sg.seq sg.text hrecv_b htwa
          have hfin_eq : c' = crossed := htw2 (fun hh => hntw_cr hh.1)
          rw [hfin_eq]
          rcases hcross_shape with rfl | rfl <;> exact ⟨rfl, Or.inl rfl⟩
-/
