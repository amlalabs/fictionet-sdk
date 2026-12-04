import TcpLayer.Lemmas.Row.Reads.Frame
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok
import TcpLayer.Lemmas.Row.DeferredOrigin.Native
import TcpLayer.Lemmas.Row.Recovery
import TcpLayer.Lemmas.RowsInvPlus.Timers
import TcpLayer.Lemmas.RowsInvPlus.Returns
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
/-! # TcpLayerTopTimersTickDeferredReceipt: probes, RTO stall and count for a waiting deferred handoff -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickLogParts (awaitsAt_append_conns names_subset_append)
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose idleKept_fields ne_closed_of_ft
  ne_listen_of_ft)
open TcpLayerTopTimersTickCalmTail (slotInv_tick_tail tick_ack_cases)
open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_frame closeEvs_prs closeEntry_time
  closeEntry_quiet toHostLog_closeEvs)
open TcpLayerTopTimersTickCloseRel (closeEntries closeEntries_close proj_closeEntries
  tick_close_rel_with_timing)
open TcpLayerTopTimersTickCloseSlot (slotInv_closed)
open TcpLayerTopTimersTickCloseRow (tick_premises bumped_le coldTx_close_row coldRx_close_row
  ringWf_cleared runsInv_cleared)
open TcpLayerTopTimersTickCloseR2Row (idle_kept_shape coldMaskSound_r2_cleared
  coldMaskSound_clearLimitedTransmit tick_tail_closed)
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond timerCloseEntries
  proj_timerCloseEntries endpointTraceUntimed_and_noPending_append_timer_close
  validTraceUntimed_snoc_closed)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  endpointTraceUntimed_and_noPending_snoc_aux)
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersTickRto (clearLimitedTransmit rtoExpiryCount rtoExpiryCount_of_eligible)
open TcpLayerTopTimersTickRtoShape (RtoR2Hit RtoR1Due idleKept_more)
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit R1Marked TwDue tick_tail_stopped
  marked_restore_saved)
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq r1Hit_of_r2Hit)
open TcpLayerTopTimersTickReturnReads (endInc endInc_eq csEnd closedTL)
open TcpLayerTopTimersTickReturnEnded (retEntries retAll retAll_close retEntries_quiet
  retEntries_time proj_retEntries proto_endInc)
open TcpLayerTopTimersTickReturnListenStep (listenOf retEvs)
open TcpLayerTopTimersTickReturnListenClose (closedOf)
open TcpLayerTopTimersTickReturnListenLog (listenAfter)
open TcpLayerTopTimersTickReturnTwSlot (twOf twOf_of_marked)
open TcpLayerTopTimersTickReturnTwClose (saved_restore_of_slot saved_ends_of_slot)
open TcpLayerTopTimersTickEcnShape (TickEcnRelease cong_clean_of_row tick_ecn_deferred_due
  ended_of_nextStart_listen)
open TcpLayerTopTimersTickEcnRfc (ecn_release_deadlines)
open TcpLayerTopTimersTickRtoOk (TickRowRecordsAfter TickRowRecords TickDeferredDue
  TickHeldDeferred DeferredDeadlineDue SelectedTickReceipt TickDeferredReceipt
  backoffKept backoff_log_kept listen_sync_backoff ack_timer_unacked_backoff
  karn_sync_backoff reopenBody_backoff)
open TcpLayerTopTimersTickRelOut (TickRowOut tick_row_out_of_due backToListen_same
  tickFrame_of_slotUpdate slotSome_of_slotUpdate stateClosed_iff)
open TcpLayerTopTimersTickReturnOut (tick_frame_of_run)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerTopHandshakeSynRecvResumed (resumedNext resumedNext_entryTimes incOk_resumedNext)
open TcpLayerTopHandshakeSynRecvEndNextRestoreSlot (incReopens_last_pair)
open TcpLayerTopHandshakeSynRecvEndNextResumed (SavedTw)
open TcpLayerTopHandshakeSynRecvSettle (ListenConflict settle_listen_keep_spec
  settle_listen_close_spec)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopRowsInvPlus (RowRecords LastRecords RecordsInv SavedEst ReopenKept)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickDeferredReceipt

/-! ## Section 1: Pure RFC & `RowMatchesInc` readback for waiting deferred handoffs -/

section DeferredRfc

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

theorem not_outstanding_of_earliest_none (a : Agreed) (p : List Event) (y : UInt32)
    (hnone : earliestOutstanding a p = none) :
    outstanding (sndState a p) y = false := by
  cases ho : outstanding (sndState a p) y with
  | false => rfl
  | true =>
    unfold outstanding at ho
    rw [Bool.and_eq_true] at ho
    by_cases heq : (sndState a p).una = (sndState a p).nxt
    · have h2 := ho.2
      rw [heq, UInt32.sub_self] at h2
      simp [TcpLayerAcceptable.inRange32_eq] at h2
    · simp [earliestOutstanding, ho.1, heq] at hnone

private theorem u32_sub_toNat_zero_iff (a b : UInt32) : (a - b).toNat = 0 ↔ a = b := by
  constructor
  · intro h
    have h0 : a - b = 0 := UInt32.toNat_inj.mp h
    have hbv : a.toBitVec = b.toBitVec := by
      rw [← BitVec.sub_add_cancel a.toBitVec b.toBitVec, show a.toBitVec - b.toBitVec = 0 from
        congrArg UInt32.toBitVec h0]
      simp
    exact UInt32.eq_of_toBitVec_eq hbv
  · rintro rfl; simp

/-- On a valid trace with nothing outstanding, `probeTransmissions` at `SND.UNA` is `(0, none)`. -/
theorem probeTransmissions_zero_of_earliest_none {net : Network} {cfg : LocalConfig} {a : Agreed}
    (tr : List (Entry Msg))
    (hev : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe)
    (hnone : earliestOutstanding a (proj tr) = none) :
    probeTransmissions a tr (sndState a (proj tr)).una = (0, none) := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre e ih =>
    set y := (sndState a (proj (pre ++ [e]))).una
    have hnotOut : outstanding (sndState a (proj (pre ++ [e]))) y = false :=
      not_outstanding_of_earliest_none a (proj (pre ++ [e])) y hnone
    conv_lhs => unfold probeTransmissions
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    dsimp only
    cases e with
    | received r m =>
      rw [hnotOut]; rfl
    | sent x m =>
      have hproj : proj (pre ++ [.sent x m]) = proj pre ++ [.sent x] := by
        rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]
      have hevPre : ∀ pe ∈ withPrefix (proj pre), EventOk net cfg a pe := by
        intro pe hpe
        apply hev
        rw [hproj, TcpProtoSpec.Progress.withPrefix_append]
        exact List.mem_append_left _ hpe
      have hevLast : EventOk net cfg a (proj pre, .sent x) := by
        apply hev
        rw [hproj, TcpProtoSpec.Progress.withPrefix_append]
        exact List.mem_append_right _ (by simp [withPrefix])
      have hsendOk : SendOk net cfg a (proj pre) x := hevLast.2.2.2.2.2.2
      have hsegLe : x.seg.segLen ≤ 65537 := by
        have hd := TcpProtoSpec.SendStream.data_le hsendOk
        unfold Segment.segLen
        cases x.seg.header.flags.syn <;> cases x.seg.header.flags.fin <;> simp <;> omega
      have hstep : sndState a (proj (pre ++ [.sent x m])) =
          sndStep a (sndState a (proj pre)) (proj pre, .sent x) := by
        rw [hproj, TcpProtoSpec.ZeroWindow.sndState_append]
      set st := sndState a (proj pre)
      set stAfter := sndState a (proj (pre ++ [.sent x m]))
      have hstep' : stAfter = sndStep a st (proj pre, .sent x) := hstep
      have hunaSame_and_none : stAfter.una = st.una ∧ earliestOutstanding a (proj pre) = none := by
        unfold sndStep at hstep'
        dsimp only at hstep'
        by_cases hskip : (x.seg.header.flags.rst || keepAliveForm st x.seg) = true
        · rw [ite_eq_left hskip] at hstep'
          refine ⟨congrArg SndState.una hstep', ?_⟩
          unfold earliestOutstanding at hnone ⊢
          change (if stAfter.iss.isSome && (stAfter.una != stAfter.nxt) then some stAfter.una else none) = none at hnone
          rw [hstep'] at hnone; exact hnone
        · rw [ite_eq_right hskip] at hstep'
          cases hiss : st.iss with
          | none =>
            rw [hiss] at hstep'
            dsimp only at hstep'
            by_cases hsyn : x.seg.isSyn = true
            · rw [ite_eq_left hsyn] at hstep'
              exfalso
              have hlenPos : 1 ≤ x.seg.segLen := by
                unfold Segment.isSyn at hsyn
                unfold Segment.segLen
                rw [hsyn]; simp; omega
              have hne : x.seg.header.seq ≠ x.seg.header.seq + UInt32.ofNat x.seg.segLen := by
                intro heq
                have hsub : ((x.seg.header.seq + UInt32.ofNat x.seg.segLen) - x.seg.header.seq).toNat = 0 :=
                  (u32_sub_toNat_zero_iff _ _).mpr heq.symm
                rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat'] at hsub
                have hs := x.seg.header.seq.toNat_lt
                omega
              have hnone' : earliestOutstanding a (proj (pre ++ [.sent x m])) = none := hnone
              unfold earliestOutstanding at hnone'
              change (if stAfter.iss.isSome && (stAfter.una != stAfter.nxt) then some stAfter.una else none) = none at hnone'
              rw [hstep'] at hnone'
              simp [hne] at hnone'
            · rw [ite_eq_right hsyn] at hstep'
              exact ⟨congrArg SndState.una hstep', by unfold earliestOutstanding; simp [st, hiss]⟩
          | some s0 =>
            rw [hiss] at hstep'
            dsimp only at hstep'
            have hunaEq : stAfter.una = st.una := by rw [hstep']
            have hissSome : st.iss.isSome = true := by rw [hiss]; rfl
            have hflight : (st.nxt - st.una).toNat < 2147483648 :=
              TcpProtoSpec.SendStream.sndFlight_lt_half_of_eventOk hevPre hissSome
            have heqNxt : st.una = st.nxt := by
              by_contra hne
              have hpos : 0 < (st.nxt - st.una).toNat := by
                by_contra h0
                exact hne ((u32_sub_toNat_zero_iff _ _).mp (by omega)).symm
              have hnotLt : lt32 st.nxt st.una = false := by
                rw [TcpProtoSpec.SendStream.lt32_toNat]
                have hcomp : (st.una - st.nxt).toNat = 4294967296 - (st.nxt - st.una).toNat := by
                  have ha := st.una.toNat_lt; have hb := st.nxt.toNat_lt
                  have hsub1 := UInt32.toNat_sub st.una st.nxt
                  have hsub2 := UInt32.toNat_sub st.nxt st.una
                  omega
                rw [hcomp]
                have h1 : ¬ (4294967296 - (st.nxt - st.una).toNat < 2 ^ 31) := by omega
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                exact Or.inr h1
              have hnxtNe : stAfter.nxt ≠ st.una := by
                rw [hstep']
                dsimp only
                split
                · rename_i hlt
                  intro heq; rw [heq] at hlt; rw [hnotLt] at hlt; cases hlt
                · exact fun h => hne h.symm
              have hnone' : earliestOutstanding a (proj (pre ++ [.sent x m])) = none := hnone
              unfold earliestOutstanding at hnone'
              change (if stAfter.iss.isSome && (stAfter.una != stAfter.nxt) then some stAfter.una else none) = none at hnone'
              have hissAfter : stAfter.iss.isSome = true := by rw [hstep']; rfl
              have hneAfter : (stAfter.una != stAfter.nxt) = true := by
                rw [hunaEq]; exact bne_iff_ne.mpr (fun h => hnxtNe h.symm)
              rw [hissAfter, hneAfter] at hnone'; cases hnone'
            exact ⟨hunaEq, by unfold earliestOutstanding; simp [st, heqNxt]⟩
      have hcondFalse : (zeroWindowRegime a (proj pre) && !x.seg.header.flags.syn &&
          streamSend a (proj pre) x.seg && occupies x.seg y) = false := by
        cases hc : (zeroWindowRegime a (proj pre) && !x.seg.header.flags.syn &&
            streamSend a (proj pre) x.seg && occupies x.seg y) with
        | false => rfl
        | true =>
          exfalso
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          obtain ⟨⟨⟨hzw, _⟩, hstream⟩, hocc⟩ := hc
          have hack : st.synAcked = true := (Bool.and_eq_true _ _).mp hzw |>.1
          have hissSome : st.iss.isSome = true := by
            cases hi : st.iss with
            | some _ => rfl
            | none =>
              have := (TcpProtoSpec.SendStream.noIss_inv (proj pre) hevPre hi).synAcked
              rw [this] at hack; cases hack
          obtain ⟨s0, hiss⟩ := Option.isSome_iff_exists.mp hissSome
          have hskipF : (x.seg.header.flags.rst || keepAliveForm st x.seg) = false := by
            unfold streamSend at hstream
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hstream
            simp [st, hstream.1, hstream.2]
          unfold sndStep at hstep'
          simp only [hskipF, Bool.false_eq_true, ↓reduceIte, hiss] at hstep'
          have hstEq : st.una = st.nxt := by
            have h0 := hunaSame_and_none.2
            unfold earliestOutstanding at h0
            change (if st.iss.isSome && (st.una != st.nxt) then some st.una else none) = none at h0
            rw [hissSome] at h0
            by_contra hne
            have : (st.una != st.nxt) = true := bne_iff_ne.mpr hne
            rw [this] at h0; cases h0
          unfold occupies at hocc
          rw [TcpProtoSpec.SendStream.inRange32_toNat, decide_eq_true_eq] at hocc
          have hyEq : y = st.una := hunaSame_and_none.1
          rw [hyEq] at hocc
          set eSeg := x.seg.header.seq + UInt32.ofNat x.seg.segLen
          have hdiff : (eSeg - st.una).toNat = x.seg.segLen - (st.una - x.seg.header.seq).toNat := by
            have hsub1 := UInt32.toNat_sub eSeg st.una
            have hadd : eSeg.toNat = (x.seg.header.seq.toNat + (UInt32.ofNat x.seg.segLen).toNat) % 2 ^ 32 :=
              UInt32.toNat_add x.seg.header.seq (UInt32.ofNat x.seg.segLen)
            have hof : (UInt32.ofNat x.seg.segLen).toNat = x.seg.segLen % 2 ^ 32 :=
              UInt32.toNat_ofNat'
            have hsub2 := UInt32.toNat_sub st.una x.seg.header.seq
            have hs := x.seg.header.seq.toNat_lt
            have hu := st.una.toNat_lt
            omega
          have hlt : lt32 st.nxt eSeg = true := by
            rw [← hstEq, TcpProtoSpec.SendStream.lt32_toNat, hdiff]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            omega
          have hnxtEq : stAfter.nxt = eSeg := by
            rw [hstep']; dsimp only; rw [hlt]; rfl
          have hne : stAfter.una ≠ stAfter.nxt := by
            rw [hunaSame_and_none.1, hnxtEq]
            intro heq
            have h0 := (u32_sub_toNat_zero_iff eSeg st.una).mpr heq.symm
            omega
          have hnone' : earliestOutstanding a (proj (pre ++ [.sent x m])) = none := hnone
          unfold earliestOutstanding at hnone'
          change (if stAfter.iss.isSome && (stAfter.una != stAfter.nxt) then some stAfter.una else none) = none at hnone'
          have hissAfter : stAfter.iss.isSome = true := by rw [hstep']; rfl
          rw [hissAfter, bne_iff_ne.mpr hne] at hnone'; cases hnone'
      dsimp only
      rw [hcondFalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      change probeTransmissions a pre y = (0, none)
      rw [show y = (sndState a (proj pre)).una from hunaSame_and_none.1]
      exact ih hevPre hunaSame_and_none.2
    | _ =>
      rw [hnotOut]; rfl

theorem u64_lt_far_iff (u : U64) : u.val < seq.FAR.val ↔ u ≠ seq.FAR := by
  constructor
  · intro hlt heq; rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
  · intro hne
    have hbd := u.hBounds
    have hne' : u.val ≠ seq.FAR.val := fun h => hne (UScalar.eq_of_val_eq h)
    rw [TcpLayerTopTimersTickRow.seq_FAR_nat] at hne' ⊢
    dsimp only [UScalar.max, UScalarTy.numBits] at hbd
    omega

/-- Unified stall-clock, `rtoCounts`, and prospective timeout-count readback for any
waiting deferred first handoff (SYN, open-window data, or ZWP). -/
theorem deferred_rtoStallSince_and_count {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hrec : RowRecovery row inc) (horig : DeferredOriginFacts row inc)
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened)
    (armed : row.timers.retransmit ≠ seq.FAR) :
    let y := UInt32.ofNat row.send.una.val
    let tr := entries inc.log
    let syn := decide (row.send.una = row.send.iss)
    let zwp := !syn && (row.send.window == 0#u64)
    let since := if zwp then row.retrans.probe_since else row.retrans.retry_since
    let zwpAns := row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧
      row.probe_answered = conn.Answered.Yes
    earliestOutstanding inc.agreed inc.proto = none ∧
    earliestRtoPosition inc.agreed tr = some y ∧
    rtoStallSince inc.agreed tr y =
      (if since = seq.FAR then none else some since.val) ∧
    rtoCounts inc.agreed tr y = decide (since.val < seq.FAR.val ∧ ¬ zwpAns) ∧
    (rtoExpiryCount row).val =
      min (retransmissionTimeouts inc.agreed (tr ++ [.timerExpired now.val]) y) U8.max := by
  dsimp only
  have heo : earliestOutstanding inc.agreed inc.proto = none :=
    TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hrm hft hiss huna
  obtain ⟨hpos, _, hcnt⟩ := hrec.retryDeferred hft huna hdef
  obtain ⟨o, ho, hoseq, hotime, hosyn, harmedFacts⟩ := horig.origin_shape hft huna hdef
  obtain ⟨hoprobe, hunaFin⟩ := harmedFacts armed
  have hunaNeFar : row.retrans.retry_since ≠ seq.FAR := (u64_lt_far_iff _).mp hunaFin
  have hsynIff := synAcked_false_iff_una_eq_iss hrm hft hiss huna htr
  have hpaIff : (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes) ↔
      probesAnswered inc.agreed inc.proto = true := (hrm.alive_sync hft).2.2.1 hntw
  have hord : ordinaryRtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      some row.retrans.retry_since.val := by
    simp [ordinaryRtoStallSince, ho, hoseq, hotime]
  have hstall : rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      (if (if (!decide (row.send.una = row.send.iss) && (row.send.window == 0#u64)) = true
           then row.retrans.probe_since else row.retrans.retry_since) = seq.FAR
       then none
       else some (if (!decide (row.send.una = row.send.iss) && (row.send.window == 0#u64)) = true
           then row.retrans.probe_since else row.retrans.retry_since).val) := by
    by_cases hsyn : row.send.una = row.send.iss
    · have hzw : zeroWindowRegime inc.agreed inc.proto = false := by
        unfold zeroWindowRegime
        rw [hsynIff.mpr hsyn]; rfl
      change (if zeroWindowRegime inc.agreed inc.proto then _ else _) = _
      rw [hzw]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hord]
      simp only [hsyn, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        hunaNeFar]
    · have hzwIff := zeroWindowRegime_iff_window_zero hrm hft hntw hiss huna hsyn
      by_cases hw0 : row.send.window = 0#u64
      · have hzw : zeroWindowRegime inc.agreed inc.proto = true := hzwIff.mpr hw0
        have hlt : row.send.iss.val < row.send.max.val := by
          have hne : row.send.una.val ≠ row.send.iss.val := fun h => hsyn (UScalar.eq_of_val_eq h)
          rw [← huna]; omega
        have hunaSnd : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val :=
          (hrm.snd_sync hft hlt).2.1
        have hpt0 : (probeTransmissions inc.agreed (entries inc.log)
            (UInt32.ofNat row.send.una.val)).2 = none := by
          rw [← hunaSnd]
          have := probeTransmissions_zero_of_earliest_none (entries inc.log)
            htr.events_ok heo
          exact congrArg Prod.snd this
        have hpr : rtoProbeSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
            if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val := by
          unfold rtoProbeSince
          rw [ho, Option.filter_some]
          simp only [hoseq, beq_self_eq_true, ↓reduceIte, Option.bind_some, hoprobe, ne_eq, hsyn, hw0,
            not_false_eq_true, and_self, hpt0]
          by_cases hp : row.retrans.probe_since = seq.FAR
          · simp [hp]
          · simp [hp, Option.some_or]
        change (if zeroWindowRegime inc.agreed inc.proto then _ else _) = _
        simp only [hzw, ↓reduceIte, hpr, hsyn, decide_false, Bool.not_false, Bool.true_and,
          hw0, beq_self_eq_true]
      · have hzw : zeroWindowRegime inc.agreed inc.proto = false := by
          cases hz : zeroWindowRegime inc.agreed inc.proto with
          | false => rfl
          | true => exact absurd (hzwIff.mp hz) hw0
        change (if zeroWindowRegime inc.agreed inc.proto then _ else _) = _
        simp only [hzw, Bool.false_eq_true, ↓reduceIte, hord, hsyn, decide_false, Bool.not_false,
          Bool.true_and, beq_false_of_ne hw0, hunaNeFar]
  have hcounts : rtoCounts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      decide ((if (!decide (row.send.una = row.send.iss) && (row.send.window == 0#u64)) = true
               then row.retrans.probe_since else row.retrans.retry_since).val < seq.FAR.val ∧
        ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧
           row.probe_answered = conn.Answered.Yes)) := by
    unfold rtoCounts
    rw [hstall]
    have hprotoEq : proj (entries inc.log) = inc.proto := rfl
    rw [hprotoEq]
    by_cases hsyn : row.send.una = row.send.iss
    · have hzw : zeroWindowRegime inc.agreed inc.proto = false := by
        unfold zeroWindowRegime; rw [hsynIff.mpr hsyn]; rfl
      simp [hzw, hsyn, hunaNeFar, hunaFin]
    · have hzwIff := zeroWindowRegime_iff_window_zero hrm hft hntw hiss huna hsyn
      by_cases hw0 : row.send.window = 0#u64
      · have hzw : zeroWindowRegime inc.agreed inc.proto = true := hzwIff.mpr hw0
        have hpaEq : probesAnswered inc.agreed inc.proto =
            decide (row.probe_answered = conn.Answered.Yes) := by
          cases hpa : probesAnswered inc.agreed inc.proto with
          | true => simp [(hpaIff.mpr hpa).2]
          | false =>
            by_cases hpy : row.probe_answered = conn.Answered.Yes
            · have := hpaIff.mp ⟨hw0, hpy⟩; rw [hpa] at this; cases this
            · simp [hpy]
        by_cases hpFar : row.retrans.probe_since = seq.FAR
        · simp [hzw, hsyn, hw0, hpFar, Nat.lt_irrefl]
        · have hpLt : row.retrans.probe_since.val < seq.FAR.val := (u64_lt_far_iff _).mpr hpFar
          simp [hzw, hsyn, hw0, hpFar, hpLt, hpaEq]
      · have hzw : zeroWindowRegime inc.agreed inc.proto = false := by
          cases hz : zeroWindowRegime inc.agreed inc.proto with
          | false => rfl
          | true => exact absurd (hzwIff.mp hz) hw0
        simp [hzw, hsyn, hw0, hunaNeFar, hunaFin]
  have hcountAfter : (rtoExpiryCount row).val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val])
        (UInt32.ofNat row.send.una.val)) U8.max := by
    by_cases hqual : ((if (!decide (row.send.una = row.send.iss) && (row.send.window == 0#u64)) = true
        then row.retrans.probe_since else row.retrans.retry_since).val < seq.FAR.val ∧
      ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧
         row.probe_answered = conn.Answered.Yes))
    · have hrc : rtoCounts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) = true := by
        rw [hcounts]; exact decide_eq_true hqual
      have hact : rtoExpiryCount row =
          core.num.U8.saturating_add row.retrans.retransmissions 1#u8 :=
        rtoExpiryCount_of_eligible row hqual.1 hqual.2
      rw [hact]
      exact TcpLayerTopTimersRtoRfc.due_retransmission_count inc.agreed (entries inc.log)
        (UInt32.ofNat row.send.una.val) now.val row.retrans.retransmissions hpos hrc hcnt
    · have hrc : rtoCounts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) = false := by
        rw [hcounts]; exact decide_eq_false hqual
      rw [retransmissionTimeouts_snoc_timeout, hpos]
      simp only [bne_self_eq_false, hrc, Bool.false_eq_true, ↓reduceIte]
      have hact : rtoExpiryCount row = row.retrans.retransmissions := by
        unfold rtoExpiryCount
        by_cases hsyn : row.send.una = row.send.iss <;>
          by_cases hw0 : row.send.window = 0#u64 <;>
          cases hpa : row.incarnation.probe_answered <;>
          simp_all [UScalar.lt_equiv]
      rw [hact]
      exact hcnt
  exact ⟨heo, hpos, hstall, hcounts, hcountAfter⟩

/-- The RFC R1/R2 thresholds for a waiting deferred first handoff match the row's
SYN / data R2 settings. -/
theorem deferred_thresholds_of_row {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hdef : row.retrans.first_handoff = .Deferred)
    (horig : DeferredOriginFacts row inc)
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened) :
    let y := UInt32.ofNat row.send.una.val
    (thresholds tcpEndpointConfig inc.agreed (entries inc.log) y).1 = .timeouts 3 ∧
    (thresholds tcpEndpointConfig inc.agreed (entries inc.log) y).2 =
      (if row.send.una = row.send.iss then some (.timeoutsAndElapsed 4 180000)
       else if row.settings.r2_ms = seq.FAR then none
       else some (.timeoutsAndElapsed 4 row.settings.r2_ms.val)) := by
  dsimp only
  obtain ⟨o, ho, hoseq, _, hosyn, _⟩ := horig.origin_shape hft huna hdef
  have hsynIff := synAcked_false_iff_una_eq_iss hrm hft hiss huna htr
  unfold thresholds
  dsimp only
  by_cases hsyn : row.send.una = row.send.iss
  · have hnoAck : (sndState inc.agreed (proj (entries inc.log))).synAcked = false := hsynIff.mpr hsyn
    have hdefSyn : (deferredRtoOrigin inc.agreed (entries inc.log)).any
        (fun origin => origin.seq == UInt32.ofNat row.send.una.val && origin.syn) = true := by
      rw [ho]; simp [hoseq, hosyn, hsyn]
    rw [hdefSyn, hnoAck]
    simp only [Bool.or_true, Bool.not_false, Bool.and_self, ↓reduceIte, hsyn,
      tcpEndpointConfig, r2AboveR1]
    exact ⟨trivial, trivial⟩
  · have hack : (sndState inc.agreed (proj (entries inc.log))).synAcked = true := by
      cases ha : (sndState inc.agreed inc.proto).synAcked with
      | false => exact (hsyn (hsynIff.mp ha)).elim
      | true => exact ha
    have hset := hrm.settings_sync.2.2.1
    dsimp only [tcpEndpointConfig] at hset
    rw [hack]
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hsyn,
      tcpEndpointConfig]
    exact ⟨trivial, hset⟩

/-- `rtoStallSince` after appending `.timerExpired t` on a waiting deferred handoff
is unchanged. -/
theorem rtoStallSince_snoc_timer_of_deferred {net : Network} {cfg : LocalConfig} {a : Agreed}
    (tr : List (Entry Msg)) (o : DeferredSend) (t : Nat)
    (hev : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe)
    (heo : earliestOutstanding a (proj tr) = none)
    (ho : deferredRtoOrigin a tr = some o)
    (hprobe : zeroWindowRegime a (proj tr) = true → o.probe = none → o.seq = (sndState a (proj tr)).una) :
    rtoStallSince a (tr ++ [.timerExpired t]) o.seq = rtoStallSince a tr o.seq := by
  have hproj : proj (tr ++ [.timerExpired t]) = proj tr :=
    TcpLayerTopTimersTickRfc.proj_snoc_timerExpired tr t
  have hdef : deferredRtoOrigin a (tr ++ [.timerExpired t]) = some o := by
    rw [deferredRtoOrigin_snoc_timer, ho]
  unfold rtoStallSince
  rw [hproj]
  by_cases hzw : zeroWindowRegime a (proj tr) = true
  · simp only [hzw, ↓reduceIte, rtoProbeSince, hdef, ho, Option.filter_some, beq_self_eq_true,
      Option.bind_some]
    cases hp : o.probe with
    | some pt => rfl
    | none =>
      have hunaEq := hprobe hzw hp
      have hpt0 : (probeTransmissions a tr o.seq).2 = none := by
        rw [hunaEq]
        exact congrArg Prod.snd (probeTransmissions_zero_of_earliest_none tr hev heo)
      have hpt1 : (probeTransmissions a (tr ++ [.timerExpired t]) o.seq).2 = none := by
        conv_lhs => unfold probeTransmissions
        rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        dsimp only
        rw [hproj, not_outstanding_of_earliest_none a (proj tr) o.seq heo]
        rfl
      rw [hpt0, hpt1]
  · have hzwF : zeroWindowRegime a (proj tr) = false := Bool.eq_false_iff.mpr hzw
    simp only [hzwF, Bool.false_eq_true, ↓reduceIte, ordinaryRtoStallSince, hdef, ho,
      Option.filter_some, beq_self_eq_true, Option.map_some, Option.some_or]

end DeferredRfc

#print axioms probeTransmissions_zero_of_earliest_none

#print axioms deferred_rtoStallSince_and_count

#print axioms deferred_thresholds_of_row

#print axioms rtoStallSince_snoc_timer_of_deferred

end TcpLayerTopTimersTickDeferredReceipt
