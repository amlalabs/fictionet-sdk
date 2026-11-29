import TcpLayerTopRowReadsFrame
import TcpLayerTopTimersTickRtoOk
import TcpLayerTopRowDeferredOriginNative
import TcpLayerTopRowRecovery
import TcpLayerTopRowsInvPlusTimers
import TcpLayerTopRowsInvPlusReturns

/-! # Phase 4 (`TcpLayerTopTimersTickDeferredReceipt`): waiting deferred first-send tick receipts

Closes the `unheld` (`TickDeferredDue`) and `heldExpiry` (`TickHeldDeferred ∧ DeferredDeadlineDue`)
branches of `TcpLayerTopTimersTickRtoOk.TickDeferredReceipt` for every waiting deferred
first-segment case:
* deferred open-window data/FIN (`una = max > iss`, `window ≠ 0`) — backoff and R2 abort close;
* deferred SYN / SYN-ACK (`una = max = iss`) — backoff, R2 abort close, passive `SYN-RECEIVED`
  return to `LISTEN` (kept and conflict-closed), and reopened `SYN-RECEIVED` return to `TIME-WAIT`
  (kept and immediate 2 MSL close);
* deferred zero-window probe (`una = max > iss`, `window = 0`, whether `probe_since` is finite or
  `FAR` and whether `probe_answered` is `Yes` or `No`) — backoff and R2 abort close.

Both `unheld` and `heldExpiry` share the unified post-ECN-release `retransmit_timeout` core.
Every live `RowMatchesInc` update uses `TcpLayerTopFrame.rowMatchesInc_step` /
`rowMatchesInc_row_step`.

The theorems are cleanly parameterized on `TcpLayerTopRowRecovery.RowRecovery` together with the
three missing deferred-origin invariants (`DeferredOriginFacts`: unheld armed retransmit timer
implies `first_handoff = .Deferred`, deferred origin `syn`/`probe`/finiteness sync, and prefix
SYN-origin sync), leaving `heldFuture` explicitly parameterized pending the `ecn_sync` /
`EceTimerOk` vs `.timerExpired` pacing-release design ruling.
-/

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

private instance : DecidableEq conn.Answered := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

/-! ## Parameterized deferred-origin invariants -/

/-- The three deferred first-handoff invariants read by `retransmit_timeout` when
`send.una = send.max` that are not yet carried by `RowsInv` / `RowRecovery`. -/
structure DeferredOriginFacts {B E : Type} (row : conn.Conn B E) (inc : Inc Msg) : Prop where
  /-- With nothing outstanding and no ECN hold, an armed retransmission timer belongs
  to a waiting deferred first handoff. -/
  unheld_deferred : HasFourTuple row.state → row.send.una = row.send.max →
    row.timers.retransmit ≠ seq.FAR → row.ecn.timer_hold = false →
    row.retrans.first_handoff = .Deferred
  /-- The deferred RTO origin's `syn` field matches the row's SYN state; while the
  retransmission timer is armed its `probe` field matches the zero-window-probe
  state and `una_since` is finite. -/
  origin_shape : HasFourTuple row.state → row.send.una = row.send.max →
    row.retrans.first_handoff = .Deferred →
    ∃ o, deferredRtoOrigin inc.agreed (entries inc.log) = some o ∧
      o.seq = UInt32.ofNat row.send.una.val ∧
      o.time = row.retrans.una_since.val ∧
      o.syn = decide (row.send.una = row.send.iss) ∧
      (row.timers.retransmit ≠ seq.FAR →
        o.probe = (if row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 then
          if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val
          else none) ∧
        row.retrans.una_since.val < seq.FAR.val)
  /-- While our SYN is unacknowledged, any earlier deferred origin with nothing
  outstanding was also a SYN origin (matching `BackoffRetry` for `rto_sync`). -/
  deferred_syn_prefix : HasFourTuple row.state → row.send.una = row.send.iss →
    ∀ pre, pre <+: entries inc.log → earliestOutstanding inc.agreed (proj pre) = none →
      ∀ origin, deferredRtoOrigin inc.agreed pre = some origin → origin.syn = true

/-- Per-host deferred-origin inputs carrying `RowRecovery` and `DeferredOriginFacts`
for every live slot against its record's latest incarnation. -/
def DeferredHostInputs {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) : Prop :=
  ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
    RowRecovery row inc ∧ DeferredOriginFacts row inc

/-! ## Section 1: Pure RFC & `RowMatchesInc` readback for waiting deferred handoffs -/

section DeferredRfc

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

private theorem not_outstanding_of_earliest_none (a : Agreed) (p : List Event) (y : UInt32)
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

private theorem u64_lt_far_iff (u : U64) : u.val < seq.FAR.val ↔ u ≠ seq.FAR := by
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
    let since := if zwp then row.retrans.probe_since else row.retrans.una_since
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
  have hunaNeFar : row.retrans.una_since ≠ seq.FAR := (u64_lt_far_iff _).mp hunaFin
  have hsynIff := synAcked_false_iff_una_eq_iss hrm hft hiss huna htr
  have hpaIff : (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes) ↔
      probesAnswered inc.agreed inc.proto = true := (hrm.alive_sync hft).2.2 hntw
  have hord : ordinaryRtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      some row.retrans.una_since.val := by
    simp [ordinaryRtoStallSince, ho, hoseq, hotime]
  have hstall : rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      (if (if (!decide (row.send.una = row.send.iss) && (row.send.window == 0#u64)) = true
           then row.retrans.probe_since else row.retrans.una_since) = seq.FAR
       then none
       else some (if (!decide (row.send.una = row.send.iss) && (row.send.window == 0#u64)) = true
           then row.retrans.probe_since else row.retrans.una_since).val) := by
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
            htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 heo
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
               then row.retrans.probe_since else row.retrans.una_since).val < seq.FAR.val ∧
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
        then row.retrans.probe_since else row.retrans.una_since).val < seq.FAR.val ∧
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

/-- Unified R2-close / backoff-threshold equivalence for waiting deferred handoffs:
whenever the R2 threshold is `some r2`, `r2ReachedAtTimeout ... = true ∧ probesAnswered = false`
holds iff `RtoR2Hit row now`. -/
theorem deferred_r2_iff {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hr2s : row.retrans.r2_syn_ms = 180000#u64)
    (hrec : RowRecovery row inc) (horig : DeferredOriginFacts row inc)
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened)
    (huna_le : row.retrans.una_since.val ≤ now.val)
    (hprobe_le : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ now.val)
    (armed : row.timers.retransmit ≠ seq.FAR) :
    let y := UInt32.ofNat row.send.una.val
    let tr := entries inc.log
    (∃ r2, (thresholds tcpEndpointConfig inc.agreed tr y).2 = some r2 ∧
      r2ReachedAtTimeout inc.agreed tr y now.val r2 = true ∧
      probesAnswered inc.agreed inc.proto = false) ↔
    RtoR2Hit row now := by
  dsimp only
  obtain ⟨heo, hpos, hstall, _, _⟩ :=
    deferred_rtoStallSince_and_count (now := now) hrm hft hntw hiss huna hdef hrec horig htr armed
  obtain ⟨_, hth2⟩ := deferred_thresholds_of_row hrm hft hiss huna hdef horig htr
  obtain ⟨_, _, hcnt⟩ := hrec.retryDeferred hft huna hdef
  obtain ⟨o, ho, hoseq, hotime, hosyn, harmedFacts⟩ := horig.origin_shape hft huna hdef
  obtain ⟨hoprobe, hunaFin⟩ := harmedFacts armed
  have hsynIff := synAcked_false_iff_una_eq_iss hrm hft hiss huna htr
  have hpaIff : (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes) ↔
      probesAnswered inc.agreed inc.proto = true := (hrm.alive_sync hft).2.2 hntw
  have hr1Val : conn.R1_RETRANSMISSIONS.val = 3 := by rw [conn.R1_RETRANSMISSIONS]; rfl
  have h180Lt : (180000#u64).val < seq.FAR.val := by
    rw [TcpLayerTopTimersTickRow.seq_FAR_nat]; decide
  by_cases hsyn : row.send.una = row.send.iss
  · have hnoAck : (sndState inc.agreed (proj (entries inc.log))).synAcked = false := hsynIff.mpr hsyn
    have hoEq : o = ⟨row.retrans.una_since.val, UInt32.ofNat row.send.una.val, true, none⟩ := by
      cases o; simp only [DeferredSend.mk.injEq] at *; exact ⟨hotime, hoseq, by simpa [hsyn] using hosyn, by simpa [hsyn] using hoprobe⟩
    subst hoEq
    have hread := TcpLayerTopTimersRtoRfc.deferred_syn_r2_readback row tcpEndpointConfig inc.agreed
      (entries inc.log) now hsyn hnoAck ho hpos hunaFin hcnt rfl rfl
    have hnoPa : probesAnswered inc.agreed inc.proto = false := by
      cases hp : probesAnswered inc.agreed inc.proto with
      | false => rfl
      | true => have hpy := (hpaIff.mpr hp).2; rw [hrm.syn_probe_unanswered hft hsyn] at hpy; cases hpy
    rw [hread.1]
    constructor
    · rintro ⟨r2, hr2Eq, hreach, _⟩
      obtain rfl := Option.some.inj hr2Eq
      rw [hread.2, decide_eq_true_eq] at hreach
      change 4 ≤ (rtoExpiryCount row).val ∧ row.retrans.una_since.val + 180000 ≤ now.val at hreach
      unfold RtoR2Hit
      simp only [hsyn, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        hr2s, hr1Val]
      have h180 : (180000#u64).val = 180000 := rfl
      exact ⟨hunaFin, by omega, h180Lt, by rw [h180]; omega, fun h => h.1 rfl⟩
    · intro hr2
      unfold RtoR2Hit at hr2
      simp only [hsyn, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        hr2s, hr1Val] at hr2
      refine ⟨.timeoutsAndElapsed 4 180000, rfl, ?_, hnoPa⟩
      rw [hread.2, decide_eq_true_eq]
      change 4 ≤ (rtoExpiryCount row).val ∧ row.retrans.una_since.val + 180000 ≤ now.val
      have h180 : (180000#u64).val = 180000 := rfl
      have hcnt4 : 4 ≤ (rtoExpiryCount row).val := by have := hr2.2.1; omega
      have hel : 180000 ≤ now.val - row.retrans.una_since.val := by rw [← h180]; exact hr2.2.2.2.1
      exact ⟨hcnt4, by omega⟩
  · have hzwIff := zeroWindowRegime_iff_window_zero hrm hft hntw hiss huna hsyn
    by_cases hr2Far : row.settings.r2_ms = seq.FAR
    · rw [hth2]; simp only [hsyn, hr2Far, ↓reduceIte]
      constructor
      · rintro ⟨_, h, _, _⟩; cases h
      · intro hr2; unfold RtoR2Hit at hr2
        simp only [hsyn, decide_false, Bool.not_false, Bool.true_and, Bool.false_eq_true,
          ↓reduceIte, hr2Far] at hr2
        exact (Nat.lt_irrefl _ hr2.2.2.1).elim
    · have hr2Lt : row.settings.r2_ms.val < seq.FAR.val := (u64_lt_far_iff _).mpr hr2Far
      rw [hth2]; simp only [hsyn, hr2Far, ↓reduceIte]
      by_cases hw0 : row.send.window = 0#u64
      · have hzw : zeroWindowRegime inc.agreed (proj (entries inc.log)) = true := hzwIff.mpr hw0
        cases hpa : row.probe_answered with
        | Yes =>
          have hpaT : probesAnswered inc.agreed inc.proto = true := hpaIff.mp ⟨hw0, hpa⟩
          constructor
          · rintro ⟨_, _, _, hf⟩; rw [hpaT] at hf; cases hf
          · intro hr2; unfold RtoR2Hit at hr2
            exact (hr2.2.2.2.2 ⟨hsyn, hw0, hpa⟩).elim
        | No =>
          have hpaF : probesAnswered inc.agreed inc.proto = false := by
            cases hp : probesAnswered inc.agreed inc.proto with
            | false => rfl
            | true => have hpy := (hpaIff.mpr hp).2; rw [hpa] at hpy; cases hpy
          by_cases hpFar : row.retrans.probe_since = seq.FAR
          · constructor
            · rintro ⟨r2, hr2Eq, hreach, _⟩
              obtain rfl := Option.some.inj hr2Eq
              have hlt : row.send.iss.val < row.send.max.val := by
                have hne : row.send.una.val ≠ row.send.iss.val := fun h => hsyn (UScalar.eq_of_val_eq h)
                rw [← huna]; omega
              have hunaSnd : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val :=
                (hrm.snd_sync hft hlt).2.1
              have hstNone : rtoStallSince inc.agreed (entries inc.log ++ [.timerExpired now.val])
                  (UInt32.ofNat row.send.una.val) = none := by
                rw [← hoseq, rtoStallSince_snoc_timer_of_deferred (entries inc.log) o now.val
                  htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 heo ho (fun _ _ => hoseq.trans hunaSnd.symm),
                  hoseq, hstall]
                simp [hsyn, hw0, hpFar]
              change reached inc.agreed (entries inc.log ++ [.timerExpired now.val])
                (UInt32.ofNat row.send.una.val) now.val (.timeoutsAndElapsed 4 row.settings.r2_ms.val) = true at hreach
              rw [reached_timeoutsAndElapsed, Bool.and_eq_true] at hreach
              have h2 := hreach.2
              unfold reached at h2; rw [hstNone] at h2; cases h2
            · intro hr2; unfold RtoR2Hit at hr2
              simp only [hsyn, decide_false, Bool.not_false, Bool.true_and, hw0, beq_self_eq_true,
                ↓reduceIte, hpFar] at hr2
              exact (Nat.lt_irrefl _ hr2.1).elim
          · have hpFin : row.retrans.probe_since.val < seq.FAR.val := (u64_lt_far_iff _).mpr hpFar
            have hpLe : row.retrans.probe_since.val ≤ now.val := hprobe_le.resolve_left hpFar
            have hoEq : o = ⟨row.retrans.una_since.val, UInt32.ofNat row.send.una.val, false,
                some row.retrans.probe_since.val⟩ := by
              cases o; simp only [DeferredSend.mk.injEq] at *
              exact ⟨hotime, hoseq, by simpa [hsyn] using hosyn, by simpa [hsyn, hw0, hpFar] using hoprobe⟩
            subst hoEq
            have hread := (TcpLayerTopTimersRtoRfc.deferred_probe_r2_readback row inc.agreed
              (entries inc.log) now row.settings.r2_ms.val hsyn hw0 hzw (by rw [hpa]; intro h; cases h)
              hpaF ho hpos hpFin hcnt).2
            constructor
            · rintro ⟨r2, hr2Eq, hreach, _⟩
              obtain rfl := Option.some.inj hr2Eq
              rw [hread, decide_eq_true_eq] at hreach
              unfold RtoR2Hit
              simp only [hsyn, decide_false, Bool.not_false, Bool.true_and, hw0, beq_self_eq_true,
                Bool.false_eq_true, ↓reduceIte, hr1Val]
              exact ⟨hpFin, by omega, hr2Lt, by omega, fun h => by rw [hpa] at h; cases h.2.2⟩
            · intro hr2
              unfold RtoR2Hit at hr2
              simp only [hsyn, decide_false, Bool.not_false, Bool.true_and, hw0, beq_self_eq_true,
                Bool.false_eq_true, ↓reduceIte, hr1Val] at hr2
              refine ⟨.timeoutsAndElapsed 4 row.settings.r2_ms.val, rfl, ?_, hpaF⟩
              rw [hread, decide_eq_true_eq]
              exact ⟨by omega, by omega⟩
      · have hzw : zeroWindowRegime inc.agreed (proj (entries inc.log)) = false := by
          cases hz : zeroWindowRegime inc.agreed inc.proto with
          | false => exact hz
          | true => exact absurd (hzwIff.mp hz) hw0
        have hpaF : probesAnswered inc.agreed inc.proto = false := by
          cases hp : probesAnswered inc.agreed inc.proto with
          | false => rfl
          | true => exact absurd (hpaIff.mpr hp).1 hw0
        have hoEq : o = ⟨row.retrans.una_since.val, UInt32.ofNat row.send.una.val, false, none⟩ := by
          cases o; simp only [DeferredSend.mk.injEq] at *
          exact ⟨hotime, hoseq, by simpa [hsyn] using hosyn, by simpa [hsyn, hw0] using hoprobe⟩
        subst hoEq
        have hread := TcpLayerTopTimersRtoRfc.deferred_data_r2_readback row inc.agreed
          (entries inc.log) now row.settings.r2_ms.val hw0 hzw ho hpos hunaFin hcnt
        constructor
        · rintro ⟨r2, hr2Eq, hreach, _⟩
          obtain rfl := Option.some.inj hr2Eq
          rw [hread, decide_eq_true_eq] at hreach
          unfold RtoR2Hit
          simp only [hsyn, decide_false, Bool.not_false, Bool.true_and, beq_false_of_ne hw0,
            Bool.false_eq_true, ↓reduceIte, hr1Val]
          exact ⟨hunaFin, by omega, hr2Lt, by omega, fun h => hw0 h.2.1⟩
        · intro hr2
          unfold RtoR2Hit at hr2
          simp only [hsyn, decide_false, Bool.not_false, Bool.true_and, beq_false_of_ne hw0,
            Bool.false_eq_true, ↓reduceIte, hr1Val] at hr2
          refine ⟨.timeoutsAndElapsed 4 row.settings.r2_ms.val, rfl, ?_, hpaF⟩
          rw [hread, decide_eq_true_eq]
          exact ⟨by omega, by omega⟩

/-- On a waiting deferred handoff whose stall clock is active (`zeroWindowRegime → o.probe.isSome`),
metadata entries (`.negativeAdvice` or `.report`) preserve `deferredRtoOrigin`,
`earliestRtoPosition`, `rtoStallSince`, `retransmissionTimeouts`, `thresholds`, R1/R2 `reached`,
`userTimeoutExpiredAt`, and `TimerCloseCond`. -/
theorem deferred_r2_cond_snoc_metadata {M : Type} (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (e : Entry M) (o : DeferredSend)
    (heo : earliestOutstanding a (proj tr) = none)
    (ho : deferredRtoOrigin a tr = some o)
    (hprobeSome : zeroWindowRegime a (proj tr) = true → o.probe.isSome = true)
    (hnt : TcpLayerTopTimersUserTimeout.IsNonWireTxRx e)
    (hproj : proj (tr ++ [e]) = proj tr)
    (hnDef : ∀ t' y syn, e ≠ .lowerDeferred t' y syn)
    (hnClose : ∀ t' c, e ≠ .wire (.closed t' c))
    (hnexp : ∀ te, e ≠ .timerExpired te)
    (hnr2 : ∀ t' r, e ≠ .user t' (.setR2 r))
    (hnut : ∀ t' ms, e ≠ .user t' (.setUserTimeout ms))
    (hreact : ∀ i x m, tr[i]? = some (.received x m) →
      rtoAtReaction cfg.rto a (tr ++ [e]) i = rtoAtReaction cfg.rto a tr i) :
    earliestOutstanding a (proj (tr ++ [e])) = none ∧
    deferredRtoOrigin a (tr ++ [e]) = some o ∧
    earliestRtoPosition a (tr ++ [e]) = some o.seq ∧
    userTimeoutExpiredAt a (tr ++ [e]) t = userTimeoutExpiredAt a tr t ∧
    thresholds cfg a (tr ++ [e]) o.seq = thresholds cfg a tr o.seq ∧
    rtoStallSince a (tr ++ [e]) o.seq = rtoStallSince a tr o.seq ∧
    retransmissionTimeouts a (tr ++ [e]) o.seq = retransmissionTimeouts a tr o.seq ∧
    (∀ n, reached a (tr ++ [e]) o.seq t (.timeouts n) = reached a tr o.seq t (.timeouts n)) ∧
    (∀ n ms, reached a ((tr ++ [e]) ++ [.timerExpired t]) o.seq t (.timeoutsAndElapsed n ms) =
      reached a (tr ++ [.timerExpired t]) o.seq t (.timeoutsAndElapsed n ms)) ∧
    (∀ kind, (kind = .r2Timeout ∨ kind = .r2ToListen) →
      (∀ r2, (thresholds cfg a tr o.seq).2 = some r2 → ∃ n ms, r2 = .timeoutsAndElapsed n ms) →
      TimerCloseCond cfg a tr t kind → TimerCloseCond cfg a (tr ++ [e]) t kind) := by
  have hsnd : sndState a (proj (tr ++ [e])) = sndState a (proj tr) := by rw [hproj]
  have horig : deferredRtoOrigin a (tr ++ [e]) = some o := by
    rw [TcpLayerTopTimersTickCloseR2Rfc.deferredRtoOrigin_snoc_metadata a tr e hnt hnDef hnClose, ho]
  have hpos0 : earliestRtoPosition a tr = some o.seq := by
    unfold earliestRtoPosition; rw [heo, ho]; rfl
  have heo' : earliestOutstanding a (proj (tr ++ [e])) = none := by rw [hproj]; exact heo
  have hpos : earliestRtoPosition a (tr ++ [e]) = some o.seq := by
    unfold earliestRtoPosition; rw [heo', horig]; rfl
  have hr2Eq : r2Now cfg (tr ++ [e]) = r2Now cfg tr := by
    unfold r2Now settingsNow; rw [Settings.read_append]
    cases e with
    | user t' uc => cases uc with | setR2 r => exact absurd rfl (hnr2 t' r) | _ => rfl
    | _ => rfl
  have hutEq : userTimeoutExpiredAt a (tr ++ [e]) t = userTimeoutExpiredAt a tr t :=
    TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_snoc_nonTxRx a tr e t hnt hnut
  have hth : thresholds cfg a (tr ++ [e]) o.seq = thresholds cfg a tr o.seq := by
    unfold thresholds; rw [hsnd, hr2Eq, horig, ho]
  have hordVal : ∀ xs : List (Entry M), deferredRtoOrigin a xs = some o →
      ordinaryRtoStallSince a xs o.seq = some o.time := fun xs hxs => by
    simp [ordinaryRtoStallSince, hxs]
  have hstallVal : ∀ xs : List (Entry M), proj xs = proj tr → deferredRtoOrigin a xs = some o →
      rtoStallSince a xs o.seq =
        if zeroWindowRegime a (proj tr) then o.probe else some o.time := fun xs hpx hxs => by
    unfold rtoStallSince
    rw [hpx]
    by_cases hzw : zeroWindowRegime a (proj tr) = true
    · obtain ⟨pt, hpt⟩ := Option.isSome_iff_exists.mp (hprobeSome hzw)
      simp [hzw, rtoProbeSince, hxs, hpt, Option.filter_some, Option.bind_some, Option.some_or]
    · have hzwF : zeroWindowRegime a (proj tr) = false := Bool.eq_false_iff.mpr hzw
      simp [hzwF, hordVal xs hxs]
  have hclock : rtoStallSince a (tr ++ [e]) o.seq = rtoStallSince a tr o.seq := by
    rw [hstallVal _ hproj horig, hstallVal _ rfl ho]
  have hclockExp : rtoStallSince a ((tr ++ [e]) ++ [.timerExpired t]) o.seq =
      rtoStallSince a (tr ++ [.timerExpired t]) o.seq := by
    rw [hstallVal _ (by rw [TcpLayerTopTimersTickRfc.proj_snoc_timerExpired, hproj])
        (by rw [deferredRtoOrigin_snoc_timer, horig]),
      hstallVal _ (TcpLayerTopTimersTickRfc.proj_snoc_timerExpired tr t)
        (by rw [deferredRtoOrigin_snoc_timer, ho])]
  have hqual : rtoCounts a (tr ++ [e]) o.seq = rtoCounts a tr o.seq := by
    unfold rtoCounts; rw [hclock, hproj]
  have htime : retransmissionTimeouts a (tr ++ [e]) o.seq = retransmissionTimeouts a tr o.seq := by
    rw [retransmissionTimeouts_snoc_other a tr o.seq e hnexp hnt.2.1, hpos]; simp
  have htimeExp : retransmissionTimeouts a ((tr ++ [e]) ++ [.timerExpired t]) o.seq =
      retransmissionTimeouts a (tr ++ [.timerExpired t]) o.seq := by
    rw [retransmissionTimeouts_snoc_timeout, retransmissionTimeouts_snoc_timeout, hpos, hpos0,
      hqual, htime]
  have hr1Eq : ∀ n, reached a (tr ++ [e]) o.seq t (.timeouts n) =
      reached a tr o.seq t (.timeouts n) := fun n => by simp [reached, htime]
  have hr2Eq' : ∀ n ms,
      reached a ((tr ++ [e]) ++ [.timerExpired t]) o.seq t (.timeoutsAndElapsed n ms) =
      reached a (tr ++ [.timerExpired t]) o.seq t (.timeoutsAndElapsed n ms) := fun n ms => by
    rw [reached_timeoutsAndElapsed, reached_timeoutsAndElapsed]
    simp only [reached, htimeExp, hclockExp]
  have heceStep :
      (∀ i r m', tr[i]? = some (.received r m') → r.d.action = .process →
        r.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
        reducedThisWindow a (tr.take i) = false →
        ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
        (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
          e'.ecnHoldExpiry? = none) →
        (r.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (t : Rat)) →
      (∀ i r m', (tr ++ [e])[i]? = some (.received r m') → r.d.action = .process →
        r.seg.header.flags.ece = true → ecnMayMark (proj ((tr ++ [e]).take i)) = true →
        reducedThisWindow a ((tr ++ [e]).take i) = false →
        ∀ c, congestionNow ((tr ++ [e]).take i) = some c → c.cwnd ≤ c.smss →
        (∀ j, i < j → j < (tr ++ [e]).length → ∀ e', (tr ++ [e])[j]? = some e' →
          e'.ecnHoldExpiry? = none) →
        (r.t : Rat) + rtoAtReaction cfg.rto a (tr ++ [e]) i ≤ (t : Rat)) := by
    intro hold i r m' hi ha hece hmay hred c hc hcw hno
    have hilt : i < tr.length := by
      have hlen := (List.getElem?_eq_some_iff.mp hi).1
      rw [List.length_append, List.length_singleton] at hlen
      by_contra hge
      have hieq : i = tr.length := by omega
      subst hieq; rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hi
      exact hnt.2.1 r m' (Option.some.inj hi)
    have hi0 : tr[i]? = some (.received r m') := by rwa [List.getElem?_append_left hilt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hmay hred hc
    rw [hreact i r m' hi0]
    exact hold i r m' hi0 ha hece hmay hred c hc hcw (fun j hj1 hj2 e' he' =>
      hno j hj1 (by simp; omega) e' (by rwa [List.getElem?_append_left hj2]))
  refine ⟨heo', horig, hpos, hutEq, hth, hclock, htime, hr1Eq, hr2Eq', fun kind hkind hr2Shape hcond => ?_⟩
  have hcore :
      TimerCloseCond cfg a tr t .r2Timeout → TimerCloseCond cfg a (tr ++ [e]) t .r2Timeout := by
    rintro ⟨hut0, ⟨y, r2, hpa0, hposY, hth0, hreach0, hsyn0⟩, hece0⟩
    obtain rfl : y = o.seq := Option.some.inj (hposY.symm.trans hpos0)
    obtain ⟨n, ms, rfl⟩ := hr2Shape r2 hth0
    refine ⟨hutEq.trans hut0, ⟨o.seq, .timeoutsAndElapsed n ms, by rw [hproj]; exact hpa0, hpos,
      (congrArg Prod.snd hth).trans hth0, (hr2Eq' n ms).trans hreach0, ?_⟩, heceStep hece0⟩
    intro hawait first hfirst
    rw [hproj] at hawait
    rw [hordVal _ (by rw [deferredRtoOrigin_snoc_timer, horig])] at hfirst
    exact hsyn0 hawait first (by rw [hordVal _ (by rw [deferredRtoOrigin_snoc_timer, ho])]; exact hfirst)
  rcases hkind with rfl | rfl
  · exact hcore hcond
  · exact ⟨hcore hcond.1, by rw [hproj]; exact hcond.2.1, by rw [hproj]; exact hcond.2.2⟩

/-- Full RFC trace preservation for the deferred R2 abort close or return-to-LISTEN
prefix (`[.negativeAdvice t]` + optional `[.report t .excessiveRetransmission]` +
`timerCloseEntries t kind`). -/
theorem deferred_r2_prefix_and_close_rfc {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Msg)) (reopened : Bool) (t : Nat) (fresh : Bool)
    (kind : TimerCloseKind) (hkind : kind = .r2Timeout ∨ kind = .r2ToListen)
    (o : DeferredSend)
    (heo : earliestOutstanding a (proj tr) = none)
    (ho : deferredRtoOrigin a tr = some o)
    (hprobeSome : zeroWindowRegime a (proj tr) = true → o.probe.isSome = true)
    (hr2Shape : ∀ r2, (thresholds cfg a tr o.seq).2 = some r2 → ∃ n ms, r2 = .timeoutsAndElapsed n ms)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ y ∈ tr, y.time ≤ t)
    (hno_abort : tr.any Entry.abortCall = false)
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a
      (proj (tr ++ (Entry.negativeAdvice t ::
        (if fresh then [Entry.report t .excessiveRetransmission] else [])) ++
        timerCloseEntries t kind)))
    (hcond : TimerCloseCond cfg a tr t kind)
    (hr1 : fresh = true → (thresholds cfg a tr o.seq).1 = .timeouts 3 ∧
      reached a tr o.seq t (.timeouts 3) = true ∧
      probesAnswered a (proj tr) = false) :
    let pre : List (Entry Msg) :=
      Entry.negativeAdvice t :: (if fresh then [Entry.report t .excessiveRetransmission] else [])
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ pre ++ timerCloseEntries t kind) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ pre ++ timerCloseEntries t kind) reopened ∧
    RetransmittedOnExpiry a (tr ++ pre ++ timerCloseEntries t kind) ∧
    ActiveOpenSentOk net a (tr ++ pre ++ timerCloseEntries t kind) := by
  dsimp only
  let tr1 : List (Entry Msg) := tr ++ [Entry.negativeAdvice t]
  have hproj1 : proj tr1 = proj tr := by
    rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]
  have hval0 : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr) := htr.2.2.2.2.1
  obtain ⟨htr1, hno1, hbar1⟩ :=
    endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr reopened t
      .negativeAdvice htr hno ht (fun h => by cases h)
      (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj1]; exact hval0) trivial trivial
  dsimp only [TimerAuxEntry.toEntry] at htr1 hno1 hbar1
  have ht1 : ∀ y ∈ tr1, y.time ≤ t := fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · exact ht y h
    · obtain rfl := List.mem_singleton.mp h; exact le_refl _
  have hntNA : TcpLayerTopTimersUserTimeout.IsNonWireTxRx (Entry.negativeAdvice t : Entry Msg) :=
    ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h)⟩
  obtain ⟨heo1, ho1, hpos1, _, hth1, _, _, hr1Eq1, _, hcondStep1⟩ :=
    deferred_r2_cond_snoc_metadata cfg a tr t (Entry.negativeAdvice t) o heo ho hprobeSome hntNA hproj1
      (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun i x m hi => TcpLayerTopHandshakeReclaim.rtoAtReaction_snoc_nonReaction cfg.rto a tr
        (Entry.negativeAdvice t) rfl (List.getElem?_eq_some_iff.mp hi).1)
  have hcond1 : TimerCloseCond cfg a tr1 t kind := hcondStep1 kind hkind hr2Shape hcond
  cases fresh with
  | false =>
    have hnoab1 : tr1.any Entry.abortCall = false := by
      rw [List.any_append, hno_abort]; rfl
    obtain ⟨a1, a2, _, _, _, a6, a7⟩ :=
      endpointTraceUntimed_and_noPending_append_timer_close cfgOf secret net tolPpm cfg a
        tr1 reopened t kind htr1 hno1 ht1 hnoab1
        (by simpa [tr1, List.append_assoc] using hvalid) hcond1
    simpa [tr1, List.append_assoc] using And.intro a1 (And.intro a2 (And.intro a6 a7))
  | true =>
    obtain ⟨hthR1, hyReach, hyPa⟩ := hr1 rfl
    have hproj2 : proj (tr1 ++ [Entry.report t .excessiveRetransmission]) = proj tr1 := by
      rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]
    have hr1Cond : TimerAuxCond net cfg a tr1 t .reportR1 :=
      ⟨o.seq, Or.inr hpos1,
        by rw [congrArg Prod.fst hth1, hthR1, hr1Eq1 3]; exact hyReach,
        by rw [hproj1]; exact hyPa⟩
    obtain ⟨htr2, hno2, _⟩ :=
      endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr1 reopened t
        .reportR1 htr1 hno1 ht1 (fun _ => hbar1)
        (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj2, hproj1]; exact hval0) hr1Cond trivial
    dsimp only [TimerAuxEntry.toEntry] at htr2 hno2
    have ht2 : ∀ z ∈ tr1 ++ [Entry.report t .excessiveRetransmission], z.time ≤ t := fun z hz => by
      rcases List.mem_append.mp hz with h | h
      · exact ht1 z h
      · obtain rfl := List.mem_singleton.mp h; exact le_refl _
    have hntRep : TcpLayerTopTimersUserTimeout.IsNonWireTxRx
        (Entry.report t .excessiveRetransmission : Entry Msg) :=
      ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
       (fun _ h => by cases h), (fun _ h => by cases h)⟩
    have hreact2 : ∀ i x m, tr1[i]? = some (.received x m) →
        rtoAtReaction cfg.rto a (tr1 ++ [Entry.report t .excessiveRetransmission]) i =
          rtoAtReaction cfg.rto a tr1 i := by
      intro i x m hi
      have hlen := (List.getElem?_eq_some_iff.mp hi).1
      change i < (tr ++ [Entry.negativeAdvice t]).length at hlen
      rw [List.length_append, List.length_singleton] at hlen
      have hilt : i < tr.length := by
        by_contra hge
        have hieq : i = tr.length := by omega
        subst hieq
        change (tr ++ [Entry.negativeAdvice t])[tr.length]? = some (.received x m) at hi
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hi; cases hi
      have hboth := TcpLayerTopHandshakeTickTrace.rtoAtReaction_append_nonReaction cfg.rto a tr
        (Entry.negativeAdvice t) [Entry.report t .excessiveRetransmission] rfl hilt
      have hadv := TcpLayerTopHandshakeReclaim.rtoAtReaction_snoc_nonReaction cfg.rto a tr
        (Entry.negativeAdvice t) rfl hilt
      simpa [tr1, List.append_assoc] using hboth.trans hadv.symm
    obtain ⟨_, _, _, _, _, _, _, _, _, hcondStep2⟩ :=
      deferred_r2_cond_snoc_metadata cfg a tr1 t (Entry.report t .excessiveRetransmission) o
        heo1 ho1 (by rw [hproj1]; exact hprobeSome) hntRep
        hproj2 (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) hreact2
    have hcond2 : TimerCloseCond cfg a (tr1 ++ [Entry.report t .excessiveRetransmission]) t kind :=
      hcondStep2 kind hkind (fun r2 hr2 => hr2Shape r2 ((congrArg Prod.snd hth1).symm.trans hr2)) hcond1
    have hnoab2 : (tr1 ++ [Entry.report t .excessiveRetransmission]).any Entry.abortCall = false := by
      rw [List.any_append, List.any_append, hno_abort]; rfl
    have heq : tr ++ (Entry.negativeAdvice t :: [Entry.report t .excessiveRetransmission]) =
        tr1 ++ [Entry.report t .excessiveRetransmission] := by simp [tr1, List.append_assoc]
    simp only [↓reduceIte] at hvalid ⊢
    obtain ⟨a1, a2, _, _, _, a6, a7⟩ :=
      endpointTraceUntimed_and_noPending_append_timer_close cfgOf secret net tolPpm cfg a
        (tr1 ++ [Entry.report t .excessiveRetransmission]) reopened t kind htr2 hno2 ht2 hnoab2
        (by rw [← heq]; exact hvalid) hcond2
    rw [heq]
    exact ⟨a1, a2, a6, a7⟩

/-- `TimerCloseCond .r2Timeout` on any waiting deferred handoff reaching `RtoR2Hit`. -/
theorem deferred_r2_close_cond {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hr2s : row.retrans.r2_syn_ms = 180000#u64)
    (hrec : RowRecovery row inc) (horig : DeferredOriginFacts row inc)
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened)
    (huna_le : row.retrans.una_since.val ≤ now.val)
    (hprobe_le : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ now.val)
    (hret : row.timers.retransmit.val ≤ now.val)
    (hr2 : RtoR2Hit row now)
    (armed : row.timers.retransmit ≠ seq.FAR) :
    TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val .r2Timeout := by
  obtain ⟨hut, hece⟩ := ecn_release_deadlines hrm hft hntw hiss huna
    ⟨hret, (u64_lt_far_iff _).mpr armed⟩
  obtain ⟨_, hpos, _, _, _⟩ :=
    deferred_rtoStallSince_and_count (now := now) hrm hft hntw hiss huna hdef hrec horig htr armed
  obtain ⟨_, hth2⟩ := deferred_thresholds_of_row hrm hft hiss huna hdef horig htr
  obtain ⟨r2, hr2Th, hr2Reach, hnoPa⟩ :=
    (deferred_r2_iff hrm hft hntw hiss huna hdef hr2s hrec horig htr huna_le hprobe_le armed).mpr hr2
  have hr2Reach' : reached inc.agreed (entries inc.log ++ [.timerExpired now.val])
      (UInt32.ofNat row.send.una.val) now.val r2 = true := by
    rw [hth2] at hr2Th
    by_cases hsyn : row.send.una = row.send.iss
    · simp only [hsyn, ↓reduceIte, Option.some.injEq] at hr2Th
      subst hr2Th; exact hr2Reach
    · simp only [hsyn, ↓reduceIte] at hr2Th
      by_cases hf : row.settings.r2_ms = seq.FAR
      · simp [hf] at hr2Th
      · simp only [hf, ↓reduceIte, Option.some.injEq] at hr2Th
        subst hr2Th; exact hr2Reach
  refine ⟨hut, ⟨_, r2, hnoPa, hpos, hr2Th, hr2Reach', ?_⟩, ?_⟩
  · intro hawait _ _
    have hsynIff := synAcked_false_iff_una_eq_iss hrm hft hiss huna htr
    have hsyn : row.send.una = row.send.iss := by
      unfold awaitingSynAck at hawait
      have h2 := (Bool.and_eq_true _ _).mp hawait |>.2
      exact hsynIff.mp (by
        cases hb : (sndState inc.agreed inc.proto).synAcked with
        | false => rfl
        | true => change (!(sndState inc.agreed inc.proto).synAcked) = true at h2; rw [hb] at h2; cases h2)
    have hmax : row.send.max.val = row.send.iss.val := by rw [← huna, hsyn]
    have hnosyn := (hrm.unsent_syn_no_syns hft hmax).1
    have hiss_n := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil
      inc.agreed inc.proto hnosyn
    unfold awaitingSynAck at hawait
    have h1 := (Bool.and_eq_true _ _).mp hawait |>.1
    change (sndState inc.agreed inc.proto).iss.isSome = true at h1
    rw [hiss_n] at h1; cases h1
  · intro i x m hi ha heceF hmay hred c hc hcw hno
    exact hece i x m hi ha heceF hmay hred c hc hcw
      (fun j hj1 hj2 e' he' => by cases e' <;> exact hno j hj1 hj2 _ he')

/-- `TimerCloseCond .r2ToListen` on a passive `SYN-RECEIVED` waiting deferred handoff
reaching `RtoR2Hit`. -/
theorem deferred_r2ToListen_cond {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hst : row.state = .SynReceived) (hpass : passiveOpen inc.proto = true)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hr2s : row.retrans.r2_syn_ms = 180000#u64)
    (hrec : RowRecovery row inc) (horig : DeferredOriginFacts row inc)
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened)
    (huna_le : row.retrans.una_since.val ≤ now.val)
    (hprobe_le : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ now.val)
    (hret : row.timers.retransmit.val ≤ now.val)
    (hr2 : RtoR2Hit row now)
    (armed : row.timers.retransmit ≠ seq.FAR) :
    TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val .r2ToListen := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hntw : row.state ≠ .TimeWait := by rw [hst]; intro h; cases h
  exact ⟨deferred_r2_close_cond hrm hft hntw hiss huna hdef hr2s hrec horig htr huna_le hprobe_le
      hret hr2 armed,
    by show phase inc.agreed inc.proto = .synReceived; rw [hrm.phase_eq]; simp [rowPhase, hst],
    hpass⟩

/-- When `RtoR2Hit` holds on a waiting deferred handoff, the R1 report threshold is
also reached on the pre-expiry trace (since `retransmissions + 1 > 3 → retransmissions ≥ 3`). -/
theorem deferred_r1_of_r2 {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hrec : RowRecovery row inc) (horig : DeferredOriginFacts row inc)
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened)
    (hr2 : RtoR2Hit row now) :
    let y := UInt32.ofNat row.send.una.val
    (thresholds tcpEndpointConfig inc.agreed (entries inc.log) y).1 = .timeouts 3 ∧
    reached inc.agreed (entries inc.log) y now.val (.timeouts 3) = true ∧
    probesAnswered inc.agreed inc.proto = false := by
  dsimp only
  obtain ⟨_, _, hcnt⟩ := hrec.retryDeferred hft huna hdef
  obtain ⟨hth1, _⟩ := deferred_thresholds_of_row hrm hft hiss huna hdef horig htr
  have hpaIff : (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes) ↔
      probesAnswered inc.agreed inc.proto = true := (hrm.alive_sync hft).2.2 hntw
  have hnoPa : probesAnswered inc.agreed inc.proto = false := by
    cases hp : probesAnswered inc.agreed inc.proto with
    | false => rfl
    | true =>
      have ⟨hw0, hpy⟩ := hpaIff.mpr hp
      by_cases hsyn : row.send.una = row.send.iss
      · rw [hrm.syn_probe_unanswered hft hsyn] at hpy; cases hpy
      · exact (hr2.2.2.2.2 ⟨hsyn, hw0, hpy⟩).elim
  have hge3 : 3 ≤ row.retrans.retransmissions.val := by
    have hgt : 3 < (rtoExpiryCount row).val := by
      have hr1 : conn.R1_RETRANSMISSIONS.val = 3 := by rw [conn.R1_RETRANSMISSIONS]; rfl
      rw [← hr1]; exact hr2.2.1
    have hact := rtoExpiryCount_of_eligible row hr2.1 hr2.2.2.2.2
    have hsat := core.num.U8.saturating_add_val_eq row.retrans.retransmissions 1#u8
    have h1 : (1#u8).val = 1 := rfl
    rw [hact, hsat, h1] at hgt
    omega
  have hleCnt : row.retrans.retransmissions.val ≤
      retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
    rw [hcnt]; exact Nat.min_le_left _ _
  have h3 : 3 ≤ retransmissionTimeouts inc.agreed (entries inc.log)
      (UInt32.ofNat row.send.una.val) := hge3.trans hleCnt
  exact ⟨hth1, decide_eq_true h3, hnoPa⟩

/-- Helper: when `RtoR2Hit` holds on a waiting deferred handoff, `o.probe` is `some` whenever
`zeroWindowRegime` holds, and `(thresholds ...).2` always has shape `.timeoutsAndElapsed`. -/
private theorem deferred_r2_meta_helpers {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64} {o : DeferredSend}
    (hrm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hdef : row.retrans.first_handoff = .Deferred)
    (horig : DeferredOriginFacts row inc)
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened)
    (ho : deferredRtoOrigin inc.agreed (entries inc.log) = some o)
    (hr2 : RtoR2Hit row now)
    (armed : row.timers.retransmit ≠ seq.FAR) :
    o.seq = UInt32.ofNat row.send.una.val ∧
    (zeroWindowRegime inc.agreed inc.proto = true → o.probe.isSome = true) ∧
    (∀ r2, (thresholds tcpEndpointConfig inc.agreed (entries inc.log) o.seq).2 = some r2 →
      ∃ n ms, r2 = .timeoutsAndElapsed n ms) := by
  obtain ⟨o', ho', hoseq, _, _, harmedFacts⟩ := horig.origin_shape hft huna hdef
  have hoprobe := (harmedFacts armed).1
  obtain rfl : o = o' := Option.some.inj (ho.symm.trans ho')
  obtain ⟨_, hth2⟩ := deferred_thresholds_of_row hrm hft hiss huna hdef horig htr
  refine ⟨hoseq, ?_, ?_⟩
  · intro hzw
    have hsynIff := synAcked_false_iff_una_eq_iss hrm hft hiss huna htr
    have hnotSyn : row.send.una ≠ row.send.iss := by
      intro hs
      unfold zeroWindowRegime at hzw
      rw [hsynIff.mpr hs] at hzw; cases hzw
    have hw0 : row.send.window = 0#u64 :=
      (zeroWindowRegime_iff_window_zero hrm hft hntw hiss huna hnotSyn).mp hzw
    have hpFin : row.retrans.probe_since.val < seq.FAR.val := by
      have h1 := hr2.1
      simpa [hnotSyn, hw0] using h1
    have hpNe : row.retrans.probe_since ≠ seq.FAR := (u64_lt_far_iff _).mp hpFin
    rw [hoprobe]
    simp [hnotSyn, hw0, hpNe]
  · intro r2 hr2Th
    rw [hoseq, hth2] at hr2Th
    by_cases hsyn : row.send.una = row.send.iss
    · simp only [hsyn, ↓reduceIte, Option.some.injEq] at hr2Th
      exact ⟨4, 180000, hr2Th.symm⟩
    · simp only [hsyn, ↓reduceIte] at hr2Th
      by_cases hf : row.settings.r2_ms = seq.FAR
      · simp [hf] at hr2Th
      · simp only [hf, ↓reduceIte, Option.some.injEq] at hr2Th
        exact ⟨4, row.settings.r2_ms.val, hr2Th.symm⟩

/-- The endpoint entries logged by `backoff_waiting_first` on a waiting deferred handoff:
`.timerExpired now.val`, plus `.negativeAdvice now.val` when `RtoR1Due`, plus
`.report now.val .excessiveRetransmission` when R1 is newly crossed with reports on. -/
noncomputable def waitingBackoffEntries {B E : Type} (row : conn.Conn B E) (now : U64) :
    List (Entry Msg) :=
  let na : Bool := @decide (RtoR1Due row now) (Classical.propDecidable _)
  let rep : Bool := na && !row.retrans.r1_advised &&
    (match row.settings.reports with | .On => true | .Off => false)
  rtoBackoffEntries now.val none false na rep

/-- `TimerAuxCond .timerExpired` and full `Inc.Ok` / `NoPendingEndpointObligations` /
`proto` preservation for `waitingBackoffEntries` on any waiting deferred handoff
below R2. -/
theorem deferred_backoff_ok {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hr2s : row.retrans.r2_syn_ms = 180000#u64)
    (hrec : RowRecovery row inc) (horig : DeferredOriginFacts row inc)
    (huna_le : row.retrans.una_since.val ≤ now.val)
    (hprobe_le : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ now.val)
    (hret : row.timers.retransmit.val ≤ now.val)
    (hnoR2 : ¬ RtoR2Hit row now)
    (hok : inc.Ok cfgOf secret 0 tcpEndpointConfig)
    (htimes : ∀ ev ∈ inc.log, ∀ t, ev.time = some t → t ≤ now.val)
    (armed : row.timers.retransmit ≠ seq.FAR) :
    let es := waitingBackoffEntries row now
    let after := Inc.appendOwn inc (es.map Ev.entry)
    after.Ok cfgOf secret 0 tcpEndpointConfig ∧
    NoPendingEndpointObligations tcpEndpointConfig after.agreed (entries after.log)
      after.start.isReopened ∧
    after.proto = inc.proto := by
  dsimp only
  obtain ⟨net, hnet, hown, htr⟩ := hok
  obtain ⟨hut, hece⟩ := ecn_release_deadlines hrm hft hntw hiss huna
    ⟨hret, (u64_lt_far_iff _).mpr armed⟩
  obtain ⟨_, hpos, _, _, hcntAfter⟩ :=
    deferred_rtoStallSince_and_count (now := now) hrm hft hntw hiss huna hdef hrec horig htr armed
  obtain ⟨hth1, _⟩ := deferred_thresholds_of_row hrm hft hiss huna hdef horig htr
  have hcond : TimerAuxCond net tcpEndpointConfig inc.agreed (entries inc.log) now.val .timerExpired := by
    refine ⟨hut, ?_, ?_⟩
    · intro y hy r2 hr2Th hr2Reach
      obtain rfl := Option.some.inj (hy.symm.trans hpos)
      change probesAnswered inc.agreed inc.proto = true
      cases hp : probesAnswered inc.agreed inc.proto with
      | true => rfl
      | false =>
        exact (hnoR2 ((deferred_r2_iff hrm hft hntw hiss huna hdef hr2s hrec horig htr
          huna_le hprobe_le armed).mp ⟨r2, hr2Th, hr2Reach, hp⟩)).elim
    · intro i x m _ hi ha heceF hmay hred c hc hcw hno
      exact hece i x m hi ha heceF hmay hred c hc hcw
        (fun j hj1 hj2 e' he' => by cases e' <;> exact hno j hj1 hj2 _ he')
  have hr1Cond : (@decide (RtoR1Due row now) (Classical.propDecidable _) &&
      !row.retrans.r1_advised &&
      match row.settings.reports with | .On => true | .Off => false) = true →
      ∃ y n, earliestRtoPosition inc.agreed (entries inc.log) = some y ∧
        (thresholds tcpEndpointConfig inc.agreed (entries inc.log) y).1 = .timeouts n ∧
        n ≤ retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val]) y ∧
        probesAnswered inc.agreed inc.proto = false := by
    intro hrep
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrep
    have hr1 : RtoR1Due row now := hrep.1.1
    have hge3 : 3 ≤ retransmissionTimeouts inc.agreed
        (entries inc.log ++ [.timerExpired now.val]) (UInt32.ofNat row.send.una.val) := by
      have hr1v : conn.R1_RETRANSMISSIONS.val = 3 := by rw [conn.R1_RETRANSMISSIONS]; rfl
      have h3 := hr1.2.1
      rw [hr1v, hcntAfter] at h3
      exact h3.trans (Nat.min_le_left _ _)
    have hpaIff : (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes) ↔
        probesAnswered inc.agreed inc.proto = true := (hrm.alive_sync hft).2.2 hntw
    have hnoPa : probesAnswered inc.agreed inc.proto = false := by
      cases hp : probesAnswered inc.agreed inc.proto with
      | false => rfl
      | true =>
        have ⟨hw0, hpy⟩ := hpaIff.mpr hp
        by_cases hsyn : row.send.una = row.send.iss
        · rw [hrm.syn_probe_unanswered hft hsyn] at hpy; cases hpy
        · exact (hr1.2.2 ⟨hsyn, hw0, hpy⟩).elim
    exact ⟨UInt32.ofNat row.send.una.val, 3, hpos, hth1, hge3, hnoPa⟩
  obtain ⟨htr', hno', _⟩ := TcpLayerTopTimersRtoRfc.rto_backoff_burst_rfc cfgOf secret net 0
    tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened now.val none false
    (@decide (RtoR1Due row now) (Classical.propDecidable _))
    (@decide (RtoR1Due row now) (Classical.propDecidable _) && !row.retrans.r1_advised &&
      match row.settings.reports with | .On => true | .Off => false)
    htr hrm.no_pending_obl (TcpLayerTopTimersTickEcnRfc.entries_time_le htimes)
    (fun h => by cases h) hcond (fun _ h => by cases h) hr1Cond
  have hlog : entries (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).log =
      entries inc.log ++ waitingBackoffEntries row now := by
    rw [appendOwn_entries, entries_map_entry]
  refine ⟨⟨net, hnet, ?_, ?_⟩, ?_, ?_⟩
  · intro ev hev
    change ev ∈ inc.own ++ (waitingBackoffEntries row now).map Ev.entry at hev
    rcases List.mem_append.mp hev with h1 | h2
    · exact hown ev h1
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h2
      rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> trivial
  · rw [hlog]; exact htr'
  · rw [hlog]; exact hno'
  · change proj (entries (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).log) =
      inc.proto
    rw [hlog]
    exact TcpLayerTopTimersRtoRfc.proj_rtoBackoffEntries _ _ _ _ _ _

/-- `rto_sync` after `backoff_waiting_first` on a waiting deferred handoff. -/
theorem deferred_rto_sync_backoff {l l' : List (CallsEv Msg)} {nm : Nat}
    {r row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm r inc)
    (hstate : row.state = r.state)
    (hiss : r.send.iss.val ≤ r.send.una.val) (huna : r.send.una = r.send.max)
    (hdef : r.retrans.first_handoff = .Deferred)
    (hrec : RowRecovery r inc) (horig : DeferredOriginFacts r inc)
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened)
    (hrto : row.rtt.rto.val = min 60000 (2 * r.rtt.rto.val))
    (hsyn : row.rtt.short_syn_timeout = (r.rtt.short_syn_timeout || decide (r.send.una = r.send.iss)))
    (na rep : Bool) :
    Fld.rto_sync.holds lwB lwE l' nm row
      (Inc.appendOwn inc ((rtoBackoffEntries now.val none false na rep).map Ev.entry)) := by
  simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry, rtoAfter_backoff,
    hstate]
  intro four
  obtain ⟨hpos, _, _⟩ := hrec.retryDeferred four huna hdef
  obtain ⟨o, ho, _, _, hosyn, _⟩ := horig.origin_shape four huna hdef
  have hsynIff := synAcked_false_iff_una_eq_iss hrm four hiss huna htr
  have hepos : (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true := by
    rw [hpos]; rfl
  have hawaitEq : (awaitingSynAck inc.agreed (proj (entries inc.log)) ||
      (deferredRtoOrigin inc.agreed (entries inc.log)).any (·.syn)) =
      decide (r.send.una = r.send.iss) := by
    rw [ho, Option.any_some, hosyn]
    by_cases heq : r.send.una = r.send.iss
    · simp [heq]
    · have hack : (sndState inc.agreed inc.proto).synAcked = true := by
        cases ha : (sndState inc.agreed inc.proto).synAcked with
        | false => exact (heq (hsynIff.mp ha)).elim
        | true => rfl
      change (awaitingSynAck inc.agreed inc.proto || decide (r.send.una = r.send.iss)) = _
      simp [awaitingSynAck, heq, hack]
  rw [TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_timerExpired tcpEndpointConfig.rto inc.agreed
    (entries inc.log) now.val hepos, hawaitEq]
  have hcap : tcpEndpointConfig.rto.cap = some 60000 := rfl
  rw [hcap]
  dsimp only
  obtain ⟨hrto0, hss0⟩ := hrm.rto_sync four
  constructor
  · rw [hrto]; push_cast; exact min_le_min (le_refl _) (by linarith)
  · rw [hsyn, hss0]
    by_cases heq : r.send.una = r.send.iss
    · have hnoAck : (sndState inc.agreed (proj (entries inc.log))).synAcked = false :=
        hsynIff.mpr heq
      have hsamples : RttSamplesOk inc.agreed (entries inc.log) :=
        htr.2.2.2.2.2.2.2.2.1
      have hnoRtt := TcpLayerTopTimersTickRto.no_rtt_before_syn_ack inc.agreed (entries inc.log)
        hsamples hnoAck
      rcases TcpLayerTopTimersTickRto.rtoAfter_short_syn_or_initial tcpEndpointConfig.rto
          inc.agreed (entries inc.log) (by decide) hnoRtt hnoAck
          (horig.deferred_syn_prefix four heq) with hshort | hsame
      · simp [hshort, heq]
      · have hlt : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto < 3000 := by
          rw [hsame]; decide
        simp [heq, hlt]
    · simp [heq]

end DeferredRfc

/-! ## Section 2: Unified native tick shape for `unheld` and `heldExpiry` -/

section UnifiedShape

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Unified post-idle, pre-`retransmit_timeout` state produced by `output.Conn.tick`
for both `unheld` (`TickDeferredDue`) and `heldExpiry`
(`TickHeldDeferred ∧ DeferredDeadlineDue`). -/
structure DeferredReady (row rowI ready : conn.Conn Bf Rn) (now : U64) : Prop where
  idle : IdleKept ({ row with now := now, owes := true } : conn.Conn Bf Rn) rowI now
  fields_eq : ready = rowI ∨ ∃ (mask : U8) (deadline : U64),
    ready = { rowI with
      incarnation.ecn := TcpLayerTier1.releasedEcn rowI,
      incarnation.timers.retransmit := deadline,
      incarnation.cold_mask := mask } ∧
    (mask.val &&& conn.COLD_DEFERRED.val) = (rowI.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    ColdMaskSound ready ∧
    deadline.val = row.retrans.una_since.val + row.rtt.rto.val
  timer_hold_false : ready.ecn.timer_hold = false
  cold_sound : ColdMaskSound ready
  deferred_bit : (ready.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (rowI.cold_mask.val &&& conn.COLD_DEFERRED.val)

/-- A deferred retry uses only the ECN fields kept by pacing release
before it installs its own reduction marker. -/
theorem DeferredReady.ecn_with_reduction
    {row rowI ready : conn.Conn Bf Rn} {now : U64}
    (prepared : DeferredReady row rowI ready now) (reduced : U64) :
    { ready.ecn with reduced_until := reduced } =
      { row.ecn with timer_hold := false, reduced_until := reduced } := by
  obtain ⟨_, _, _, _, _, _, idle⟩ := idleKept_eq prepared.idle
  rcases prepared.fields_eq with rfl | ⟨_, _, rfl, _⟩
  · rw [idle]
    have clear : row.ecn.timer_hold = false := by
      have clear := prepared.timer_hold_false
      rw [idle] at clear
      exact clear
    cases ecn : row.ecn
    simp only [ecn] at clear ⊢
    simp [clear]
  · simp [idle, TcpLayerTier1.releasedEcn]

/-- Named field equalities between `ready` and `rowI`. -/
private structure ReadyFields (ready rowI : conn.Conn Bf Rn) : Prop where
  state : ready.state = rowI.state
  send : ready.send = rowI.send
  retrans : ready.retrans = rowI.retrans
  rtt : ready.rtt = rowI.rtt
  rtt_config : ready.rtt_config = rowI.rtt_config
  settings : ready.settings = rowI.settings
  reports : ready.reports = rowI.reports
  reopen : ready.reopen = rowI.reopen
  opened : ready.opened = rowI.opened
  probe_answered : ready.probe_answered = rowI.probe_answered
  idle : ready.idle = rowI.idle
  keep_alive_ms : ready.keep_alive_ms = rowI.keep_alive_ms
  user_timeout_ms : ready.user_timeout_ms = rowI.user_timeout_ms
  keep_alive_at : ready.keep_alive_at = rowI.keep_alive_at
  user_timeout_at : ready.user_timeout_at = rowI.user_timeout_at
  keep_alive_from : ready.keep_alive_from = rowI.keep_alive_from
  keep_alive_owed : ready.keep_alive_owed = rowI.keep_alive_owed
  timers_ack : ready.timers.ack = rowI.timers.ack
  timers_time_wait : ready.timers.time_wait = rowI.timers.time_wait
  timers_persist : ready.timers.persist = rowI.timers.persist
  timers_idle : ready.timers.idle = rowI.timers.idle
  ack_owed : ready.ack_owed = rowI.ack_owed
  owes : ready.owes = rowI.owes
  now : ready.now = rowI.now
  generation : ready.generation = rowI.generation
  ends : ready.ends = rowI.ends
  bound : ready.bound = rowI.bound
  reset : ready.reset = rowI.reset
  congestion : ready.congestion = rowI.congestion
  cc : ready.cc = rowI.cc
  agreed : ready.agreed = rowI.agreed
  send_cold : ready.send_cold = rowI.send_cold
  recv : ready.recv = rowI.recv
  recv_cold : ready.recv_cold = rowI.recv_cold
  send_buffer : ready.send_buffer = rowI.send_buffer
  recv_buffer : ready.recv_buffer = rowI.recv_buffer
  early : ready.early = rowI.early
  sacked : ready.sacked = rowI.sacked
  karn : ready.karn = rowI.karn
  resend : ready.resend = rowI.resend
  ecn_enabled : ready.ecn.enabled = rowI.ecn.enabled
  ecn_ece_owed : ready.ecn.ece_owed = rowI.ecn.ece_owed
  ecn_cwr_owed : ready.ecn.cwr_owed = rowI.ecn.cwr_owed
  probes_unanswered : ready.probes_unanswered = rowI.probes_unanswered
  last_heard : ready.last_heard = rowI.last_heard
  outstanding_since : ready.outstanding_since = rowI.outstanding_since
  tw_at_far : ready.tw_at_far = rowI.tw_at_far
  ack_delay_ms : ready.ack_delay_ms = rowI.ack_delay_ms
  challenge : ready.challenge = rowI.challenge
  tx_base_sum : ready.tx_base_sum = rowI.tx_base_sum
  tx_max_len : ready.tx_max_len = rowI.tx_max_len
  tos : ready.tos = rowI.tos
  hop_limit : ready.hop_limit = rowI.hop_limit
  nagle : ready.nagle = rowI.nagle
  has_rx_ack_window : ready.has_rx_ack_window = rowI.has_rx_ack_window
  last_rx_ack_window : ready.last_rx_ack_window = rowI.last_rx_ack_window
  ts_recent : ready.ts_recent = rowI.ts_recent
  last_ack_sent : ready.last_ack_sent = rowI.last_ack_sent

private theorem readyFields_of {row rowI ready : conn.Conn Bf Rn} {now : U64}
    (h : DeferredReady row rowI ready now) : ReadyFields ready rowI := by
  rcases h.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;>
    exact {
      state := rfl, send := rfl, retrans := rfl, rtt := rfl, rtt_config := rfl,
      settings := rfl, reports := rfl, reopen := rfl, opened := rfl, probe_answered := rfl,
      idle := rfl, keep_alive_ms := rfl, user_timeout_ms := rfl, keep_alive_at := rfl,
      user_timeout_at := rfl, keep_alive_from := rfl, keep_alive_owed := rfl,
      timers_ack := rfl, timers_time_wait := rfl, timers_persist := rfl, timers_idle := rfl,
      ack_owed := rfl, owes := rfl, now := rfl, generation := rfl, ends := rfl, bound := rfl,
      reset := rfl, congestion := rfl, cc := rfl, agreed := rfl, send_cold := rfl, recv := rfl,
      recv_cold := rfl, send_buffer := rfl, recv_buffer := rfl, early := rfl, sacked := rfl,
      karn := rfl, resend := rfl, ecn_enabled := rfl, ecn_ece_owed := rfl, ecn_cwr_owed := rfl,
      probes_unanswered := rfl, last_heard := rfl,
      outstanding_since := rfl, tw_at_far := rfl, ack_delay_ms := rfl, challenge := rfl,
      tx_base_sum := rfl, tx_max_len := rfl, tos := rfl, hop_limit := rfl, nagle := rfl,
      has_rx_ack_window := rfl, last_rx_ack_window := rfl, ts_recent := rfl, last_ack_sent := rfl }

/-- Named field equalities between `ready` and the pre-tick `row`. -/
private structure ReadyRowFields (ready row : conn.Conn Bf Rn) (now : U64) : Prop where
  state : ready.state = row.state
  send : ready.send = row.send
  retrans : ready.retrans = row.retrans
  rtt : ready.rtt = row.rtt
  rtt_config : ready.rtt_config = row.rtt_config
  settings : ready.settings = row.settings
  reports : ready.reports = row.reports
  reopen : ready.reopen = row.reopen
  opened : ready.opened = row.opened
  probe_answered : ready.probe_answered = row.probe_answered
  idle : ready.idle = row.idle
  keep_alive_ms : ready.keep_alive_ms = row.keep_alive_ms
  user_timeout_ms : ready.user_timeout_ms = row.user_timeout_ms
  now : ready.now = now
  generation : ready.generation = row.generation
  ends : ready.ends = row.ends
  bound : ready.bound = row.bound
  reset : ready.reset = row.reset
  congestion : ready.congestion = row.congestion
  cc : ready.cc = row.cc
  agreed : ready.agreed = row.agreed
  send_cold : ready.send_cold = row.send_cold
  recv : ready.recv = row.recv
  recv_cold : ready.recv_cold = row.recv_cold
  send_buffer : ready.send_buffer = row.send_buffer
  recv_buffer : ready.recv_buffer = row.recv_buffer
  early : ready.early = row.early
  sacked : ready.sacked = row.sacked
  karn : ready.karn = row.karn
  resend : ready.resend = row.resend
  ecn_ece_owed : ready.ecn.ece_owed = row.ecn.ece_owed
  ecn_cwr_owed : ready.ecn.cwr_owed = row.ecn.cwr_owed
  probes_unanswered : ready.probes_unanswered = row.probes_unanswered
  last_heard : ready.last_heard = row.last_heard
  outstanding_since : ready.outstanding_since = row.outstanding_since
  tw_at_far : ready.tw_at_far = row.tw_at_far
  ack_delay_ms : ready.ack_delay_ms = row.ack_delay_ms
  challenge : ready.challenge = row.challenge
  tx_base_sum : ready.tx_base_sum = row.tx_base_sum
  tx_max_len : ready.tx_max_len = row.tx_max_len
  tos : ready.tos = row.tos
  hop_limit : ready.hop_limit = row.hop_limit
  nagle : ready.nagle = row.nagle
  has_rx_ack_window : ready.has_rx_ack_window = row.has_rx_ack_window
  last_rx_ack_window : ready.last_rx_ack_window = row.last_rx_ack_window
  ts_recent : ready.ts_recent = row.ts_recent
  last_ack_sent : ready.last_ack_sent = row.last_ack_sent
  timers_ack : ready.timers.ack = row.timers.ack
  timers_time_wait : ready.timers.time_wait = row.timers.time_wait
  timers_persist : ready.timers.persist = row.timers.persist
  ack_owed : ready.ack_owed = row.ack_owed
  owes : ready.owes = true

private theorem readyRowFields_of {row rowI ready : conn.Conn Bf Rn} {now : U64}
    (h : DeferredReady row rowI ready now) : ReadyRowFields ready row now := by
  obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq h.idle
  rcases h.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;>
    exact {
      state := rfl, send := rfl, retrans := rfl, rtt := rfl, rtt_config := rfl,
      settings := rfl, reports := rfl, reopen := rfl, opened := rfl, probe_answered := rfl,
      idle := rfl, keep_alive_ms := rfl, user_timeout_ms := rfl, now := rfl, generation := rfl,
      ends := rfl, bound := rfl, reset := rfl, congestion := rfl, cc := rfl, agreed := rfl,
      send_cold := rfl, recv := rfl, recv_cold := rfl, send_buffer := rfl, recv_buffer := rfl,
      early := rfl, sacked := rfl, karn := rfl, resend := rfl, ecn_ece_owed := rfl,
      ecn_cwr_owed := rfl, probes_unanswered := rfl, last_heard := rfl,
      outstanding_since := rfl, tw_at_far := rfl, ack_delay_ms := rfl, challenge := rfl,
      tx_base_sum := rfl, tx_max_len := rfl, tos := rfl, hop_limit := rfl, nagle := rfl,
      has_rx_ack_window := rfl, last_rx_ack_window := rfl, ts_recent := rfl, last_ack_sent := rfl,
      timers_ack := rfl, timers_time_wait := rfl, timers_persist := rfl, ack_owed := rfl,
      owes := rfl }

/-- The ready row keeps the ISS choice. -/
private theorem ready_isn {row rowI ready : conn.Conn Bf Rn} {now : U64}
    (h : DeferredReady row rowI ready now) : ready.isn = row.isn := by
  obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq h.idle
  rcases h.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]

/-- Native tick decomposition for `unheld` (`TickDeferredDue`). -/
private theorem tick_deferred_unheld_shape_exact
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cs l clk ro ao i row) (hnow : now = clk)
    (branch : TickDeferredDue row now)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok after) :
    HasFourTuple row.state ∧ row.state ≠ .TimeWait ∧ row.send.una = row.send.max ∧
    ∃ (rowI ready rowRto : conn.Conn Bf Rn) (ack : Bool) (ackAt persist wake : U64),
      DeferredReady row rowI ready now ∧
      output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst ready now = ok rowRto ∧
      (if rowRto.timers.ack.val ≤ now.val ∧ rowRto.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR
       else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack) ∧
      (let reached := (rowRto.timers.persist.val ≤ now.val ∧ rowRto.timers.persist.val < seq.FAR.val) ∧
          (rowRto.send_buffer.len.val - (rowRto.send.next.val - rowRto.send.una.val) = 0 ∨
           rowRto.send.next ≠ rowRto.send.una ∨ rowRto.state = .SynSent ∨ rowRto.state = .SynReceived)
       (reached → persist = seq.FAR) ∧ (¬ reached → persist = rowRto.timers.persist)) ∧
      wake.val = min rowRto.timers.retransmit.val
        (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))) ∧
      after = { rowRto with
        incarnation.ack_owed := ack,
        incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } } := by
  obtain ⟨htw, hwake, hnoIdle, hret, hnoOut, hnoHold⟩ := branch
  have hft : HasFourTuple row.state :=
    TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv (Or.inl hwake)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr⟩ := inv.slot_wf
  obtain ⟨_, _, hunaNext, hnextMax, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hrm, _⟩ := hfr hft
  have hntw : row.state ≠ .TimeWait := fun ht => by
    have hfar := hrm.tw_retransmit_clear ht
    rw [hfar] at hret; exact Nat.lt_irrefl _ hret.2
  have huna : row.send.una = row.send.max := UScalar.eq_of_val_eq (by omega)
  have hle : row.now.val ≤ now.val := by rw [hnow]; exact inv.row_now_le
  have hbump : (if row.now.val < now.val then now else row.now) = now := by
    split
    · rfl
    · exact UScalar.eq_of_val_eq (by omega)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := tick_premises inv hft
  have hspec := TcpLayerTopTimersTickRto.output_tick_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row now p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  dsimp only at hspec
  obtain ⟨row', htick, _, _, hwk⟩ := hspec
  obtain rfl : after = row' := ok_inj (run.symm.trans htick)
  obtain ⟨closed, rowI, hidl, _, hcf⟩ := hwk ⟨hwake, htw⟩
  obtain ⟨closed', rowI', hI, hct', hcf'⟩ := TcpLayerTopTimersTickRow.idle_due_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { ({ row with now := if row.now.val < now.val then now else row.now } : conn.Conn Bf Rn) with
      owes := true } now p1 (by simpa [keepAliveDeadline, userTimeoutDeadline] using p10)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hidl.symm.trans hI))
  have hcf0 : closed = false := by
    cases hc : closed
    · rfl
    · exfalso
      obtain ⟨hreach, _⟩ := hct' hc
      rcases hreach with ⟨_, hle1, hlt1, _⟩ | hfar
      · exact hnoIdle.1 ⟨hle1, hlt1⟩
      · rw [hbump] at hfar
        have hfar0 : TcpLayerTopTimersTickRow.idleUtAtFar row now := by
          simpa [TcpLayerTopTimersTickRow.idleUtAtFar] using hfar
        exact hnoIdle.2 hfar0
  have hidl' : alive.Conn.idle_due mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst ({ row with now := now, owes := true } : conn.Conn Bf Rn)
      now = ok (false, rowI) := by
    rw [hbump, hcf0] at hidl; exact hidl
  have hk : IdleKept ({ row with now := now, owes := true } : conn.Conn Bf Rn) rowI now :=
    (TcpLayerTopTimersTickCalmIdle.idle_due_kept
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      ({ row with now := now, owes := true } : conn.Conn Bf Rn) rowI now p1
      (by simpa [keepAliveDeadline, userTimeoutDeadline] using p10) hidl').1
  obtain ⟨rowRto, hrtoRun, ack, ackAt, persist, wake, hack, hpers, hw, hafter⟩ := hcf hcf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, fecn, _, _, fret, _⟩ := idleKept_fields hk
  have hretI : rowI.timers.retransmit.val ≤ now.val ∧ rowI.timers.retransmit.val < seq.FAR.val := by
    rw [fret]; exact hret
  have hnoHoldI : rowI.ecn.timer_hold = false := by rw [fecn]; exact hnoHold
  rw [ite_eq_left hretI] at hrtoRun
  simp only [hnoHoldI, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hrtoRun
  have hsoundI : ColdMaskSound rowI := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := idleKept_eq hk
    exact inv.cold_mask_sound
  refine ⟨hft, hntw, huna, rowI, rowI, rowRto, ack, ackAt, persist, wake,
    ⟨hk, Or.inl rfl, hnoHoldI, hsoundI, rfl⟩, hrtoRun, hack, ?_, hw, hafter⟩
  refine ⟨?_, ?_⟩
  · intro reached
    simpa only [ite_eq_left reached] using hpers
  · intro notReached
    simpa only [ite_eq_right notReached] using hpers

/-- Native retry with the exact persist-settlement guard. The persist result can be used without inspecting its guard. -/
theorem tick_deferred_unheld_shape
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cs l clk ro ao i row) (hnow : now = clk)
    (branch : TickDeferredDue row now)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok after) :
    HasFourTuple row.state ∧ row.state ≠ .TimeWait ∧ row.send.una = row.send.max ∧
    ∃ (rowI ready rowRto : conn.Conn Bf Rn) (ack : Bool) (ackAt persist wake : U64),
      DeferredReady row rowI ready now ∧
      output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst ready now = ok rowRto ∧
      (if rowRto.timers.ack.val ≤ now.val ∧ rowRto.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR
       else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack) ∧
      (persist = seq.FAR ∨ persist = rowRto.timers.persist) ∧
      wake.val = min rowRto.timers.retransmit.val
        (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))) ∧
      after = { rowRto with
        incarnation.ack_owed := ack,
        incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } } := by
  obtain ⟨four, notTw, noFlight, idleRow, ready, rowRto, ack, ackAt, persist, wake,
    prepared, retried, ackStep, persistStep, wakeStep, settled⟩ :=
    tick_deferred_unheld_shape_exact inv hnow branch run
  refine ⟨four, notTw, noFlight, idleRow, ready, rowRto, ack, ackAt, persist, wake,
    prepared, retried, ackStep, ?_, wakeStep, settled⟩
  rcases Classical.em _ with reached | notReached
  · exact Or.inl (persistStep.1 reached)
  · exact Or.inr (persistStep.2 notReached)

/-- Native tick decomposition for `heldExpiry`
(`TickHeldDeferred ∧ DeferredDeadlineDue`). -/
private theorem tick_deferred_heldExpiry_shape_exact
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cs l clk ro ao i row) (hnow : now = clk)
    (branch : TickHeldDeferred row now ∧ DeferredDeadlineDue row now)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok after) :
    HasFourTuple row.state ∧ row.state ≠ .TimeWait ∧ row.send.una = row.send.max ∧
    ∃ (rowI ready rowRto : conn.Conn Bf Rn) (ack : Bool) (ackAt persist wake : U64),
      DeferredReady row rowI ready now ∧
      output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst ready now = ok rowRto ∧
      (if rowRto.timers.ack.val ≤ now.val ∧ rowRto.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR
       else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack) ∧
      (let reached := (rowRto.timers.persist.val ≤ now.val ∧ rowRto.timers.persist.val < seq.FAR.val) ∧
          (rowRto.send_buffer.len.val - (rowRto.send.next.val - rowRto.send.una.val) = 0 ∨
           rowRto.send.next ≠ rowRto.send.una ∨ rowRto.state = .SynSent ∨ rowRto.state = .SynReceived)
       (reached → persist = seq.FAR) ∧ (¬ reached → persist = rowRto.timers.persist)) ∧
      wake.val = min rowRto.timers.retransmit.val
        (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))) ∧
      after = { rowRto with
        incarnation.ack_owed := ack,
        incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } } := by
  obtain ⟨⟨hrel, hdef⟩, hdue⟩ := branch
  have hrel' : TickEcnRelease row now := hrel
  unfold TickEcnRelease at hrel'
  have hft : HasFourTuple row.state :=
    TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv (Or.inl hrel'.2.1)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr⟩ := inv.slot_wf
  obtain ⟨_, _, hunaNext, hnextMax, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hrm, _⟩ := hfr hft
  have hntw : row.state ≠ .TimeWait := fun ht => by
    have hfar := hrm.tw_retransmit_clear ht
    have hlt := hrel'.2.2.2.1.2
    rw [hfar] at hlt; exact Nat.lt_irrefl _ hlt
  have hnoOut : ¬ row.send.una.val < row.send.max.val := hrel'.2.2.2.2.1
  have huna : row.send.una = row.send.max := UScalar.eq_of_val_eq (by omega)
  obtain ⟨_, rowI, rowRto, ack, ackAt, persist, wake, hk, hrelRun, hack, hpers, hw, hafter⟩ :=
    TcpLayerTopTimersTickEcnShape.tick_ecn_shape_native_exact _ _ _ _ inv hnow hrel run
  have hdefI : rowI.retrans.first_handoff = .Deferred := by
    rw [(idleKept_fields hk).2.2.2.2.2.2.1]; exact hdef
  obtain ⟨mask, deadline, hdeadVal, hrefRun, hrelStep⟩ :=
    TcpLayerTopTimersTickRto.tickEcnRelease_deferred_step
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      rowI now hdefI
  have hdead : deadline.val = row.retrans.una_since.val + row.rtt.rto.val := by
    rw [hdeadVal, (idleKept_fields hk).2.2.2.2.2.2.1,
      (idleKept_fields hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      Nat.min_eq_left (Nat.le_of_lt hdue.2)]
  have hreached : deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val := by
    rw [hdead]; exact hdue
  rw [ite_eq_left hreached, hrelRun] at hrelStep
  unfold TcpLayerTopTimersTickRto.deferredReleaseEcn at hrelStep hrefRun
  rw [ite_eq_left hreached] at hrelStep hrefRun
  obtain ⟨maskSpec, hrefSpec, hbitSpec⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { rowI with
      incarnation.ecn := TcpLayerTier1.releasedEcn rowI,
      incarnation.timers.retransmit := deadline }
  have hsound := (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound _ _ _ _ _ _ hrefRun).2
  have hmaskEq : mask = maskSpec := by
    have heq := ok_inj (hrefRun.symm.trans hrefSpec)
    exact congrArg (fun c : conn.Conn Bf Rn => c.incarnation.cold_mask) heq
  have hbit : (mask.val &&& conn.COLD_DEFERRED.val) =
      (rowI.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hmaskEq]; exact hbitSpec
  let ready : conn.Conn Bf Rn := { rowI with
    incarnation.ecn := TcpLayerTier1.releasedEcn rowI,
    incarnation.timers.retransmit := deadline,
    incarnation.cold_mask := mask }
  exact ⟨hft, hntw, huna, rowI, ready, rowRto, ack, ackAt, persist, wake,
    ⟨hk, Or.inr ⟨mask, deadline, rfl, hbit, hsound, hdead⟩, rfl, hsound, hbit⟩,
    hrelStep.symm, hack, hpers, hw, hafter⟩

/-- Native release and retry with the exact persist-settlement guard. The persist result can be used without inspecting its guard. -/
theorem tick_deferred_heldExpiry_shape
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cs l clk ro ao i row) (hnow : now = clk)
    (branch : TickHeldDeferred row now ∧ DeferredDeadlineDue row now)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok after) :
    HasFourTuple row.state ∧ row.state ≠ .TimeWait ∧ row.send.una = row.send.max ∧
    ∃ (rowI ready rowRto : conn.Conn Bf Rn) (ack : Bool) (ackAt persist wake : U64),
      DeferredReady row rowI ready now ∧
      output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst ready now = ok rowRto ∧
      (if rowRto.timers.ack.val ≤ now.val ∧ rowRto.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR
       else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack) ∧
      (persist = seq.FAR ∨ persist = rowRto.timers.persist) ∧
      wake.val = min rowRto.timers.retransmit.val
        (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))) ∧
      after = { rowRto with
        incarnation.ack_owed := ack,
        incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } } := by
  obtain ⟨four, notTw, noFlight, idleRow, ready, rowRto, ack, ackAt, persist, wake,
    prepared, retried, ackStep, persistStep, wakeStep, settled⟩ :=
    tick_deferred_heldExpiry_shape_exact inv hnow branch run
  refine ⟨four, notTw, noFlight, idleRow, ready, rowRto, ack, ackAt, persist, wake,
    prepared, retried, ackStep, ?_, wakeStep, settled⟩
  rcases Classical.em _ with reached | notReached
  · exact Or.inl (persistStep.1 reached)
  · exact Or.inr (persistStep.2 notReached)

end UnifiedShape

/-! ## Section 3: The 4 unified `retransmit_timeout` branches (`unheld` + `heldExpiry`) -/

section UnifiedBranches

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ### The records each branch keeps -/

/-- The row installed by a deferred R2 expiry, indexed by the native tick result. -/
inductive DeferredR2Installed (mem : memory.Memory M Bf Rn Rw Ow)
    (after : Tcp M Bf Rn Rw Ow) (slot : Usize) (row : conn.Conn Bf Rn) (now : U64) :
    Bool → Prop where
  | closed {current} (selected : SlotSome mem after slot current) (state : current.state = .Closed) :
      DeferredR2Installed mem after slot row now true
  | listen {current} (selected : SlotSome mem after slot current) (state : current.state = .Listen)
      (clock : current.now = now) (wake : current.timers.wake = seq.FAR)
      (port : current.ends.local_port = row.ends.local_port) (bound : current.bound = row.bound)
      (passive : row.opened = .Passive) (ordinary : row.reopen.from_tw = false) :
      DeferredR2Installed mem after slot row now false
  | timeWait {current} (selected : SlotSome mem after slot current) (state : current.state = .TimeWait)
      (clock : current.now = now) (quietTw : TcpLayerTopCloseSpec.isTimeWaitDue current now = false)
      (retry : current.timers.retransmit = seq.FAR) (timeout : current.user_timeout_at = seq.FAR)
      (ends : current.ends = row.ends)
      (quietWake : ¬ (current.timers.wake.val ≤ now.val ∧ current.timers.wake.val < seq.FAR.val))
      (quietFar : ¬ (now = seq.FAR ∧ current.incarnation.tw_at_far = true)) :
      DeferredR2Installed mem after slot row now false

/-- `TickRowRecords` of the tick of slot `at_` (row `row`) whose new records keep
`RecordsInv`. -/
def TickRowRecordsKeep (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (s s' : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (at_ : Usize) (row : conn.Conn Bf Rn) (clock : U64) : Prop :=
  ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
    (tcpHostForm config.receive_bytes key).At clock.val es ∧
    (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key s' cs' (l ++ es) ∧
      NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l es clock.val clock.val ∧
      (RecordsInv laws s cs → RecordsInv laws s' cs')

theorem TickRowRecordsKeep.records {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn}
    {clock : U64} (keep : TickRowRecordsKeep laws config key s s' cs l h at_ row clock) :
    TickRowRecords laws config key s' cs l h (slotRecordId at_ row) clock := by
  obtain ⟨es, rel, atNow, own, cs', reads, rows, nb, due, off, timed, _⟩ := keep
  exact ⟨es, rel, atNow, own, cs', reads, rows, nb, due, off, timed⟩

/-- A tick that leaves no connection in its slot keeps the records. -/
private theorem keep_of_gone {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn}
    {now : U64} {closed : Bool} (hslot : SlotSome mem s at_ row)
    (out : TickRowOut mem laws config key s l h at_ row now closed s')
    (rec : TickRowRecords laws config key s' cs l h (slotRecordId at_ row) now)
    (gone : ∀ r, SlotSome mem s' at_ r → ¬ HasFourTuple r.state) :
    TickRowRecordsKeep laws config key s s' cs l h at_ row now := by
  obtain ⟨es, rel, atNow, own, cs', reads, rows, nb, due, off, timed⟩ := rec
  exact ⟨es, rel, atNow, own, cs', reads, rows, nb, due, off, timed,
    fun hold => TcpLayerTopRowsInvPlusTimers.recordsInv_out_gone hold hslot out gone off⟩

/-- Two rows in one slot are the same row. -/
private theorem slot_eq {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {a b : conn.Conn Bf Rn}
    (ha : SlotSome mem s at_ a) (hb : SlotSome mem s at_ b) : a = b := by
  obtain ⟨_, _, _, ra⟩ := ha
  obtain ⟨_, _, _, rb⟩ := hb
  rw [ra] at rb
  exact Option.some.inj (ok_inj rb)

/-- `keep_of_gone` paired with its tick outcome. -/
private theorem keep_pair_of_gone {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn}
    {now : U64} {closed : Bool} (hslot : SlotSome mem s at_ row)
    (out : TickRowOut mem laws config key s l h at_ row now closed s')
    (rec : TickRowRecords laws config key s' cs l h (slotRecordId at_ row) now)
    (gone : ∀ r, SlotSome mem s' at_ r → ¬ HasFourTuple r.state) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      TickRowRecordsKeep laws config key s s' cs l h at_ row now :=
  ⟨out, keep_of_gone hslot out rec gone⟩

/-- The slot's row after a slot update is the written row. -/
private theorem slot_after_update {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {row' r : conn.Conn Bf Rn} (hup : SlotUpdate mem s s' at_ row')
    (hslot : SlotSome mem s' at_ r) : r = row' := by
  obtain ⟨_, _, _, hr⟩ := hslot
  exact (Option.some.inj (ok_inj (hup.at_row.symm.trans hr))).symm

private theorem ite_conn_left {P : Prop} {_ : Decidable P} (a b : conn.Conn Bf Rn) (hp : P) :
    (if P then a else b) = a :=
  ite_eq_left hp

/-- `R1Hit` and `R2Hit` depend only on `send`, `retrans`, `probe_answered`, `settings`,
so they transfer freely across `DeferredReady`. -/
private theorem r2Hit_ready_iff {row rowI ready : conn.Conn Bf Rn} {now : U64}
    (h : DeferredReady row rowI ready now) :
    R2Hit ready now ↔ RtoR2Hit row now := by
  have rr := readyRowFields_of h
  have hpa : ready.incarnation.probe_answered = row.incarnation.probe_answered := rr.probe_answered
  unfold R2Hit RtoR2Hit rtoExpiryCount
  rw [rr.send, rr.retrans, hpa, rr.settings]

private theorem r1Hit_ready_iff {row rowI ready : conn.Conn Bf Rn} {now : U64}
    (h : DeferredReady row rowI ready now) :
    R1Hit ready now ↔ RtoR1Due row now := by
  have rr := readyRowFields_of h
  have hpa : ready.incarnation.probe_answered = row.incarnation.probe_answered := rr.probe_answered
  unfold R1Hit RtoR1Due rtoExpiryCount
  rw [rr.send, rr.retrans, hpa]

/-- `tick_premises` for `ready` directly from `SlotInv` on `row`. -/
private theorem ready_retransmit_premises
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row rowI ready : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cs l clk ro ao i row) (hft : HasFourTuple row.state)
    (h : DeferredReady row rowI ready now) :
    ready.send.una.val ≤ ready.send.max.val ∧
    ready.send.max.val - ready.send.una.val ≤ 1073741826 ∧
    ready.congestion.mss.val ≤ 65535 ∧
    ready.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                         minimum := 1000#u64, maximum := some 60000#u64 } ∧
    (RttProofs.config ready.rtt_config).Valid ∧
    (RttProofs.tcp ready.rtt).Bounded ∧
    1000 ≤ ready.rtt.rto.val ∧ ready.rtt.rto.val ≤ 60000 := by
  obtain ⟨_, p2, p3, p4, p5, p6, p7, p8, p9, _⟩ := tick_premises inv hft
  have rr := readyRowFields_of h
  rw [rr.send, rr.congestion, rr.rtt, rr.rtt_config]
  exact ⟨p2, p3, p4, p5, p6, p7, p8, p9⟩

/-- Below R2, both deferred retry paths keep the selected SYN-RECEIVED row
and consume any due ACK or persist deadline. -/
theorem synRecv_deferred_retry_waiting_fields
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cs l clk ro ao i row) (clock : now = clk)
    (state : row.state = .SynReceived)
    (retry : TickDeferredDue row now ∨
      (TickHeldDeferred row now ∧ DeferredDeadlineDue row now))
    (notR2 : ¬ RtoR2Hit row now)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1) :
    row1.state = .SynReceived ∧ row1.now = now ∧ row1.send = row.send ∧ row1.ends = row.ends ∧
    ¬ (row1.timers.retransmit.val ≤ now.val ∧ row1.timers.retransmit.val < seq.FAR.val) ∧
    ¬ (row1.timers.ack.val ≤ now.val ∧ row1.timers.ack.val < seq.FAR.val) ∧
    ¬ (row1.timers.persist.val ≤ now.val ∧ row1.timers.persist.val < seq.FAR.val) := by
  have step :=
    retry.elim (fun unheld => tick_deferred_unheld_shape_exact inv clock unheld run)
      (fun held => tick_deferred_heldExpiry_shape_exact inv clock held run)
  obtain ⟨four, _, noFlight, _, ready, rowRto, _, ackAt, persist, _, prepared, timeout,
    ackStep, persistStep, _, settled⟩ := step
  obtain ⟨p2, p3, p4, p5, p6, p7, p8, p9⟩ := ready_retransmit_premises inv four prepared
  obtain ⟨out, evaluated, _, backoff⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ready now p2 p3 p4 p5 p6 p7 p8 p9
  have same : rowRto = out := ok_inj (timeout.symm.trans evaluated)
  subst rowRto
  have fields := readyRowFields_of prepared
  have empty : ready.send.max = ready.send.una := by rw [fields.send, noFlight]
  rcases backoff (fun hit => notR2 ((r2Hit_ready_iff prepared).mp hit)) with
    ⟨_, waiting⟩ | ⟨notEmpty, _⟩
  · classical
    let r1Hit : Prop := R1Hit ready now
    let marked : conn.Conn Bf Rn :=
      if r1Hit then
        { clearLimitedTransmit ready with
          incarnation.cold_mask := if ready.retrans.r1_advised then (clearLimitedTransmit ready).cold_mask
            else (clearLimitedTransmit ready).cold_mask ||| conn.COLD_RX,
          incarnation.retrans := { ready.retrans with
            retransmissions := rtoExpiryCount ready, r1_advised := true, negative_advice_owed := true },
          reports := r1Reports ready }
      else
        { clearLimitedTransmit ready with
          incarnation.retrans := { ready.retrans with retransmissions := rtoExpiryCount ready } }
    have markedBackoff : TcpLayerTopTimersTickRto.WaitingBackoff
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        marked out now := by
      have ite_conn_left_any : ∀ {P : Prop} (inst : Decidable P) (a b : conn.Conn Bf Rn),
          P → @ite _ P inst a b = a := fun _ _ _ h => ite_eq_left h
      have ite_conn_right_any : ∀ {P : Prop} (inst : Decidable P) (a b : conn.Conn Bf Rn),
          ¬ P → @ite _ P inst a b = b := fun _ _ _ h => ite_eq_right h
      by_cases h1 : r1Hit
      · simp only [marked, h1, ↓reduceIte]
        have h1' := h1; unfold r1Hit R1Hit at h1'; dsimp only at h1'
        rw [ite_conn_left_any _ _ _ h1'] at waiting
        exact waiting
      · simp only [marked, h1, ↓reduceIte]
        have h1' := h1; unfold r1Hit R1Hit at h1'; dsimp only at h1'
        rw [ite_conn_right_any _ _ _ h1'] at waiting
        exact waiting
    obtain ⟨rtt, deadline, _, _, positive, _, _, armed, result⟩ := markedBackoff
    have markedFields : marked.state = .SynReceived ∧ marked.now = now ∧
        marked.send = row.send ∧ marked.ends = row.ends := by
      by_cases hit : r1Hit <;> simp only [marked, hit, ↓reduceIte] <;>
        exact ⟨fields.state.trans state, fields.now, fields.send, fields.ends⟩
    have rowRtoFields : out.state = .SynReceived ∧ out.now = now ∧
        out.send = row.send ∧ out.ends = row.ends ∧ out.timers.retransmit = deadline := by
      rcases result with ⟨_, value⟩ | ⟨_, _, _, _, _, _, value⟩ <;> rw [value] <;>
        exact ⟨markedFields.1, markedFields.2.1, markedFields.2.2.1, markedFields.2.2.2, rfl⟩
    obtain ⟨state', now', send', ends', rtoAt⟩ := rowRtoFields
    rw [settled]
    dsimp only
    refine ⟨state', now', send', ends', ?_, ?_, ?_⟩
    · rw [rtoAt, armed]
      omega
    · split at ackStep
      · rw [ackStep.2]
        exact fun reached => (Nat.lt_irrefl _) reached.2
      · rename_i notDue
        rw [ackStep.2]
        exact notDue
    · by_cases reached : out.timers.persist.val ≤ now.val ∧ out.timers.persist.val < seq.FAR.val
      · rw [persistStep.1 ⟨reached, Or.inr (Or.inr (Or.inr state'))⟩]
        exact fun impossible => (Nat.lt_irrefl _) impossible.2
      · rw [persistStep.2 (fun condition => reached condition.1)]
        exact reached
  · exact (notEmpty empty).elim

/-- Branch C (R2 abort close): handles deferred SYN, open-window data, and ZWP when
`RtoR2Hit` fires and the row is not a `SYN-RECEIVED` return to `LISTEN` or `TIME-WAIT`. -/
private theorem deferred_r2_abort_branch
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI ready rowRto row1 : conn.Conn Bf Rn}
    {now : U64} {closed : Bool} {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l) (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now) (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hft : HasFourTuple row.state) (hntw : row.state ≠ .TimeWait)
    (huna : row.send.una = row.send.max) (hdef : row.retrans.first_handoff = .Deferred)
    (hwake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (hret : row.timers.retransmit.val ≤ now.val)
    (hretFar : row.timers.retransmit.val < seq.FAR.val)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1)
    (hready : DeferredReady row rowI ready now)
    (hrto : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst ready now = ok rowRto)
    {ack : Bool} {ackAt persist wake : U64}
    (hack : if rowRto.timers.ack.val ≤ now.val ∧ rowRto.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack)
    (hpers : persist = seq.FAR ∨ persist = rowRto.timers.persist)
    (hw : wake.val = min rowRto.timers.retransmit.val
      (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))))
    (hafter : row1 = { rowRto with
      incarnation.ack_owed := ack,
      incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } })
    (hr2 : RtoR2Hit row now)
    (hnsr : ¬ (row.state = .SynReceived ∧
      ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
        row.opened = conn.Opened.Passive)))
    (hinputs : DeferredHostInputs mem s cs)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
    TickRowRecordsKeep laws config key s s' cs l h at_ row now ∧
    DeferredR2Installed mem s' at_ row now closed := by
  have armed : row.timers.retransmit ≠ seq.FAR := fun h0 => by
    rw [h0] at hretFar; exact Nat.lt_irrefl _ hretFar
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  obtain ⟨p2, p3, p4, p5, p6, p7, p8, p9⟩ := ready_retransmit_premises hS hft hready
  obtain ⟨rowRto', hok2, hR2, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ready now p2 p3 p4 p5 p6 p7 p8 p9
  obtain rfl : rowRto = rowRto' := ok_inj (hrto.symm.trans hok2)
  have hr2Ready : R2Hit ready now := (r2Hit_ready_iff hready).mpr hr2
  have rr := readyRowFields_of hready
  have hnsrReady : ¬ (ready.state = .SynReceived ∧
      ((ready.reopen.from_tw = true ∧ ready.reopen.saved.isSome = true) ∨
        ready.opened = conn.Opened.Passive)) := by
    rw [rr.state, rr.reopen, rr.opened]; exact hnsr
  obtain ⟨_, _, habort⟩ := hR2 hr2Ready
  obtain ⟨rs, hrs, hrow2⟩ := habort hnsrReady
  obtain ⟨rs0, hrs0, _, hftw0⟩ := TcpLayerTopTimersTickRow.reopenState_none_total
  obtain rfl : rs = rs0 := hrs.symm.trans hrs0
  have hpersIte : (if (rowRto.timers.persist.val ≤ now.val ∧ rowRto.timers.persist.val < seq.FAR.val) ∧ True
      then persist = seq.FAR else persist = rowRto.timers.persist) := by
    have hptFar : rowRto.timers.persist = seq.FAR := by
      rw [hrow2]; exact TcpLayerTopTimersTickCloseSlot.timers_none.2.1
    have hnot : ¬ ((rowRto.timers.persist.val ≤ now.val ∧ rowRto.timers.persist.val < seq.FAR.val) ∧ True) := by
      rw [hptFar]; exact fun h0 => Nat.lt_irrefl _ h0.1.2
    rw [ite_eq_right hnot]
    rcases hpers with rfl | rfl
    · exact hptFar.symm
    · rfl
  have htail := tick_tail_closed (row2 := rowRto) (by rw [hrow2]) hack hpersIte hw
  rw [htail] at hafter
  rw [ite_conn_left _ _ ?hr1] at hrow2
  case hr1 => exact r1Hit_of_r2Hit hr2Ready
  have hrowF := hafter.trans hrow2
  let cleared := clearLimitedTransmit ready
  have hcm : ColdMaskSound cleared := coldMaskSound_clearLimitedTransmit ready hready.cold_sound
  have hcold : ColdMaskSound row1 := coldMaskSound_r2_cleared hcm
    (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW))
    (by unfold conn.COLD_DEFERRED conn.COLD_IW conn.COLD_TX; decide)
    (by unfold conn.COLD_DEFERRED conn.COLD_IW conn.COLD_RX; decide)
    (by rw [hrowF])
    (fun hc => coldTx_close_row (row := cleared) (row1 := row1) hc (by rw [hrowF])
      (by rw [hrowF]) (by rw [hrowF]) (by rw [hrowF]) (by rw [hrowF])
      (by rw [hrowF]) (by rw [hrowF]) (by rw [hrowF]; simp [cleared]) (by rw [hrowF]))
    (fun ha hc => coldRx_close_row (row := cleared) (row1 := row1) hc (by rw [hrowF])
      (by rw [hrowF]) (by rw [hrowF]; simp [cleared]) (by rw [hrowF]; exact hftw0)
      (by rw [hrowF]; exact ha.symm) (by rw [hrowF]) (by rw [hrowF])
      (by rw [hrowF]) (by rw [hrowF]))
  have hclk : row1.now.val ≤ s.clock.val := by rw [hrowF, rr.now, hnow]
  let fresh : Bool := match row.retrans.r1_advised, row.settings.reports with
    | false, conn.ReportSwitch.On => true | _, _ => false
  let entriesC : List (Entry Msg) := closeEntries now.val true fresh true .timeout .aborted
  let es : List (CallsEv Msg) := entriesC.map (closeEv (slotRecordId at_ row) (endsToPair row.ends))
  have hup := slotUpdate_raise (laws := laws) (row1 := row1) hmut
  have hE := closeEntries_close now.val true fresh true .timeout .aborted
  obtain ⟨hhost, hxopen, hxtime, hsilent, htime, howed⟩ :=
    closeEvs_frame (nm := slotRecordId at_ row) (p := endsToPair row.ends) hE
  have hlive : row.state ≠ .Closed := ne_closed_of_ft hft
  have hci := hRel.clock_inv
  have hlat : (tcpHostForm config.receive_bytes key).latest l = now.val := by
    rw [← hci.clock_eq, hnow]
  have hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ now.val := by
    rw [← hnow]; exact hci.host_time_le
  have hnone : row.reports.close = .None := hS.live_no_close_report hlive
  have hcr : TcpLayerTopTimersTickCloseRel.CloseReportOf conn.CloseReport.Aborted .aborted :=
    Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hrpr := TcpLayerTopTimersTickCloseRel.rowPendingReports_closed (row := row) (row1 := row1)
    (fresh := fresh) hcr hnone
    (by rw [hrowF])
    (by rw [hrowF, rr.reports, rr.retrans, rr.settings]
        cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl)
    (by rw [hrowF, rr.reports, rr.retrans, rr.settings]
        cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl)
    (by rw [hrowF, rr.reports, rr.retrans, rr.settings]
        cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl)
    (by rw [hrowF, rr.reports, rr.retrans, rr.settings]
        cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl)
    (by rw [hrowF, rr.reports, rr.retrans, rr.settings]
        dsimp only [fresh]
        cases row.retrans.r1_advised <;> cases row.settings.reports <;> simp)
  have hprs := closeEvs_prs (row0 := row) (row1 := row1) (l := l)
    (TcpLayerTopTimersTickCloseRel.pendingReportsFrom_closeEntries (slotRecordId at_ row)
      (endsToPair row.ends) now.val true fresh true .timeout .aborted)
    (TcpLayerTopTimersTickCloseRel.closeReport_slot hcr)
    (TcpLayerTopTimersTickCloseRel.closeReport_not_live hcr hnone)
    (TcpLayerTopTimersTickCloseRel.closeReport_ne_r1 hcr) hrpr
  have hpend' : row1.reports.pending = true ↔ rowPendingReports row1 ≠ [] :=
    ⟨fun _ => List.ne_nil_of_mem ((hrpr .aborted).2 (Or.inl rfl)), fun _ => by rw [hrowF]⟩
  have hstClosed : row1.state = .Closed := by rw [hrowF]
  have hslot1 : ∀ (cs1 : Nat → List (Inc Msg)) (l1 : List (CallsEv Msg)),
      SlotInv laws config key cs1 l1 s.clock (row1.reports.pending || s.reports_owed)
        (row1.retrans.negative_advice_owed || s.advice_owed) at_ row1 := fun cs1 l1 =>
    slotInv_closed (row0 := row) (row1 := row1) hS hft hstClosed hclk
      (fun h0 => (Bool.or_eq_false_iff.1 h0).1) (fun h0 => (Bool.or_eq_false_iff.1 h0).1)
      hcold
      (by rw [hrowF]; exact congrArg (·.storage) rr.recv_buffer)
      (by rw [hrowF]; exact congrArg (·.storage) rr.send_buffer)
      (by rw [hrowF]; exact congrArg (·.rows) rr.early)
      (by rw [hrowF]; exact congrArg (·.rows) rr.sacked)
      (by rw [hrowF, rr.recv_buffer]; exact ringWf_cleared hS.slot_wf.1)
      (by rw [hrowF, rr.send_buffer]; exact ringWf_cleared hS.slot_wf.2.1)
      (by rw [hrowF]; exact runsInv_cleared _ _ _ _)
      (by rw [hrowF]; exact runsInv_cleared _ _ _ _)
      (by rw [hrowF]; exact congrArg (·.edge) rr.recv)
      (by rw [hrowF]; exact congrArg (·.next) rr.recv)
      (by rw [hrowF]; exact rr.ack_delay_ms)
      (by rw [hrowF]; exact rr.challenge)
      (by rw [hrowF]; exact congrArg (·.challenge_limit) rr.settings)
      (by rw [hrowF]; exact rr.keep_alive_ms)
      (by rw [hrowF]; exact rr.user_timeout_ms)
      (by rw [hrowF]; exact rr.idle)
      (by rw [hrowF]; exact congrArg (·.r2_syn_ms) rr.retrans)
      (by rw [hrowF]; exact rr.rtt_config)
      (by rw [hrowF]; rfl) (by rw [hrowF])
      (by rw [hrowF]; exact (TcpLayerTopCloseHelpers.coldMask_clear_deferred_iw _).1)
      (by rw [hrowF]) (by rw [hrowF]) (by rw [hrowF]) (by rw [hrowF])
  have framed := TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log
    (recordsFit := fun cs1 =>
      ClockInv mem laws config.receive_bytes key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) →
      HostQueueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) (l ++ es) →
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs1 (l ++ es) →
      OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val)
    hRel hslot hup raiseFlags_ro raiseFlags_ao (by rw [hrowF]; exact rr.generation)
    (by rw [hrowF]; exact rr.ends) (by rw [hrowF]; exact rr.bound)
    (by rw [hrowF]; exact rr.reset) hlive (Or.inr hstClosed)
    (fun h0 => absurd hstClosed h0) hhost
    (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close_of_close hE) hxopen
    (by rw [hnow]; exact hxtime) hsilent (by rw [hnow]; exact htime) howed hprs hpend'
    hR hRows oldNotBefore oldDue (by
      intro hold
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hft4⟩ := hold.slot_wf
      obtain ⟨_, hiss, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hus, _, _, _, _,
        _, _, hps, inc, hlast, hrmi, _⟩ := hft4 hft
      obtain ⟨pre, hcs⟩ := List.getLast?_eq_some_iff.1 hlast
      have hnm := hrmi.in_names
      have hmem : inc ∈ cs (slotRecordId at_ row) := by rw [hcs]; simp
      obtain ⟨net, hnet, _, htr0⟩ := (hR.1 _ hnm).2.2.2.2.2.2.2.2 inc hmem
      have htimes := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_t hnm inc hmem
      obtain ⟨hrec, horig⟩ := hinputs at_ row hslot inc hlast
      have hrnow := hold.row_now_le; rw [hnow] at hrnow
      have hunaLe : row.retrans.una_since.val ≤ now.val := hus.trans hrnow
      have hprobeLe : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ now.val :=
        hps.imp id (fun h0 => h0.trans hrnow)
      have heo : earliestOutstanding inc.agreed (proj (entries inc.log)) = none :=
        TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hrmi hft hiss huna
      obtain ⟨o, ho, _, _, _, _⟩ := horig.origin_shape hft huna hdef
      obtain ⟨hoseq, hprobeSome, hr2Shape⟩ :=
        deferred_r2_meta_helpers hrmi hft hntw hiss huna hdef horig htr0 ho hr2 armed
      have hcond := deferred_r2_close_cond hrmi hft hntw hiss huna hdef hold.retrans_limits_wf
        hrec horig htr0 hunaLe hprobeLe hret hr2 armed
      have hsplit : entries inc.log ++ entriesC =
          entries inc.log ++ (Entry.negativeAdvice now.val ::
            (if fresh then [Entry.report now.val .excessiveRetransmission] else [])) ++
            timerCloseEntries now.val .r2Timeout := by
        dsimp only [entriesC]
        rw [TcpLayerTopTimersTickCloseR2.closeEntries_r2, List.append_assoc]
      have hvalid : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
          (proj (entries inc.log ++ (Entry.negativeAdvice now.val ::
            (if fresh then [Entry.report now.val .excessiveRetransmission] else [])) ++
            timerCloseEntries now.val .r2Timeout)) := by
        rw [← hsplit, TcpLayerTopDataRfc.proj_append, proj_closeEntries]
        refine validTraceUntimed_snoc_closed _ _ _ _ _ inc.proto _ .timeout htr0.2.2.2.2.1
          (fun ev hev => by
            obtain ⟨y, hy, hyt⟩ := TcpLayerTopHandshakeStatusSet.mem_proj_time (entries inc.log) ev hev
            rw [← hyt]; exact htimes y hy)
          hrmi.not_ended hrmi.not_awaiting_rst hrmi.not_pending_abort
          (fun hla hfin => by
            have hst := hrmi.state_sync hft
            rw [hst.2.2.1] at hla; rw [hst.2.2.2] at hfin
            cases hst' : row.state <;> simp [hst'] at hla hfin)
          (fun htw _ => by
            have hst := hrmi.state_sync hft
            rw [hst.1] at htw
            cases hst' : row.state <;> simp [hst'] at htw
            exact (hntw hst').elim)
          (by
            show timeWait inc.agreed inc.proto = false
            have hst := hrmi.state_sync hft
            rw [hst.1]
            cases hst' : row.state <;> simp [hst']
            exact hntw hst')
      obtain ⟨htr', hno', hret', hact'⟩ := by
        have hr := deferred_r2_prefix_and_close_rfc _ _ _ _ _ _ (entries inc.log)
          inc.start.isReopened now.val fresh .r2Timeout (Or.inl rfl) o heo ho hprobeSome hr2Shape
          htr0 hrmi.no_pending_obl htimes hrmi.no_abort_call hvalid hcond
          (fun _ => by rw [hoseq]; exact deferred_r1_of_r2 hrmi hft hntw hiss huna hdef hrec horig htr0 hr2)
        simpa only [← hsplit] using hr
      obtain ⟨hR', hok', hcar', hls', hws'⟩ := TcpLayerTopTimersTickCloseInc.close_record
        (config := config) hR hnm hcs (hrmi.pair_eq hft) (hRows.reopen_no_syn_data _ hnm)
        (hRows.listen_start_clean _ hnm) (hRows.all_syns_ws _ hnm inc hmem) hrmi.not_ended
        hlat hhost_t hE (proj_closeEntries now.val true fresh true .timeout .aborted)
        (fun h0 => by cases h0) (fun _ h0 => by cases h0) hnet htr' hno' hret' hact'
      refine ⟨_, _, hR', fun n hn => by simp [TcpLayerTopTimersTickReads.csAppend, hn],
        fun c hc => ?_, hcar', hls', hws', by rw [hup.clock]; exact hslot1 _ _,
        fun _ => hok', fun h0 => absurd hstClosed h0, ?_⟩
      · simp only [TcpLayerTopTimersTickReads.csAppend, ↓reduceIte, List.mem_append,
          List.mem_singleton] at hc
        rcases hc with hc | rfl
        · left; rw [hcs, List.dropLast_concat]; exact hc
        · right; rfl
      · intro hclk' hq' hrows'
        have hact0 : ActiveRowInc mem laws s cs l at_ row inc := ⟨hslot, hlive, hlast, hrmi⟩
        have hnames : ∀ n, n ∈ names (toHostLog (l ++ es)) → n ∈ names (toHostLog l) := by
          intro n hn
          rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append, List.mem_append] at hn
          rcases hn with hn | hn
          · exact hn
          · rw [TcpLayerTopTimersTickFrameLog.names_conns hn]; exact hnm
        have hback : ∀ j r' c, ActiveRowInc mem laws
            (raiseFlags row1 { s with rows := back (some row1) })
            (TcpLayerTopTimersTickReads.csAppend cs (slotRecordId at_ row) pre inc (entriesC.map Ev.entry))
            (l ++ es) j r' c →
            j ≠ at_ ∧ slotRecordId j r' ≠ slotRecordId at_ row ∧ ActiveRowInc mem laws s cs l j r' c := by
          intro j r' c ha
          rcases (slot_cases hup hslot j r').1 ha.1 with ⟨rfl, rfl⟩ | ⟨hj, hs⟩
          · exact False.elim (ha.2.1 hstClosed)
          · have hid : slotRecordId j r' ≠ slotRecordId at_ row := fun heq =>
              hj (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff heq)
            have hlast' : (cs (slotRecordId j r')).getLast? = some c := by
              simpa only [TcpLayerTopTimersTickReads.csAppend, ite_eq_right hid] using ha.2.2.1
            exact ⟨hj, hid, hs, ha.2.1, hlast',
              TcpLayerTopTimersTickNow.rmi_last_of_slot
                (slotInv_of_invs hci hRel.host_queue hRows oldNotBefore oldDue hs) ha.2.1 hlast'⟩
        exact (TcpLayerTopTimersTickCloseLog.onTime_of_closeEvs
          (inc' := TcpLayerTopTimersTickReads.extendMany inc (entriesC.map Ev.entry))
          (pre := pre) hci hR hRows hclk' hq' hR' hrows'
          (by rw [hnow]) (by rw [hup.clock, hnow]) hact0 hcs
          (by simp only [TcpLayerTopTimersTickReads.csAppend, ↓reduceIte]; rfl)
          (fun n hn => by simp only [TcpLayerTopTimersTickReads.csAppend, ite_eq_right hn])
          hnames rfl (fun j r' c ha => Or.inr (hback j r' c ha)) rfl hE
          (proj_closeEntries now.val true fresh true .timeout .aborted)
          (by rw [TcpLayerTopTimersTickReads.proto_extendMany,
            TcpLayerTopTimersTickCloseInc.entries_map_entry])).2)
  obtain ⟨hRelPost, cs', hR', hRows', hnb', hdue', hother, hfit⟩ := framed
  have hatNow : (tcpHostForm config.receive_bytes key).At now.val es :=
    TcpLayerTopTimersTickShared.at_of_time_list _ htime
  have hownEs : ∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e :=
    fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩
  have htimed : OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val :=
    hfit hRelPost.clock_inv hRelPost.host_queue hRows'
  have hTR : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    simp only [TickRun, Or.inl hwake, ↓reduceIte]
    rw [output_tick_bumped]; exact hrun
  have hbtl : backToListen row.state row1.state = false := by
    rw [hstClosed]; cases row.state <;> rfl
  have hout := tick_row_out_of_due hslot hmut (Or.inl hwake) hTR (Or.inr hstClosed)
    ⟨es, hRelPost, hatNow, hownEs⟩ htick
  rw [tick_row_for_take_spec mem s at_ now row row1 back hmut hTR, hbtl] at htick
  simp only [Bool.false_eq_true, ↓reduceIte] at htick
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
  exact ⟨hout, keep_of_gone hslot hout
    ⟨es, hRelPost, hatNow, hownEs, cs', hR', hRows', hnb', hdue', hother, htimed⟩
    (fun r hr => by rw [slot_after_update hup hr, hstClosed]; exact id),
    by
      rw [(stateClosed_iff _).mpr hstClosed]
      exact .closed (slotSome_of_slotUpdate hup hslot) hstClosed⟩

/-- Helper: `RowMatchesInc` of `listenOf ready rs cm` equals `listenOf rowI rs cm` since
`Listen` has no four-tuple (so `.ecnState` and `.timersRetransmit` are vacuous). -/
private theorem rmi_listenOf_ready
    {l' : List (CallsEv Msg)} {nm : Nat} {row rowI ready : conn.Conn Bf Rn}
    {now : U64} {rs : conn.ReopenState} {cm : U8} {d : Inc Msg}
    (hready : DeferredReady row rowI ready now)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm (listenOf rowI rs cm) d) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm (listenOf ready rs cm) d := by
  rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩
  · exact hm
  · refine rowMatchesInc_row_step hm [.ecnState] ?_ ?_
    · intro part hnot
      cases part <;>
        first
        | exact False.elim (hnot (by decide))
        | simp only [Part.Same, listenOf, listenRow, clearLimitedTransmit, TcpLayerTier1.releasedEcn,
            TcpLayerUser.connSynTimestampOffer, and_self, le_refl]
    frame_rest
    case ecn_sync => exact fun h => False.elim h

private theorem proj_retAll (t : Nat) (fresh : Bool) :
    proj (retAll t fresh) = [.closed t .toListenTimeout] := by
  cases fresh <;> rfl

/-- Branch B (R2 return to `LISTEN`): handles a passive `SYN-RECEIVED` row with a
waiting deferred SYN-ACK whose R2 timer expires (both kept in `LISTEN` and closed on
overlap conflict by `settle_listen`). -/
private theorem deferred_return_listen_branch
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI ready rowRto row1 : conn.Conn Bf Rn}
    {now : U64} {closed : Bool} {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l) (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now) (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (hnotw : ¬ (row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true))
    (huna : row.send.una = row.send.max) (hdef : row.retrans.first_handoff = .Deferred)
    (hwake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (hret : row.timers.retransmit.val ≤ now.val)
    (hretFar : row.timers.retransmit.val < seq.FAR.val)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1)
    (hready : DeferredReady row rowI ready now)
    (hrto : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst ready now = ok rowRto)
    {ack : Bool} {ackAt persist wake : U64}
    (hack : if rowRto.timers.ack.val ≤ now.val ∧ rowRto.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack)
    (hpers : persist = seq.FAR ∨ persist = rowRto.timers.persist)
    (hw : wake.val = min rowRto.timers.retransmit.val
      (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))))
    (hafter : row1 = { rowRto with
      incarnation.ack_owed := ack,
      incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } })
    (hr2 : RtoR2Hit row now)
    (hinputs : DeferredHostInputs mem s cs)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
    TickRowRecordsKeep laws config key s s' cs l h at_ row now ∧
    DeferredR2Installed mem s' at_ row now closed := by
  have armed : row.timers.retransmit ≠ seq.FAR := fun h0 => by
    rw [h0] at hretFar; exact Nat.lt_irrefl _ hretFar
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hntw : row.state ≠ .TimeWait := by rw [hst]; intro h0; cases h0
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  obtain ⟨p2, p3, p4, p5, p6, p7, p8, p9⟩ := ready_retransmit_premises hS hft hready
  obtain ⟨rowRto', hok2, hR2, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ready now p2 p3 p4 p5 p6 p7 p8 p9
  obtain rfl : rowRto = rowRto' := ok_inj (hrto.symm.trans hok2)
  have hr2Ready : R2Hit ready now := (r2Hit_ready_iff hready).mpr hr2
  have hr1Ready : R1Hit ready now := r1Hit_of_r2Hit hr2Ready
  have rr := readyRowFields_of hready
  obtain ⟨_, hlistenSpec, _⟩ := hR2 hr2Ready
  have hla := hlistenSpec ⟨rr.state.trans hst, by rw [rr.reopen]; exact hnotw, rr.opened.trans hop⟩
  rw [ite_conn_left _ _ ?hr1] at hla
  case hr1 => exact hr1Ready
  obtain ⟨rs, hla', hrs1, hrs2⟩ := TcpLayerTopHandshakeSynRecvClassifyAck.listen_again_row_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _
  rw [hla] at hla'
  have hrowRtoEq : rowRto = listenOf ready rs
      (if ready.retrans.r1_advised then (clearLimitedTransmit ready).cold_mask
       else (clearLimitedTransmit ready).cold_mask ||| conn.COLD_RX) := ok_inj hla'
  rw [hrowRtoEq] at hafter hack hpers hw
  clear hR2 hlistenSpec hla
  have htail := tick_tail_stopped (row2 := listenOf ready rs
      (if ready.retrans.r1_advised then (clearLimitedTransmit ready).cold_mask
       else (clearLimitedTransmit ready).cold_mask ||| conn.COLD_RX))
    TcpLayerTopTimersTickCloseSlot.timers_none.2.2.2.1
    TcpLayerTopTimersTickCloseSlot.timers_none.2.1
    (by
      change conn.Timers.NONE.wake.val = min conn.Timers.NONE.retransmit.val
        (min conn.Timers.NONE.ack.val (min conn.Timers.NONE.time_wait.val
          (min conn.Timers.NONE.persist.val conn.Timers.NONE.idle.val)))
      simp only [TcpLayerTopTimersTickCloseSlot.timers_none.1,
        TcpLayerTopTimersTickCloseSlot.timers_none.2.1,
        TcpLayerTopTimersTickCloseSlot.timers_none.2.2.1,
        TcpLayerTopTimersTickCloseSlot.timers_none.2.2.2.1,
        TcpLayerTopTimersTickCloseSlot.timers_none.2.2.2.2.1,
        TcpLayerTopTimersTickCloseSlot.timers_none.2.2.2.2.2, Nat.min_self])
    hack hpers hw
  rw [htail] at hafter
  subst row1
  set opened := clearLimitedTransmit ready
  set cm : U8 := if ready.retrans.r1_advised then opened.cold_mask else opened.cold_mask ||| conn.COLD_RX
  set R : conn.Conn Bf Rn := listenOf ready rs cm
  have hcold : ColdMaskSound R :=
    coldMaskSound_r2_cleared (row := opened) (coldMaskSound_clearLimitedTransmit ready hready.cold_sound)
      (~~~conn.COLD_DEFERRED)
      (by unfold conn.COLD_DEFERRED conn.COLD_TX; decide)
      (by unfold conn.COLD_DEFERRED conn.COLD_RX; decide) rfl
      (fun ht => TcpLayerTopTimersTickReturnListenRel.coldTx_listen (row := opened) ht
        rfl rfl rfl rfl rfl rfl rfl (Nat.zero_le _) rfl)
      (fun ha hr => coldRx_close_row (row := opened) hr rfl rfl (Nat.le_refl _) hrs1
        (by rw [ha]; rfl) rfl rfl rfl rfl)
  set nm := slotRecordId at_ row
  set p := endsToPair row.ends
  set t := now.val
  set fresh := r1Fresh row
  have hfreshReady : r1Fresh ready = fresh := by
    unfold r1Fresh; rw [rr.retrans, rr.settings]; rfl
  have hci := hRel.clock_inv
  have hlat : (tcpHostForm config.receive_bytes key).latest l = t := by
    dsimp only [t]; rw [← hci.clock_eq, hnow]
  have hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t := by
    dsimp only [t]; rw [← hnow]; exact hci.host_time_le
  have hle : row.now.val ≤ now.val := by rw [← hnow]; exact hS.row_now_le
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hF⟩ := hS.slot_wf
  obtain ⟨_, hiss, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, b21, hus, _, _, _, _,
    _, _, hps, inc, hlast, hm, _⟩ := hF hft
  obtain ⟨pre, hcs⟩ := List.getLast?_eq_some_iff.1 hlast
  have hnm : nm ∈ names (toHostLog l) := hm.in_names
  have hmem : inc ∈ cs nm := by rw [hcs]; simp
  obtain ⟨net, hnet, _, htr0⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hmem
  have htimes := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_t hnm inc hmem
  obtain ⟨hrec, horig⟩ := hinputs at_ row hslot inc hlast
  have htwFalse : row.reopen.from_tw = false := by
    cases hf : row.reopen.from_tw with
    | false => rfl
    | true =>
      obtain ⟨_, _, saved, _, _, found, _, _⟩ := hS.reopen_saved_sync inc
        ⟨ne_closed_of_ft hft, hlast, hm⟩ hf
      exact absurd ⟨hf, by rw [found]; rfl⟩ hnotw
  have hlc := hm.syn_recv_listen_carried hst hop htwFalse
  dsimp only at hlc
  obtain ⟨hnreop, hlistens, _, hprojlc, haw_l, _, _⟩ := hlc
  have hph : phase inc.agreed inc.proto ≠ .start := by rw [hm.phase_eq]; simp [rowPhase, hst]
  have heo : earliestOutstanding inc.agreed (proj (entries inc.log)) = none :=
    TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm hft hiss huna
  obtain ⟨o, ho, _, _, _, _⟩ := horig.origin_shape hft huna hdef
  obtain ⟨hoseq, hprobeSome, hr2Shape⟩ :=
    deferred_r2_meta_helpers hm hft hntw hiss huna hdef horig htr0 ho hr2 armed
  have hcond := deferred_r2ToListen_cond hm hst ((hm.syn_recv_passive hst).2 (Or.inl hop))
    hiss huna hdef hS.retrans_limits_wf hrec horig htr0 (hus.trans hle)
    (hps.imp id (fun h0 => h0.trans hle)) hret hr2 armed
  have hsplit : entries inc.log ++ retAll t fresh =
      entries inc.log ++ (Entry.negativeAdvice t ::
        (if fresh then [Entry.report t .excessiveRetransmission] else [])) ++
        timerCloseEntries t .r2ToListen := by
    unfold retAll retEntries timerCloseEntries
    cases fresh <;> simp [List.append_assoc]
  have hvalid : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      (proj (entries inc.log ++ (Entry.negativeAdvice t ::
        (if fresh then [Entry.report t .excessiveRetransmission] else [])) ++
        timerCloseEntries t .r2ToListen)) := by
    rw [← hsplit, TcpLayerTopDataRfc.proj_append, proj_retAll]
    refine validTraceUntimed_snoc_closed _ _ _ _ _ inc.proto _ .toListenTimeout htr0.2.2.2.2.1
      (fun ev hev => by
        obtain ⟨y, hy, hyt⟩ := TcpLayerTopHandshakeStatusSet.mem_proj_time (entries inc.log) ev hev
        rw [← hyt]; exact htimes y hy)
      hm.not_ended hm.not_awaiting_rst hm.not_pending_abort
      (fun hla _ => by have := (hm.state_sync hft).2.2.1; rw [hst] at this; rw [this] at hla; cases hla)
      (fun htw _ => by have := (hm.state_sync hft).1; rw [hst] at this; rw [this] at htw; cases htw)
      ⟨by rw [hm.phase_eq]; simp [rowPhase, hst], (hm.syn_recv_passive hst).2 (Or.inl hop)⟩
  obtain ⟨htr', hno', hret', hact'⟩ := by
    have hr := deferred_r2_prefix_and_close_rfc _ _ _ _ _ _ (entries inc.log)
      inc.start.isReopened t fresh .r2ToListen (Or.inr rfl) o heo ho hprobeSome hr2Shape
      htr0 hm.no_pending_obl htimes hm.no_abort_call hvalid hcond
      (fun _ => by rw [hoseq]; exact deferred_r1_of_r2 hm hft hntw hiss huna hdef hrec horig htr0 hr2)
    simpa only [← hsplit] using hr
  obtain ⟨hokE, hclE, hfE⟩ := TcpLayerTopTimersTickReturnEnded.ended_record (config := config)
    (p := p) hR hnm hcs (hRows.reopen_no_syn_data _ hnm) (hRows.listen_start_clean _ hnm)
    (hRows.all_syns_ws _ hnm inc hmem) hm.not_ended hlat hhost_t (retAll_close t fresh)
    (proj_retEntries t fresh) hnet htr' hno' hret' hact'
    (fun _ => TcpLayerTopTimersTickReturnListenLog.startClean_endInc inc t fresh hph hprojlc)
  have hTR : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now R := by
    unfold TickRun; rw [ite_eq_left (Or.inl hwake), output_tick_bumped]; exact hrun
  have hframe := tick_frame_of_run (laws := laws) hslot hmut hTR htick
  rw [tick_row_for_take_spec mem s at_ now row R back hmut hTR] at htick
  have hbtl : backToListen row.state R.state = true := by rw [hst]; rfl
  simp only [hbtl, ↓reduceIte] at htick
  have hup0 := slotUpdate_raise (laws := laws) (row1 := R) hmut
  have hslot0 : SlotSome mem { s with rows := back (some R) } at_ R :=
    (slot_cases hup0 hslot at_ R).2 (Or.inl ⟨rfl, rfl⟩)
  have hR_lp : R.ends.local_port = row.ends.local_port := congrArg (·.local_port) rr.ends
  have hR_bound : R.bound = row.bound := rr.bound
  have hR_gen : R.generation = row.generation := rr.generation
  have hR_ends : R.ends = row.ends := rr.ends
  have hR_reset : R.reset = row.reset := rr.reset
  have hE := retAll_close t fresh
  obtain ⟨hhost, hxopen, hxtime, hsilent, htime, howed⟩ := closeEvs_frame (nm := nm) (p := p) hE
  obtain ⟨prs0, _, _, hp2, _⟩ := hRel.host_queue.pending_reports_match
  have hrpr : ∀ x, x ∈ rowPendingReports R ↔
      x ∈ rowPendingReports row ∨ (fresh = true ∧ x = .excessiveRetransmission) := by
    have := TcpLayerTopTimersTickReturnEvents.rowPendingReports_r1 (A := ready) (B := R) rfl
    rw [hfreshReady] at this
    have hrpEq : rowPendingReports ready = rowPendingReports row := by
      unfold rowPendingReports; rw [rr.reports]
    rwa [hrpEq] at this
  have hpend : R.reports.pending = true ↔ rowPendingReports R ≠ [] :=
    TcpLayerTopTimersTickReturnEvents.pending_r1 (A := ready) (B := R) rfl
      (by simpa only [rowPendingReports, rr.reports] using hp2 at_ row hslot)
  by_cases hconf : ListenConflict mem { s with rows := back (some R) } at_ R.ends.local_port R.bound
  · obtain ⟨rs2, row2, _, hcl, hrow2, _, _, hrs2a, hrs2b⟩ := TcpLayerTopTimersTickRow.close_row_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst R
    obtain ⟨back2, hmut2, hsettle⟩ := settle_listen_close_spec laws _ at_ R row2 hslot0 hconf hcl
    rw [hsettle, bind_ok] at htick
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
    have hconfS : ListenConflict mem s at_ row.ends.local_port row.bound := by
      obtain ⟨j, r2, hj, hslot2, hst2, hp2', hov⟩ := hconf
      rw [hR_lp] at hp2'
      rw [hR_bound] at hov
      have hslot2S : SlotSome mem s j r2 := by
        rcases (slot_cases hup0 hslot j r2).mp hslot2 with ⟨rfl, _⟩ | ⟨_, hs⟩
        · exact (hj rfl).elim
        · exact hs
      exact ⟨j, r2, hj, hslot2S, hst2, hp2', hov⟩
    obtain ⟨hcnt2, hread2⟩ := laws.rows.2.1 _ at_ R back2 hmut2 row2
    have hup : SlotUpdate mem s (raiseFlags R { s with rows := back2 (some row2) }) at_ row2 :=
      { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl,
        deferred_mask := rfl, deferred_at := rfl,
        count := hcnt2.trans hup0.count,
        other := fun j hj => by
          change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back2 (some row2)) j = _
          rw [hread2 j]; simp only [hj, ↓reduceIte]; exact hup0.other j hj
        at_row := by
          change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back2 (some row2)) at_ = _
          rw [hread2 at_]; simp }
    have hslot' : SlotSome mem (raiseFlags R { s with rows := back2 (some row2) }) at_ row2 :=
      (slot_cases hup hslot at_ row2).2 (Or.inl ⟨rfl, rfl⟩)
    have hrow2Closed : row2.state = .Closed := by rw [hrow2]
    have hrow2Rep : row2.reports = R.reports := by rw [hrow2]
    have hrow2Cold : ColdMaskSound row2 :=
      TcpLayerTopTimersTickCloseSlot.coldMaskSound_closed (row0 := R) (row1 := row2) (by rw [hrow2])
        (fun hc => hcold.1 (TcpLayerTopTimersTickCloseRow.coldTx_close_row (row := R) (row1 := row2)
          hc (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2])
          (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2])))
        (fun hc => hcold.2 (TcpLayerTopTimersTickCloseRow.coldRx_close_row (row := R) (row1 := row2)
          hc (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2]; exact hrs2a)
          (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2])))
    have hblocked := TcpLayerTopHandshakeSynRecvCloseBlocked.blocked_of_conflict hR hRows hconfS haw_l
    have hre0 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc]) := by
      have h0 := (hR.1 nm hnm).2.2.2.1; rw [hcs] at h0; exact h0
    have hre := TcpLayerTopHandshakeSynRecvCloseStep.incReopens_snoc_end inc
      (endInc inc (retEntries t fresh) t) pre hre0 (hm.syn_recv_not_resumed hst) rfl hnreop
    have hR' := TcpLayerTopTimersTickReads.hostReads_append_tick
      hR hnm hcs (hm.pair_eq hft) (retAll t fresh) hhost_t (fun e he => closeEntry_time (hE e he))
      (fun e he => by
        rw [retAll, List.mem_append, List.mem_singleton] at he
        rcases he with earlier | rfl
        · exact TcpLayerTopTimersTickReturnEnded.retEntries_quiet t fresh e earlier
        · trivial)
      (fun _ => Or.inr ⟨by
          show nextStart (endInc inc (retEntries t fresh) t).toConn = .listen
          rw [TcpLayerTopTimersTickReturnReads.endInc_eq]
          exact TcpLayerTopTimersTickShared.nextStart_toListenTimeout_listen
            (c := TcpLayerTopTimersTickReads.extendMany inc ((retEntries t fresh).map Ev.entry)) hnreop,
        by simp [retAll], hblocked⟩)
      hokE hre
    have hslotClosed : ∀ (cs1 : Nat → List (Inc Msg)) (l1 : List (CallsEv Msg)),
        SlotInv laws config key cs1 l1 s.clock (R.reports.pending || s.reports_owed)
          (R.retrans.negative_advice_owed || s.advice_owed) at_ row2 := fun cs1 l1 => by
      have hnow2 : row2.now.val ≤ s.clock.val := by
        rw [hrow2]; change ready.now.val ≤ s.clock.val; rw [rr.now, hnow]
      exact TcpLayerTopTimersTickCloseSlot.slotInv_closed_of_challenge_count
        (row0 := row) (row1 := row2) hS hft hrow2Closed hnow2
        (fun h0 => by rw [hrow2Rep]; exact (Bool.or_eq_false_iff.1 h0).1)
        (fun h0 => by
          have : row2.retrans.negative_advice_owed = R.retrans.negative_advice_owed := by rw [hrow2]
          rw [this]; exact (Bool.or_eq_false_iff.1 h0).1)
        hrow2Cold
        (by rw [hrow2]; exact congrArg (·.storage) rr.recv_buffer)
        (by rw [hrow2]; exact congrArg (·.storage) rr.send_buffer)
        (by rw [hrow2]; exact congrArg (·.rows) rr.early)
        (by rw [hrow2]; exact congrArg (·.rows) rr.sacked)
        (by rw [hrow2]; change RingWf (bufLaw laws) { ready.recv_buffer with start := 0#usize, len := 0#usize }; rw [rr.recv_buffer]; exact ringWf_cleared hS.slot_wf.1)
        (by rw [hrow2]; change RingWf (bufLaw laws) { ready.send_buffer with start := 0#usize, len := 0#usize }; rw [rr.send_buffer]; exact ringWf_cleared hS.slot_wf.2.1)
        (by rw [hrow2]; unfold TcpLayerSackInv.SackBoardInv; dsimp only [R, listenOf, listenRow, clearLimitedTransmit]; rw [rr.sacked, rr.send]; exact hS.slot_wf.2.2.2.2.2.2.1)
        (by rw [hrow2]; exact runsInv_cleared _ _ _ _)
        (by rw [hrow2]; exact congrArg (·.edge) rr.recv)
        (by rw [hrow2]; exact congrArg (·.next) rr.recv)
        (by rw [hrow2]; exact rr.ack_delay_ms)
        (by rw [hrow2]; exact Nat.zero_le _)
        (by rw [hrow2]; exact rr.keep_alive_ms)
        (by rw [hrow2]; exact rr.user_timeout_ms)
        (by rw [hrow2]; exact rr.idle)
        (by rw [hrow2]; exact congrArg (·.r2_syn_ms) rr.retrans)
        (by rw [hrow2]; exact rr.rtt_config)
        (by rw [hrow2]; rfl) (by rw [hrow2])
        (by rw [hrow2]; exact (TcpLayerTopCloseHelpers.coldMask_clear_deferred_iw _).1)
        (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2]) (by rw [hrow2])
    let suffix := retEvs at_ row now fresh
    have framed := TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log
      (recordsFit := fun cs1 =>
        ClockInv mem laws config.receive_bytes key (raiseFlags R { s with rows := back2 (some row2) })
          (l ++ suffix) →
        HostQueueInv mem laws (raiseFlags R { s with rows := back2 (some row2) }) (l ++ suffix) →
        RowsInv mem laws config key (raiseFlags R { s with rows := back2 (some row2) }) cs1 (l ++ suffix) →
        OnTime (tcpHostForm config.receive_bytes key) l suffix now.val now.val)
      hRel hslot hup raiseFlags_ro raiseFlags_ao
      (by rw [hrow2]; exact hR_gen) (by rw [hrow2]; exact hR_ends)
      (by rw [hrow2]; exact hR_bound) (by rw [hrow2]; exact hR_reset)
      (ne_closed_of_ft hft) (Or.inr hrow2Closed) (fun h0 => absurd hrow2Closed h0)
      hhost (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close_of_close hE) hxopen
      (by rw [hnow]; exact hxtime) hsilent (by rw [hnow]; exact htime) howed
      (TcpLayerTopTimersTickReturnEvents.retEvs_prs (by simpa only [rowPendingReports, hrow2Rep] using hrpr))
      (by simpa only [rowPendingReports, hrow2Rep] using hpend)
      hR hRows oldNotBefore oldDue (by
        intro _
        refine ⟨TcpLayerTopTimersTickReads.csAppend cs nm pre inc ((retAll t fresh).map Ev.entry),
          endInc inc (retEntries t fresh) t,
          (by rw [toHostLog_append, hhost]; exact hR'),
          (fun n hn => by simp only [TcpLayerTopTimersTickReads.csAppend]; exact ite_eq_right hn),
          (fun c hc => ?_),
          hfE.1, hfE.2.1, hfE.2.2,
          (by rw [hup.clock]; exact hslotClosed _ _),
          (fun _ => hclE),
          (fun h0 => absurd hrow2Closed h0), ?_⟩
        · have hc' : c ∈ pre ++ [TcpLayerTopTimersTickReads.extendMany inc ((retAll t fresh).map Ev.entry)] := by
            simpa [TcpLayerTopTimersTickReads.csAppend, nm] using hc
          simp only [List.mem_append, List.mem_singleton] at hc'
          rcases hc' with hc | rfl
          · left; rw [hcs, List.dropLast_concat]; exact hc
          · right
            rw [TcpLayerTopTimersTickReturnReads.endInc_eq]
            simp [retAll, TcpLayerTopTimersTickReads.extendMany, TcpLayerTopRecoverable.extendLast,
              List.append_assoc]
        · intro hclk' hq' hrows'
          have hact0 : ActiveRowInc mem laws s cs l at_ row inc := ⟨hslot, ne_closed_of_ft hft, hlast, hm⟩
          have hnames : ∀ n, n ∈ names (toHostLog (l ++ suffix)) → n ∈ names (toHostLog l) := by
            intro n hn
            rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append, List.mem_append] at hn
            rcases hn with hn | hn
            · exact hn
            · rw [TcpLayerTopTimersTickFrameLog.names_conns hn]; exact hnm
          have hback : ∀ j r' c, ActiveRowInc mem laws
              (raiseFlags R { s with rows := back2 (some row2) })
              (TcpLayerTopTimersTickReads.csAppend cs nm pre inc ((retAll t fresh).map Ev.entry))
              (l ++ suffix) j r' c →
              j ≠ at_ ∧ slotRecordId j r' ≠ nm ∧ ActiveRowInc mem laws s cs l j r' c := by
            intro j r' c ha
            rcases (slot_cases hup hslot j r').1 ha.1 with ⟨rfl, rfl⟩ | ⟨hj, hs⟩
            · exact False.elim (ha.2.1 hrow2Closed)
            · have hid : slotRecordId j r' ≠ nm := fun heq =>
                hj (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff heq)
              have hlast' : (cs (slotRecordId j r')).getLast? = some c := by
                simpa only [TcpLayerTopTimersTickReads.csAppend, ite_eq_right hid] using ha.2.2.1
              exact ⟨hj, hid, hs, ha.2.1, hlast',
                TcpLayerTopTimersTickNow.rmi_last_of_slot
                  (slotInv_of_invs hci hRel.host_queue hRows oldNotBefore oldDue hs) ha.2.1 hlast'⟩
          exact (TcpLayerTopTimersTickCloseLog.onTime_of_closeEvs
            (inc' := TcpLayerTopTimersTickReads.extendMany inc ((retAll t fresh).map Ev.entry))
            (pre := pre) hci hR hRows hclk' hq' (by rw [toHostLog_append, hhost]; exact hR') hrows'
            (by rw [hnow]) (by rw [hup.clock, hnow]) hact0 hcs
            (by simp only [TcpLayerTopTimersTickReads.csAppend, nm, ↓reduceIte])
            (fun n hn => by simp only [TcpLayerTopTimersTickReads.csAppend, nm]; exact ite_eq_right hn)
            hnames rfl (fun j r' c ha => Or.inr (hback j r' c ha)) rfl hE (proj_retAll t fresh)
            (by rw [TcpLayerTopTimersTickReads.proto_extendMany,
              TcpLayerTopTimersTickCloseInc.entries_map_entry])).2)
    obtain ⟨hRelPost, cs', hR', hRows', hnb', hdue', hother, hfit⟩ := framed
    have hatNow := TcpLayerTopTimersTickShared.at_of_time_list (tcpHostForm config.receive_bytes key) htime
    have hownEs : ∀ e ∈ suffix, (tcpHostForm config.receive_bytes key).Own e :=
      fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩
    have htimed := hfit hRelPost.clock_inv hRelPost.host_queue hRows'
    have keep := keep_pair_of_gone (closed := true) hslot
      ⟨suffix, hRelPost, hatNow, hownEs, hframe, fun hn _ => (hn hwake).elim,
        row2, hslot', ⟨fun _ => hrow2Closed, fun _ => rfl⟩, Or.inr (Or.inl hrow2Closed)⟩
      ⟨suffix, hRelPost, hatNow, hownEs, cs', hR', hRows', hnb', hdue', hother, htimed⟩
      (fun r hr => by rw [slot_eq hr hslot', hrow2Closed]; exact id)
    exact ⟨keep.1, keep.2, .closed hslot' hrow2Closed⟩
  · rw [settle_listen_keep_spec laws _ at_ R hslot0 hconf, bind_ok] at htick
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
    have hlisten : ∀ j r2, j ≠ at_ → SlotSome mem s j r2 → r2.state = .Listen →
        row.ends.local_port = r2.ends.local_port →
        bounds_overlap row.bound r2.bound = ok false ∧ bounds_overlap r2.bound row.bound = ok false := by
      intro j r2 hj hslot2 hst2 hp2'
      by_contra hnot
      apply hconf
      rw [hR_lp, hR_bound]
      refine ⟨j, r2, hj, (slot_cases hup0 hslot j r2).2 (Or.inr ⟨hj, hslot2⟩), hst2, hp2'.symm, ?_⟩
      obtain ⟨b, hb⟩ := TcpLayerTopHandshakeSynRecvSettle.bounds_overlap_ok row.bound r2.bound
      cases b with
      | true => exact (TcpLayerTopHandshakeSynRecvSettle.bounds_overlap_symm row.bound r2.bound).symm.trans hb
      | false =>
        exfalso
        exact hnot ⟨hb, (TcpLayerTopHandshakeSynRecvSettle.bounds_overlap_symm row.bound r2.bound).symm.trans hb⟩
    have hv0 := TcpLayerTopHandshakeSynRecvToListen.validTraceUntimed_nil _ _ _ _ _ htr0.2.2.2.2.1
    have hloc := TcpLayerTopHandshakeSynRecvBoundLocal.bound_local hm hst hop htwFalse net
      (entries inc.log) (List.Sublist.refl _) (TcpLayerTopHandshakeSynRecvBoundLocal.openOk_of_trace htr0)
    have hokN := TcpLayerTopTimersTickReturnListenLog.incOk_listenAfter
      (tcpLocalConfigOf config.receive_bytes) key net hm hst hop htwFalse hnet rfl hv0 hloc
    have hfN := TcpLayerTopTimersTickReturnListenLog.incFacts_listenAfter hm hst hop htwFalse
    have hprotoN : (listenAfter inc).proto = [] := by
      show proj (entries (listenCarried inc.agreed inc.log ++ [])) = []
      rw [List.append_nil]; exact hprojlc
    have hre0 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc]) := by
      have h0 := (hR.1 nm hnm).2.2.2.1; rw [hcs] at h0; exact h0
    have hre := TcpLayerTopHandshakeSynRecvEndNextListenSlot.incReopens_end_next inc
      (endInc inc (retEntries t fresh) t) (listenAfter inc) pre hre0 (hm.syn_recv_not_resumed hst)
      rfl (by simp [listenAfter]) (fun _ _ h0 => absurd h0 hnreop)
    have notBlocked := TcpLayerTopHandshakeSynRecvListenRules.not_blocked_of_rows hR hRows hslot
      hst hlisten haw_l
    have htcb : ∀ q, q ∈ (stateOf (pre ++ [endInc inc (retEntries t fresh) t, listenAfter inc])
        (TcpLayerTopRecoverable.total pre + inc.own.length + (retEntries t fresh).length + 1)
        (awaitsAt nm (toHostLog l))).tcbs →
        q ∈ (stateOf (pre ++ [inc]) (TcpLayerTopRecoverable.total pre + inc.own.length)
          (awaitsAt nm (toHostLog l))).tcbs := by
      intro q hq; exfalso
      unfold stateOf at hq; rw [TcpLayerTopTimersTickReturnReads.current_endInc_new] at hq
      dsimp only at hq
      have hp0 : proj (entries (listenAfter inc).carried) = [] := hprojlc
      have hl0 : listens (listenAfter inc).carried = true := hlistens
      have he0 : ended ([] : List Event) = false := rfl
      have hph0 : phase (listenAfter inc).agreed [] = .start := rfl
      rw [hp0, he0, hph0, hl0] at hq
      cases haw0 : awaitsAt nm (toHostLog l) <;> simp [haw0] at hq
    have hR' := TcpLayerTopTimersTickReturnReads.hostReads_append_reincarnate
      (c_new := listenAfter inc) hR hnm hcs (hm.pair_eq hft) (retEntries t fresh) hhost_t
      (retEntries_time t fresh) (retEntries_quiet t fresh) rfl rfl (by rw [hprotoN]; rfl)
      (TcpLayerTopTimersTickReturnListenLog.follows_listenAfter _ inc t fresh hnreop hph)
      (by simp [listenAfter]) (fun _ aw haw hb => notBlocked ⟨aw, haw, hb⟩)
      (fun w hw hb => notBlocked ⟨w, TcpLayerTopTimersTickShared.stateOf_listening_eq hw, hb⟩)
      htcb hokE hokN hre
    have hmI := TcpLayerTopTimersTickCalmIdle.rmi_idle_kept
      (TcpLayerTopTimersTickRfc.rmi_owes_true (TcpLayerTopTimersTickRfc.rmi_now_bump hm hle))
      (Nat.le_refl _) (fun _ => Nat.le_trans b21 hle) hready.idle
    have hnames' : nm ∈ names (toHostLog (l ++ retEvs at_ row now fresh)) := by
      rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append]
      exact List.mem_append_left _ hnm
    have hawait' : awaitsAt nm (toHostLog (l ++ retEvs at_ row now fresh)) =
        some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ := by
      rw [toHostLog_append, hhost, awaitsAt_append_conns nm nm _ _ hxopen]; exact haw_l
    have hmRowI := TcpLayerTopTimersTickReturnListenLog.listenRow_r1_match hmI
      (by rw [(idleKept_fields hready.idle).1]; exact hst)
      (by obtain ⟨_, _, _, _, _, _, rfl⟩ := idleKept_eq hready.idle; exact hop)
      (by obtain ⟨_, _, _, _, _, _, rfl⟩ := idleKept_eq hready.idle; exact htwFalse)
      rs cm hnames' (by
        obtain ⟨_, _, _, _, _, _, rfl⟩ := idleKept_eq hready.idle; exact hawait')
      (tcpLocalConfigOf config.receive_bytes) key net rfl hv0
      (by obtain ⟨_, _, _, _, _, _, rfl⟩ := idleKept_eq hready.idle; exact hloc)
    have hmR : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ retEvs at_ row now fresh) nm R
        (listenAfter inc) := rmi_listenOf_ready hready hmRowI
    let endedRecord := endInc inc (retEntries t fresh) t
    let records := csEnd cs nm pre endedRecord [listenAfter inc]
    let suffix := retEvs at_ row now fresh
    have hlastN : (records nm).getLast? = some (listenAfter inc) := by simp [records, csEnd]
    have framed := TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate_with_records
      (cs' := records) (ie := endedRecord) (cn := listenAfter inc) hRel hR hRows oldNotBefore oldDue
      hslot hup0 raiseFlags_ro raiseFlags_ao hR_gen hR_ends hR_bound hR_reset hst (Or.inl rfl)
      (fun _ j r2 hj hslot2 hst2 hp2' => by
        rw [hR_lp] at hp2'; rw [hR_bound]; exact hlisten j r2 hj hslot2 hst2 hp2')
      (fun _ hb => absurd (TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_deferred _ rs) hb)
      hhost (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close_of_close hE) hxopen
      (by rw [hnow]; exact hxtime) hsilent (by rw [hnow]; exact htime) howed
      (TcpLayerTopTimersTickReturnEvents.retEvs_prs hrpr) hpend (by
        refine ⟨by rw [toHostLog_append, hhost]; exact hR',
          fun n hn => by change (if n = nm then _ else cs n) = cs n; exact ite_eq_right hn,
          fun c hc => ?_, hfE, hfN, ?_, hclE, fun _ => hmR, fun h0 => by cases h0⟩
        · have hc' : c ∈ pre ++ [endedRecord, listenAfter inc] := by
            simpa [records, endedRecord, csEnd, nm] using hc
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with hc | rfl | rfl
          · left; rw [hcs, List.dropLast_concat]; exact hc
          · right; left; rfl
          · right; right; rfl
        · exact TcpLayerTopTimersTickReturnListenSlot.slotInv_listenRow
            (X := { (clearLimitedTransmit ready) with
              incarnation.retrans := { ready.retrans with
                retransmissions := rtoExpiryCount ready, r1_advised := true,
                negative_advice_owed := true },
              reports := r1Reports ready, incarnation.cold_mask := cm }) hS hst ⟨hrs1, hrs2⟩
            rr.generation rr.reset
            ((TcpLayerTopTimersTickReturnRows.r1Reports_close ready).trans
              (congrArg (·.close) rr.reports))
            rr.recv rr.send rr.recv_buffer rr.send_buffer rr.early rr.sacked
            (congrArg (·.r2_syn_ms) rr.retrans)
            rr.ack_delay_ms rr.keep_alive_ms rr.user_timeout_ms rr.idle rr.rtt_config
            (by change ready.now.val ≤ s.clock.val; rw [rr.now, hnow])
            (fun h0 => by simp only [raiseFlags, Bool.or_eq_false_iff] at h0; exact h0.1)
            (fun h0 => by simp [raiseFlags, R, listenOf, listenRow] at h0)
            hcold hlastN hmR)
    have postReads := framed.2.1
    have postRows := framed.2.2.1
    have otherRecords := framed.2.2.2.2.2
    have namesKept : ∀ n, n ∈ names (toHostLog (l ++ suffix)) → n ∈ names (toHostLog l) := by
      intro n named
      rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append, List.mem_append] at named
      rcases named with old | added
      · exact old
      · obtain rfl := TcpLayerTopTimersTickFrameLog.names_conns added; exact hm.in_names
    have temporal : OnTime (tcpHostForm config.receive_bytes key) l suffix t t := by
      intro recoverable
      have clockBound : s.clock.val ≤ t := by rw [hnow]
      obtain ⟨oldDeadlines, _, oldFresh⟩ :=
        TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable
          hRel.clock_inv hR hRows clockBound recoverable
      have oldActive : ActiveRowInc mem laws s cs l at_ row inc :=
        ⟨hslot, ne_closed_of_ft hft, hlast, hm⟩
      have endProto : endedRecord.proto = inc.proto ++ [.closed t .toListenTimeout] :=
        proto_endInc inc t (proj_retEntries t fresh)
      have timedEnded : AckDeadlinesOkCalls (l ++ suffix) nm endedRecord.agreed endedRecord.proto ∧
          FinishedAckOkCalls (l ++ suffix) nm endedRecord.agreed endedRecord.proto := by
        change AckDeadlinesOkCalls (l ++ suffix) nm inc.agreed endedRecord.proto ∧
          FinishedAckOkCalls (l ++ suffix) nm inc.agreed endedRecord.proto
        rw [endProto]
        apply TcpLayerTopCloseHelpers.ack_and_fin_snoc_close_at_t
          (oldDeadlines nm hm.in_names inc hmem) (oldFresh at_ row inc oldActive)
        · intro e member rx eq; obtain rfl := List.mem_singleton.mp member; cases eq
        · intro e member; obtain rfl := List.mem_singleton.mp member; rfl
        · simp
        · rw [← endProto]; exact hclE.1
      have emptyTimed : AckDeadlinesOkCalls (l ++ suffix) nm (listenAfter inc).agreed (listenAfter inc).proto ∧
          FinishedAckOkCalls (l ++ suffix) nm (listenAfter inc).agreed (listenAfter inc).proto := by
        rw [hprotoN]; exact ⟨fun _ _ _ _ read => by simp at read, fun _ _ read => by simp at read⟩
      refine TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
        hRel.clock_inv hR hRows framed.1.clock_inv framed.1.host_queue postReads postRows
        (fun e member => List.mem_append_left _ member) hlat.le ?_ ?_ ?_
        framed.1.kept.allowed.2.2.2.2.1
      · rw [← framed.1.clock_inv.clock_eq]; exact clockBound
      · intro j actual current active
        rcases (slot_cases hup0 hslot j actual).mp active.1 with ⟨rfl, rfl⟩ | ⟨other, _⟩
        · right
          have empty := (active.2.2.2.listen_sync rfl).2.2.1
          rw [empty]; exact ⟨fun _ _ _ _ read => by simp at read, fun _ _ read => by simp at read⟩
        · left
          have different : slotRecordId j actual ≠ nm :=
            fun same => other (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff same)
          exact ⟨otherRecords _ different, namesKept _ active.2.2.2.in_names⟩
      · intro n named current member notOwned
        have ended := (postRows.closed_inc_ended n named current member notOwned).1
        have oldNotOwned : ¬ ActiveRowOwns mem laws s l n current := by
          rintro ⟨j, actual, _, _, _, matched⟩; rw [matched.not_ended] at ended; cases ended
        by_cases same : n = nm
        · subst n
          have casesCurrent : current ∈ pre ++ [endedRecord, listenAfter inc] := by
            simpa only [records, csEnd, ↓reduceIte] using member
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at casesCurrent
          rcases casesCurrent with old | rfl | rfl
          · left; exact ⟨hm.in_names, by rw [hcs]; simp [old], oldNotOwned⟩
          · right; exact timedEnded
          · right; exact emptyTimed
        · left; exact ⟨namesKept n named, by rw [← otherRecords n same]; exact member, oldNotOwned⟩
    have hatNow := TcpLayerTopTimersTickShared.at_of_time_list (tcpHostForm config.receive_bytes key) htime
    have hownEs : ∀ e ∈ suffix, (tcpHostForm config.receive_bytes key).Own e :=
      fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩
    have hslot' : SlotSome mem (raiseFlags R { s with rows := back (some R) }) at_ R := hslot0
    have keep := keep_pair_of_gone (closed := false) hslot
      ⟨suffix, framed.1, hatNow, hownEs, hframe, fun hn _ => (hn hwake).elim,
        R, hslot', ⟨(fun h0 => by cases h0), (fun h0 => by cases h0)⟩, Or.inr (Or.inr ⟨hst, Or.inl rfl⟩)⟩
      ⟨suffix, framed.1, hatNow, hownEs, records, postReads, postRows,
        framed.2.2.2.1, framed.2.2.2.2.1, otherRecords, temporal⟩
      (fun r hr => by rw [slot_eq hr hslot', show R.state = .Listen from rfl]; exact id)
    exact ⟨keep.1, keep.2, .listen hslot' rfl rr.now
      TcpLayerTopTimersTickCloseSlot.timers_none.2.2.2.2.2 hR_lp hR_bound hop htwFalse⟩

/-- Branch A (R2 return to saved `TIME-WAIT`): handles a reopened `SYN-RECEIVED` row
with a waiting deferred SYN-ACK whose R2 timer expires (both kept in `TIME-WAIT` and
immediately closed if 2 MSL already elapsed). -/
private theorem deferred_return_tw_branch
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI ready rowRto row1 : conn.Conn Bf Rn}
    {now : U64} {closed : Bool} {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l) (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now) (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hst : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true) (hsaved : row.reopen.saved.isSome = true)
    (huna : row.send.una = row.send.max) (hdef : row.retrans.first_handoff = .Deferred)
    (hwake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (hret : row.timers.retransmit.val ≤ now.val)
    (hretFar : row.timers.retransmit.val < seq.FAR.val)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1)
    (hready : DeferredReady row rowI ready now)
    (hrto : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst ready now = ok rowRto)
    {ack : Bool} {ackAt persist wake : U64}
    (hack : if rowRto.timers.ack.val ≤ now.val ∧ rowRto.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack)
    (hpers : persist = seq.FAR ∨ persist = rowRto.timers.persist)
    (hw : wake.val = min rowRto.timers.retransmit.val
      (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))))
    (hafter : row1 = { rowRto with
      incarnation.ack_owed := ack,
      incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } })
    (hr2 : RtoR2Hit row now)
    (hinputs : DeferredHostInputs mem s cs)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
    TickRowRecordsKeep laws config key s s' cs l h at_ row now ∧
    DeferredR2Installed mem s' at_ row now closed := by
  have armed : row.timers.retransmit ≠ seq.FAR := fun h0 => by
    rw [h0] at hretFar; exact Nat.lt_irrefl _ hretFar
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hntw : row.state ≠ .TimeWait := by rw [hst]; intro h0; cases h0
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  obtain ⟨p2, p3, p4, p5, p6, p7, p8, p9⟩ := ready_retransmit_premises hS hft hready
  obtain ⟨rowRto', hok2, hR2, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ready now p2 p3 p4 p5 p6 p7 p8 p9
  obtain rfl : rowRto = rowRto' := ok_inj (hrto.symm.trans hok2)
  have hr2Ready : R2Hit ready now := (r2Hit_ready_iff hready).mpr hr2
  have hr1Ready : R1Hit ready now := r1Hit_of_r2Hit hr2Ready
  have rr := readyRowFields_of hready
  obtain ⟨htwSpec, _, _⟩ := hR2 hr2Ready
  obtain ⟨self1, b4, hres, htwDue, hcl, hkeep⟩ := htwSpec ⟨rr.state.trans hst, by rw [rr.reopen]; exact hftw,
    by rw [rr.reopen]; exact hsaved⟩
  rw [ite_conn_left _ _ ?hr1] at hres
  case hr1 => exact hr1Ready
  clear hR2 htwSpec
  obtain ⟨saved, savedRead⟩ := Option.isSome_iff_exists.mp hsaved
  obtain ⟨sameEnds, savedNative⟩ := saved_restore_of_slot hS hst hftw savedRead
  have hnoProbe := savedNative.probe_clear
  have hmark : R1Marked ready
      { clearLimitedTransmit ready with
        incarnation.cold_mask := if ready.retrans.r1_advised then (clearLimitedTransmit ready).cold_mask
          else (clearLimitedTransmit ready).cold_mask ||| conn.COLD_RX,
        incarnation.retrans := { ready.retrans with
          retransmissions := rtoExpiryCount ready, r1_advised := true, negative_advice_owed := true },
        reports := r1Reports ready } now :=
    ⟨fun _ => rfl, fun hn => (hn hr1Ready).elim⟩
  have hpresent : ({ clearLimitedTransmit ready with
      incarnation.cold_mask := if ready.retrans.r1_advised then (clearLimitedTransmit ready).cold_mask
        else (clearLimitedTransmit ready).cold_mask ||| conn.COLD_RX,
      incarnation.retrans := { ready.retrans with
        retransmissions := rtoExpiryCount ready, r1_advised := true, negative_advice_owed := true },
      reports := r1Reports ready } : conn.Conn Bf Rn).reopen.saved = some saved := by
    change ready.reopen.saved = some saved; rw [rr.reopen]; exact savedRead
  have restoredMask : ColdMaskSound self1 :=
    TcpLayerTopTimersTickReturnTwLog.restore_time_wait_cold _ _ _ _ _ _
      (by rw [hpresent]; rfl) hres
  obtain ⟨mask, restoreRun, hmask⟩ :=
    TcpLayerTopTimersTickRto.restore_time_wait_spec _ _ _ _ _ saved hpresent
  have hX : self1 = twOf rowI saved mask := by
    have h1 := (ok_inj (hres.symm.trans restoreRun)).trans (twOf_of_marked saved mask hmark hr1Ready)
    have h2 : twOf ready saved mask = twOf rowI saved mask := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rfl
    exact h1.trans h2
  have hselfR := ok_inj (hres.symm.trans restoreRun)
  subst self1
  have hmask' : (mask.val &&& conn.COLD_DEFERRED.val) =
      (rowI.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    refine hmask.trans ?_
    refine (TcpLayerTopTimersTickRto.r1_cold_mask_deferred ready.retrans.r1_advised
      (clearLimitedTransmit ready).incarnation.cold_mask).trans ?_
    exact (TcpLayerTopTimersTickRto.clearLimitedTransmit_deferred ready).trans hready.deferred_bit
  set nm := slotRecordId at_ row
  set p := endsToPair row.ends
  set t := now.val
  set fresh := r1Fresh row
  have hfreshI : r1Fresh rowI = fresh := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := idleKept_eq hready.idle; rfl
  have hci := hRel.clock_inv
  have hlat : (tcpHostForm config.receive_bytes key).latest l = t := by
    dsimp only [t]; rw [← hci.clock_eq, hnow]
  have hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t := by
    dsimp only [t]; rw [← hnow]; exact hci.host_time_le
  have hle : row.now.val ≤ now.val := by rw [← hnow]; exact hS.row_now_le
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hF⟩ := hS.slot_wf
  obtain ⟨_, hiss, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, b21, hus, _, _, _, _,
    _, _, hps, inc, hlast, hm, _⟩ := hF hft
  obtain ⟨_, hreop, stored, pre, prev, found, hcs, hsv, -⟩ := hS.reopen_saved_sync inc
    ⟨ne_closed_of_ft hft, hlast, hm⟩ hftw
  have hstoredEq : stored = saved := Option.some.inj (found.symm.trans savedRead)
  subst stored
  have hcs' : cs nm = (pre ++ [prev]) ++ [inc] := by rw [hcs]; simp
  have hnm : nm ∈ names (toHostLog l) := hm.in_names
  have hmem : inc ∈ cs nm := by rw [hcs']; simp
  obtain ⟨net, hnet, _, htr0⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hmem
  have htimes := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_t hnm inc hmem
  obtain ⟨hrec, horig⟩ := hinputs at_ row hslot inc hlast
  have hlk : Linked none ((pre ++ [prev, inc]).map Inc.toConn) := by
    have := (hR.1 nm hnm).2.1; rw [hcs] at this; exact this
  have hfol := TcpLayerTopHandshakeSynRecvEndNextRestoreSlot.linked_last_follows none pre prev inc hlk
  obtain ⟨y, z, my, hlastp, hcarry⟩ : ∃ y z my, prev.log.getLast? = some (.entry (.received y my)) ∧
      inc.carried = reopenCarried prev.log z my := by
    have h3 := hfol.2.2
    rw [show inc.toConn.start = .reopened from hreop] at h3
    obtain ⟨y, z, my, last, _, carried⟩ := h3
    exact ⟨y, z, my, last, carried⟩
  have hph : phase inc.agreed inc.proto ≠ .start := by rw [hm.phase_eq]; simp [rowPhase, hst]
  have heo : earliestOutstanding inc.agreed (proj (entries inc.log)) = none :=
    TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm hft hiss huna
  obtain ⟨o, ho, _, _, _, _⟩ := horig.origin_shape hft huna hdef
  obtain ⟨hoseq, hprobeSome, hr2Shape⟩ :=
    deferred_r2_meta_helpers hm hft hntw hiss huna hdef horig htr0 ho hr2 armed
  have hcond := deferred_r2ToListen_cond hm hst ((hm.syn_recv_passive hst).2 (Or.inr hftw))
    hiss huna hdef hS.retrans_limits_wf hrec horig htr0 (hus.trans hle)
    (hps.imp id (fun h0 => h0.trans hle)) hret hr2 armed
  have hsplit : entries inc.log ++ retAll t fresh =
      entries inc.log ++ (Entry.negativeAdvice t ::
        (if fresh then [Entry.report t .excessiveRetransmission] else [])) ++
        timerCloseEntries t .r2ToListen := by
    unfold retAll retEntries timerCloseEntries; cases fresh <;> simp [List.append_assoc]
  have hvalid : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      (proj (entries inc.log ++ (Entry.negativeAdvice t ::
        (if fresh then [Entry.report t .excessiveRetransmission] else [])) ++
        timerCloseEntries t .r2ToListen)) := by
    rw [← hsplit, TcpLayerTopDataRfc.proj_append, proj_retAll]
    refine validTraceUntimed_snoc_closed _ _ _ _ _ inc.proto _ .toListenTimeout htr0.2.2.2.2.1
      (fun ev hev => by
        obtain ⟨x, hx, hxt⟩ := TcpLayerTopHandshakeStatusSet.mem_proj_time (entries inc.log) ev hev
        rw [← hxt]; exact htimes x hx)
      hm.not_ended hm.not_awaiting_rst hm.not_pending_abort
      (fun hla _ => by have := (hm.state_sync hft).2.2.1; rw [hst] at this; rw [this] at hla; cases hla)
      (fun htw _ => by have := (hm.state_sync hft).1; rw [hst] at this; rw [this] at htw; cases htw)
      ⟨by rw [hm.phase_eq]; simp [rowPhase, hst], (hm.syn_recv_passive hst).2 (Or.inr hftw)⟩
  obtain ⟨htr', hno', hret', hact'⟩ := by
    have hr := deferred_r2_prefix_and_close_rfc _ _ _ _ _ _ (entries inc.log)
      inc.start.isReopened t fresh .r2ToListen (Or.inr rfl) o heo ho hprobeSome hr2Shape
      htr0 hm.no_pending_obl htimes hm.no_abort_call hvalid hcond
      (fun _ => by rw [hoseq]; exact deferred_r1_of_r2 hm hft hntw hiss huna hdef hrec horig htr0 hr2)
    simpa only [← hsplit] using hr
  obtain ⟨hokE, hclE, hfE⟩ := TcpLayerTopTimersTickReturnEnded.ended_record (config := config)
    (p := p) hR hnm hcs' (hRows.reopen_no_syn_data _ hnm) (hRows.listen_start_clean _ hnm)
    (hRows.all_syns_ws _ hnm inc hmem) hm.not_ended hlat hhost_t (retAll_close t fresh)
    (proj_retEntries t fresh) hnet htr' hno' hret' hact'
    (fun h0 => by
      rw [endInc_eq, TcpLayerTopTimersTickShared.nextStart_toListenTimeout_reopened
        (c := TcpLayerTopTimersTickReads.extendMany inc ((retEntries t fresh).map Ev.entry)) hreop] at h0
      cases h0)
  have hE := retAll_close t fresh
  obtain ⟨hhost, hxopen, hxtime, hsilent, htime, howed⟩ := closeEvs_frame (nm := nm) (p := p) hE
  obtain ⟨prs0, _, _, hp2, _⟩ := hRel.host_queue.pending_reports_match
  have hupTw := slotUpdate_raise (laws := laws) (row1 := twOf rowI saved mask) hmut
  have hrpr : ∀ x, x ∈ rowPendingReports (twOf rowI saved mask) ↔
      x ∈ rowPendingReports row ∨ (fresh = true ∧ x = .excessiveRetransmission) := by
    have := TcpLayerTopTimersTickReturnEvents.rowPendingReports_r1 (A := rowI)
      (B := twOf rowI saved mask) rfl
    rw [hfreshI] at this
    obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle
    have hrpEq : rowPendingReports rowI = rowPendingReports row := by rw [hrI]; rfl
    rwa [hrpEq] at this
  have hpend : (twOf rowI saved mask).reports.pending = true ↔
      rowPendingReports (twOf rowI saved mask) ≠ [] := by
    refine TcpLayerTopTimersTickReturnEvents.pending_r1 (A := rowI) (B := twOf rowI saved mask) rfl ?_
    obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle
    simpa only [hrI, rowPendingReports] using hp2 at_ row hslot
  have hsv' := hsv
  unfold SavedTw ReopenBody at hsv'
  obtain ⟨s1, _, s3, _, _, _, _, hPendingOld, _, s10, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hphase, _, noAckNeeded, _, _, _, _, _, _, hsyns, savedPath, _, _, _, _, _, _, _, _, _, savedEnds, _⟩ := hsv'
  obtain ⟨netP, hnetP, hetu⟩ := s10
  have hnet_inc : network inc.pair = some netP := by rw [← s1]; exact hnetP
  have hJ : proj (entries prev.log.dropLast) = prev.proto.dropLast :=
    TcpLayerTopHandshakeSynRecvResumed.proj_entries_dropLast_rx prev.log y my hlastp
  have hnot_end_new : ended (resumedNext prev inc).proto = false :=
    TcpLayerTopHandshakeSynRecvResumed.resumedNext_not_ended prev inc y my hlastp s3
  have hfN : TcpLayerTopTimersTickFrameRe.IncFacts (resumedNext prev inc) := by
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ hcar; cases hcar.1
    · intro hns; exact absurd hns (TcpLayerTopHandshakeConnRstRows.nextStart_ne_listen _ hnot_end_new)
    · intro hc
      rw [TcpLayerTopHandshakeSynRecvResumed.resumedNext_proto prev inc y my hlastp] at hc ⊢
      exact hsyns hc
  have hro0 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [prev, inc]) := by
    have h0 := (hR.1 nm hnm).2.2.2.1; rw [hcs] at h0; exact h0
  have hTime : z.t = y.t := by
    obtain ⟨y', z', _, hy', _, hz', ht, _, _⟩ :=
      (incReopens_last_pair pre prev inc hro0 hreop netP hnetP).2.2.1
    have hy : prev.proto.getLast? = some (.received y) := by
      obtain ⟨before, hbefore⟩ := List.getLast?_eq_some_iff.mp hlastp
      change (proj (entries prev.log)).getLast? = _
      rw [hbefore, TcpProtoSpec.HostCalls.Uniq.entries_append, TcpProtoSpec.HostCalls.Uniq.proj_append]
      simp [entries, proj, Entry.event?]
    have hz : inc.proto = .received z :: proj (entries inc.own) := by
      change proj (entries (inc.carried ++ inc.own)) = _
      rw [TcpProtoSpec.HostCalls.Uniq.entries_append, TcpProtoSpec.HostCalls.Uniq.proj_append,
        hcarry, reopenCarried_proj]; rfl
    rw [hy] at hy'; cases hy'; rw [hz] at hz'; cases hz'; exact ht
  have hasOld : prev ∈ (pre ++ [prev]) ++ [inc] := by simp
  have hasCurrent : inc ∈ (pre ++ [prev]) ++ [inc] := by simp
  have hrec0 := hR.1 nm hnm; rw [hcs'] at hrec0
  obtain ⟨_, _, _, oldTrace⟩ := hrec0.2.2.2.2.2.2.2.2 prev hasOld
  obtain ⟨_, _, _, currentTrace⟩ := hrec0.2.2.2.2.2.2.2.2 inc hasCurrent
  have hEntryTime := resumedNext_entryTimes prev inc y z my hlastp
    (by rw [hcarry, reopenCarried_getLast]) hTime oldTrace.2.1 currentTrace.2.1
  obtain ⟨hokN, hdPending⟩ := incOk_resumedNext (tcpLocalConfigOf config.receive_bytes) key 0
    tcpEndpointConfig netP prev inc hnet_inc hetu hPendingOld hEntryTime
  have hv' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key netP 0 inc.agreed
      (inc.proto ++ [.closed t .toListenTimeout]) := by
    obtain ⟨net1, hnet1, _, htr1⟩ := hokE
    change network inc.pair = some net1 at hnet1
    rw [hnet_inc] at hnet1; obtain rfl := Option.some.inj hnet1
    have h0 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key netP 0 inc.agreed
        (endInc inc (retEntries t fresh) t).proto := htr1.2.2.2.2.1
    rwa [proto_endInc inc t (proj_retEntries t fresh)] at h0
  have hvold : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key netP 0 prev.agreed
      prev.proto.dropLast := by have h0 := hetu.2.2.2.2.1; rwa [hJ] at h0
  have hre := TcpLayerTopTimersTickReturnTwLog.tw_reopens (config := config) (t := t)
    (fresh := fresh) netP hro0 hreop (hm.syn_recv_not_resumed hst) hnetP hv' hvold
  have hfolN : Follows (((pre ++ [prev]).getLast?).map Inc.toConn)
      (endInc inc (retEntries t fresh) t).toConn (resumedNext prev inc).toConn := by
    rw [List.getLast?_concat]
    exact TcpLayerTopTimersTickReturnTwLog.follows_resumedNext_tick prev inc t fresh hreop
  have carriedProto : proj (entries (resumeCarried prev.log inc.own)) = prev.proto.dropLast := by
    have h0 := TcpLayerTopHandshakeSynRecvResumed.resumedNext_proto prev inc y my hlastp
    change proj (entries (resumeCarried prev.log inc.own ++ [])) = _ at h0
    rwa [List.append_nil] at h0
  have hnl : ∀ w0 ∈ (stateOf ((pre ++ [prev]) ++ [endInc inc (retEntries t fresh) t,
      resumedNext prev inc])
      (TcpLayerTopRecoverable.total (pre ++ [prev]) + inc.own.length + (retEntries t fresh).length + 1)
      (awaitsAt nm (toHostLog l))).listening, ¬ otherListenerAt cs (toHostLog l) nm w0 := by
    intro w0 hw0; exfalso
    unfold stateOf at hw0; rw [TcpLayerTopTimersTickReturnReads.current_endInc_new] at hw0
    simp [resumedNext, carriedProto, s3, hphase] at hw0
  have hne' : ended (proj (entries (inc.carried ++ inc.own))) = false := hm.not_ended
  have hph' : (phase inc.agreed (proj (entries (inc.carried ++ inc.own))) == .start) = false := by
    have h0 : phase inc.agreed (proj (entries (inc.carried ++ inc.own))) ≠ .start := hph; simpa using h0
  have htcb : ∀ q, q ∈ (stateOf ((pre ++ [prev]) ++ [endInc inc (retEntries t fresh) t,
      resumedNext prev inc])
      (TcpLayerTopRecoverable.total (pre ++ [prev]) + inc.own.length + (retEntries t fresh).length + 1)
      (awaitsAt nm (toHostLog l))).tcbs →
      q ∈ (stateOf ((pre ++ [prev]) ++ [inc])
        (TcpLayerTopRecoverable.total (pre ++ [prev]) + inc.own.length)
        (awaitsAt nm (toHostLog l))).tcbs := by
    intro q hq
    have hq' : q = inc.pair := by
      unfold stateOf at hq; rw [TcpLayerTopTimersTickReturnReads.current_endInc_new] at hq
      simpa [resumedNext, carriedProto, s3, hphase] using hq
    unfold stateOf; rw [TcpLayerTopRecoverable.current_last]; simp [hne', hph', hq']
  have hR' := TcpLayerTopTimersTickReturnReads.hostReads_append_reincarnate
    (c_new := resumedNext prev inc) hR hnm hcs' (hm.pair_eq hft) (retEntries t fresh) hhost_t
    (retEntries_time t fresh) (retEntries_quiet t fresh) rfl rfl hnot_end_new hfolN
    (fun h0 => by cases h0) (fun h0 => by cases h0) hnl htcb hokE hokN hre
  have hmI := TcpLayerTopTimersTickCalmIdle.rmi_idle_kept
    (TcpLayerTopTimersTickRfc.rmi_owes_true (TcpLayerTopTimersTickRfc.rmi_now_bump hm hle))
    (Nat.le_refl _) (fun _ => Nat.le_trans b21 hle) hready.idle
  have hI : SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed at_ rowI :=
    TcpLayerTopTimersTickCalmIdle.slotInv_idle_kept
      (TcpLayerTopTimersTickCalmIdle.slotInv_owes_true
        (TcpLayerTopTimersTickNow.slotInv_now_bump hS hle (by show now.val ≤ s.clock.val; rw [hnow]))
        hft) hft rfl hready.idle
  have hsvI : SavedTw laws config key rowI inc prev saved := by
    obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle
    rw [hrI]
    exact TcpLayerTopTimersTickSlot.reopenBody_now_mono hsv hle
  have hprev_mem : prev ∈ cs nm := by rw [hcs]; simp
  have hpt := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_t hnm prev hprev_mem
  have hrowINow : rowI.now = now := by obtain ⟨_, _, _, _, _, _, rfl⟩ := idleKept_eq hready.idle; rfl
  have hrx_t : ∀ r ∈ rxs prev.proto.dropLast, r.t ≤ rowI.now.val := by
    intro r hr
    have hev := TcpLayerTopHandshakeStatusSet.mem_rxs_event hr
    obtain ⟨e0, he0, he0t⟩ := TcpLayerTopHandshakeStatusSet.mem_proj_time (entries prev.log) _
      (List.dropLast_subset _ hev)
    have h0 := hpt e0 he0; change e0.time = r.t at he0t; rw [hrowINow]; omega
  have hka_t : ∀ t0, lastKeepAliveTime prev.agreed prev.proto.dropLast = some t0 → t0 ≤ rowI.now.val := by
    intro t0 ht0
    obtain ⟨x0, hx0, hxt⟩ := TcpLayerTopHandshakeStatusSet.lastKeepAliveTime_mem ht0
    obtain ⟨e0, he0, he0t⟩ := TcpLayerTopHandshakeStatusSet.mem_proj_time (entries prev.log) _
      (List.dropLast_subset _ hx0)
    have h0 := hpt e0 he0; change e0.time = x0.t at he0t; rw [hrowINow]; omega
  have hnames' : nm ∈ names (toHostLog (l ++ retEvs at_ row now fresh)) := by
    rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append]
    exact List.mem_append_left _ hnm
  have hstI : rowI.state = .SynReceived := (idleKept_fields hready.idle).1.trans hst
  have hm' := TcpLayerTopTimersTickReturnTwSlot.restored_match
    (l' := l ++ retEvs at_ row now fresh) saved mask hsvI hmI hstI y my hlastp ⟨z, my, hcarry⟩
    hdPending hnames' savedPath hrx_t hka_t
  let endedRecord := endInc inc (retEntries t fresh) t
  let records := csEnd cs nm (pre ++ [prev]) endedRecord [resumedNext prev inc]
  let suffix := retEvs at_ row now fresh
  have hlastN : (records nm).getLast? = some (resumedNext prev inc) := by simp [records, csEnd]
  have htwGen : (twOf rowI saved mask).generation = row.generation := by
    obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle; rw [hrI]; rfl
  have htwBound : (twOf rowI saved mask).bound = row.bound := by
    obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle; rw [hrI]; rfl
  have htwReset : (twOf rowI saved mask).reset = row.reset := by
    obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle; rw [hrI]; rfl
  have framed := TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate_with_records
    (cs' := records) (ie := endedRecord) (cn := resumedNext prev inc) hRel hR hRows oldNotBefore oldDue
    hslot hupTw raiseFlags_ro raiseFlags_ao htwGen savedEnds htwBound htwReset hst
    (Or.inr (Or.inl rfl)) (fun h0 => by cases h0)
    (fun _ hb => by
      have hb' : (mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := hb
      rw [hmask'] at hb'
      obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle
      simpa only [hrI] using hb')
    hhost (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close_of_close hE) hxopen
    (by rw [hnow]; exact hxtime) hsilent (by rw [hnow]; exact htime) howed
    (TcpLayerTopTimersTickReturnEvents.retEvs_prs hrpr) hpend (by
      refine ⟨by rw [toHostLog_append, hhost]; exact hR',
        fun n hn => by change (if n = nm then _ else cs n) = cs n; exact ite_eq_right hn,
        fun c hc => ?_, hfE, hfN, ?_, hclE, fun _ => hm', fun h0 => by cases h0⟩
      · have hc' : c ∈ (pre ++ [prev]) ++ [endedRecord, resumedNext prev inc] := by
          simpa [records, endedRecord, csEnd, nm] using hc
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with hc | rfl | rfl
        · left; rw [hcs', List.dropLast_concat]; simpa using hc
        · right; left; rfl
        · right; right; rfl
      · have hIdI : slotRecordId at_ rowI = nm := by
          obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle; rw [hrI]; rfl
        exact TcpLayerTopTimersTickReturnTwSlot.slotInv_restored hI hstI hsvI y my hlastp
          hnoProbe hmask' restoredMask (by change rowI.now.val ≤ s.clock.val; rw [hrowINow, hnow])
          (fun h0 => by simp only [raiseFlags, Bool.or_eq_false_iff] at h0; exact h0.1)
          (fun h0 => by simp [raiseFlags, twOf, TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow] at h0)
          (by rw [hIdI]; exact hlastN) (by rw [hIdI]; exact hm'))
  have postReads := framed.2.1
  have postRows := framed.2.2.1
  have otherRecords := framed.2.2.2.2.2
  have namesKept : ∀ n, n ∈ names (toHostLog (l ++ suffix)) → n ∈ names (toHostLog l) := by
    intro n named
    rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append, List.mem_append] at named
    rcases named with old | added
    · exact old
    · obtain rfl := TcpLayerTopTimersTickFrameLog.names_conns added; exact hm.in_names
  have temporalTw : OnTime (tcpHostForm config.receive_bytes key) l suffix t t := by
    intro recoverable
    have clockBound : s.clock.val ≤ t := by rw [hnow]
    obtain ⟨oldDeadlines, _, oldFresh⟩ :=
      TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable
        hRel.clock_inv hR hRows clockBound recoverable
    have oldActive : ActiveRowInc mem laws s cs l at_ row inc :=
      ⟨hslot, ne_closed_of_ft hft, hlast, hm⟩
    have endProto : endedRecord.proto = inc.proto ++ [.closed t .toListenTimeout] :=
      proto_endInc inc t (proj_retEntries t fresh)
    have timedEnded : AckDeadlinesOkCalls (l ++ suffix) nm endedRecord.agreed endedRecord.proto ∧
        FinishedAckOkCalls (l ++ suffix) nm endedRecord.agreed endedRecord.proto := by
      change AckDeadlinesOkCalls (l ++ suffix) nm inc.agreed endedRecord.proto ∧
        FinishedAckOkCalls (l ++ suffix) nm inc.agreed endedRecord.proto
      rw [endProto]
      apply TcpLayerTopCloseHelpers.ack_and_fin_snoc_close_at_t
        (oldDeadlines nm hm.in_names inc hmem) (oldFresh at_ row inc oldActive)
      · intro e member rx eq; obtain rfl := List.mem_singleton.mp member; cases eq
      · intro e member; obtain rfl := List.mem_singleton.mp member; rfl
      · simp
      · rw [← endProto]; exact hclE.1
    have prevMember : prev ∈ cs nm := by rw [hcs]; simp
    have prevAck := oldDeadlines nm hm.in_names prev prevMember
    have resumedTimed := TcpLayerTopHandshakeSynRecvEndNextCases.resumedNext_ack
      (l' := l ++ suffix) (t := t)
      prev inc y my hlastp (fun _ member => List.mem_append_left _ member) prevAck noAckNeeded
    refine TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
      hRel.clock_inv hR hRows framed.1.clock_inv framed.1.host_queue postReads postRows
      (fun e member => List.mem_append_left _ member) hlat.le ?_ ?_ ?_
      framed.1.kept.allowed.2.2.2.2.1
    · rw [← framed.1.clock_inv.clock_eq]; exact clockBound
    · intro j actual current active
      rcases (slot_cases hupTw hslot j actual).mp active.1 with ⟨rfl, rfl⟩ | ⟨other, _⟩
      · right
        have hid : slotRecordId j (twOf rowI saved mask) = nm := by
          unfold slotRecordId tcpNameId; rw [htwGen]; rfl
        have hcur : current = resumedNext prev inc := by
          have hl := active.2.2.1
          rw [hid, hlastN] at hl
          exact (Option.some.inj hl).symm
        subst current
        rw [hid]
        exact resumedTimed
      · left
        have different : slotRecordId j actual ≠ nm :=
          fun same => other (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff same)
        exact ⟨otherRecords _ different, namesKept _ active.2.2.2.in_names⟩
    · intro n named current member notOwned
      have ended := (postRows.closed_inc_ended n named current member notOwned).1
      have oldNotOwned : ¬ ActiveRowOwns mem laws s l n current := by
        rintro ⟨j, actual, _, _, _, matched⟩; rw [matched.not_ended] at ended; cases ended
      by_cases same : n = nm
      · subst n
        have casesCurrent : current ∈ (pre ++ [prev]) ++ [endedRecord, resumedNext prev inc] := by
          simpa only [records, csEnd, ↓reduceIte] using member
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at casesCurrent
        rcases casesCurrent with (old | rfl) | rfl | rfl
        · left; exact ⟨hm.in_names, by rw [hcs]; simp [old], oldNotOwned⟩
        · left; exact ⟨hm.in_names, by rw [hcs]; simp, oldNotOwned⟩
        · right; exact timedEnded
        · rw [hnot_end_new] at ended; cases ended
      · left; exact ⟨namesKept n named, by rw [← otherRecords n same]; exact member, oldNotOwned⟩
  have hat1 := TcpLayerTopTimersTickShared.at_of_time_list (tcpHostForm config.receive_bytes key) htime
  have hown1 : ∀ e ∈ suffix, (tcpHostForm config.receive_bytes key).Own e :=
    fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩
  have hTR : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    unfold TickRun; rw [ite_eq_left (Or.inl hwake), output_tick_bumped]; exact hrun
  have hframe := tick_frame_of_run (laws := laws) hslot hmut hTR htick
  rw [tick_row_for_take_spec mem s at_ now row row1 back hmut hTR] at htick
  obtain ⟨b4', htwDue', htwIff⟩ := TcpLayerTopTimersTickRow.time_wait_due_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (twOf rowI saved mask) now
  obtain rfl : b4 = b4' := ok_inj (htwDue.symm.trans htwDue')
  by_cases hd : TwDue (twOf rowI saved mask) now
  · have hcl1 := hcl (htwIff.mpr hd)
    obtain ⟨rs, row'', _, hcl', hrow'', _, _, _, _⟩ := TcpLayerTopTimersTickRow.close_row_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { twOf rowI saved mask with
        reports := { (twOf rowI saved mask).reports with
          close := conn.CloseReport.Normal, pending := true } }
    rw [hcl1] at hcl'
    obtain rfl := ok_inj hcl'
    have htail := tick_tail_stopped (row2 := rowRto)
      (by rw [hrow'']; exact TcpLayerTopTimersTickCloseSlot.timers_none.2.2.2.1)
      (by rw [hrow'']; exact TcpLayerTopTimersTickCloseSlot.timers_none.2.1)
      (by
        rw [hrow'']
        change conn.Timers.NONE.wake.val = min conn.Timers.NONE.retransmit.val
          (min conn.Timers.NONE.ack.val (min conn.Timers.NONE.time_wait.val
            (min conn.Timers.NONE.persist.val conn.Timers.NONE.idle.val)))
        simp only [TcpLayerTopTimersTickCloseSlot.timers_none.1,
          TcpLayerTopTimersTickCloseSlot.timers_none.2.1,
          TcpLayerTopTimersTickCloseSlot.timers_none.2.2.1,
          TcpLayerTopTimersTickCloseSlot.timers_none.2.2.2.1,
          TcpLayerTopTimersTickCloseSlot.timers_none.2.2.2.2.1,
          TcpLayerTopTimersTickCloseSlot.timers_none.2.2.2.2.2, Nat.min_self])
      hack hpers hw
    rw [htail] at hafter
    subst row1
    have hstClosed : rowRto.state = .Closed := by rw [hrow'']
    have hbtl : backToListen row.state rowRto.state = false := by rw [hst, hstClosed]; rfl
    simp only [hbtl, Bool.false_eq_true, ↓reduceIte] at htick
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
    have hslot1 : SlotSome mem (raiseFlags (twOf rowI saved mask)
        { s with rows := back (some (twOf rowI saved mask)) }) at_ (twOf rowI saved mask) :=
      (slot_cases hupTw hslot at_ _).2 (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨o, back1, hrd1, hmut1⟩ := laws.rows.1
      (raiseFlags (twOf rowI saved mask) { s with rows := back (some (twOf rowI saved mask)) }).rows at_
    obtain rfl : o = some (twOf rowI saved mask) := ok_inj (hrd1.symm.trans hupTw.at_row)
    have hS1 := slotInv_of_invs framed.1.clock_inv framed.1.host_queue postRows
      framed.2.2.2.1 framed.2.2.2.2.1 hslot1
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := tick_premises hS1 trivial
    obtain ⟨row', htick', _, htwb, _⟩ := TcpLayerTopTimersTickRto.output_tick_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (twOf rowI saved mask) now q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
    have hite : (if (twOf rowI saved mask).now.val < now.val then now
        else (twOf rowI saved mask).now) = (twOf rowI saved mask).now := by
      change (if rowI.now.val < now.val then now else rowI.now) = rowI.now
      rw [hrowINow]; exact ite_self now
    have he := htwb hd
    rw [hite] at he
    obtain rfl : rowRto = row' := ok_inj (hcl1.symm.trans he)
    have hrun1 : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { twOf rowI saved mask with
          now := if now > (twOf rowI saved mask).now then now else (twOf rowI saved mask).now }
        now = ok rowRto := by rw [output_tick_bumped]; exact htick'
    obtain ⟨es2, hrel2, hat2, hown2, _, _, _, _, cs2, hR2', hRows2, hnb2, hdue2, other2, timing2⟩ :=
      TcpLayerTopTimersTickCloseTw.tick_row_tw_rel_with_timing framed.1 postReads postRows
        framed.2.2.2.1 framed.2.2.2.2.1 hnow hslot1 hmut1 hrun1 hd
    have hpend1 : rowRto.reports.pending = true := by rw [hrow'']
    have hadv1 : rowRto.retrans.negative_advice_owed = true := by rw [hrow'']
    have hupA := slotUpdate_raise (laws := laws) (row1 := rowRto) hmut1
    have hslotA := (slot_cases hupA hslot1 at_ rowRto).2 (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨hcntB, hreadB⟩ := laws.rows.2.1 s.rows at_ row back hmut rowRto
    obtain ⟨hcntA, hreadA⟩ := laws.rows.2.1 _ at_ _ back1 hmut1 rowRto
    have hupAB : SlotUpdate mem
        (raiseFlags rowRto { raiseFlags (twOf rowI saved mask)
          { s with rows := back (some (twOf rowI saved mask)) } with rows := back1 (some rowRto) })
        (raiseFlags rowRto { s with rows := back (some rowRto) }) at_ rowRto :=
      { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl,
        deferred_mask := rfl, deferred_at := rfl,
        count := by
          change mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back (some rowRto)) =
            mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back1 (some rowRto))
          rw [hcntB, hcntA]; exact hupTw.count.symm
        other := fun j hj => by
          change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some rowRto)) j =
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back1 (some rowRto)) j
          rw [hreadB j, hreadA j]; simp only [hj, ↓reduceIte]; exact (hupTw.other j hj).symm
        at_row := by
          change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some rowRto)) at_ = _
          rw [hreadB at_]; simp }
    have hroB : (raiseFlags rowRto ({ s with rows := back (some rowRto) } :
        Tcp M Bf Rn Rw Ow)).reports_owed = true := by simp only [raiseFlags, hpend1, Bool.true_or]
    have haoB : (raiseFlags rowRto ({ s with rows := back (some rowRto) } :
        Tcp M Bf Rn Rw Ow)).advice_owed = true := by simp only [raiseFlags, hadv1, Bool.true_or]
    have framed3 := rel_of_slot_update_with_records hrel2 hR2' hRows2 hnb2 hdue2 hslotA hupAB
      (fun _ => hroB) (fun _ => haoB) rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h0 => h0)
      (fun hS0 => slotInv_host hS0 rfl (fun _ => hroB) (fun _ => haoB))
    have hupFin := slotUpdate_raise (laws := laws) (row1 := rowRto) hmut
    have hslotFin := (slot_cases hupFin hslot at_ rowRto).2 (Or.inl ⟨rfl, rfl⟩)
    have hatBoth : (tcpHostForm config.receive_bytes key).At now.val (suffix ++ es2) := fun e he =>
      (List.mem_append.mp he).elim (hat1 e) (hat2 e)
    have hownBoth : ∀ e ∈ suffix ++ es2, (tcpHostForm config.receive_bytes key).Own e := fun e he =>
      (List.mem_append.mp he).elim (hown1 e) (hown2 e)
    have hrelFin : TcpTopRel mem laws config key
        (raiseFlags rowRto { s with rows := back (some rowRto) }) (l ++ (suffix ++ es2)) h := by
      rw [← List.append_assoc]; exact framed3.1
    have keep := keep_pair_of_gone (closed := stateClosed rowRto.state) hslot
      ⟨suffix ++ es2, hrelFin, hatBoth, hownBoth, hframe, fun hn _ => (hn hwake).elim,
        rowRto, hslotFin, ⟨fun _ => hstClosed, fun _ => by rw [hstClosed]; rfl⟩, Or.inr (Or.inl hstClosed)⟩
      ⟨suffix ++ es2, hrelFin, hatBoth, hownBoth, cs2,
      by simpa only [List.append_assoc] using hR2',
      by simpa only [List.append_assoc] using framed3.2.1,
      by simpa only [List.append_assoc] using framed3.2.2.1,
      by simpa only [List.append_assoc] using framed3.2.2.2,
      fun n hne => (other2 n (by
        have hid : slotRecordId at_ (twOf rowI saved mask) = nm := by
          unfold slotRecordId tcpNameId; rw [htwGen]; rfl
        rwa [hid])).trans (otherRecords n hne),
      fun rec => by simpa only [List.append_assoc] using timing2 (temporalTw rec)⟩
      (fun r hr => by rw [slot_eq hr hslotFin, hstClosed]; exact id)
    exact ⟨keep.1, keep.2, by
      rw [(stateClosed_iff _).mpr hstClosed]
      exact .closed hslotFin hstClosed⟩
  · have hkeepEq : rowRto = twOf rowI saved mask :=
      hkeep (Bool.eq_false_iff.mpr (fun ht => hd (htwIff.mp ht)))
    subst rowRto
    have htwTimers : (twOf rowI saved mask).timers.ack = seq.FAR ∧
        (twOf rowI saved mask).timers.persist = seq.FAR ∧
        (twOf rowI saved mask).timers.wake.val = min (twOf rowI saved mask).timers.retransmit.val
          (min (twOf rowI saved mask).timers.ack.val
            (min (twOf rowI saved mask).timers.time_wait.val
              (min (twOf rowI saved mask).timers.persist.val
                (twOf rowI saved mask).timers.idle.val))) := by
      have hNONE := TcpLayerTopTimersTickCloseSlot.timers_none
      refine ⟨hNONE.2.2.2.1, hNONE.2.1, ?_⟩
      change saved.timers.time_wait.val = min conn.Timers.NONE.retransmit.val
        (min conn.Timers.NONE.ack.val (min saved.timers.time_wait.val
          (min conn.Timers.NONE.persist.val conn.Timers.NONE.idle.val)))
      simp only [hNONE.1, hNONE.2.1, hNONE.2.2.1, hNONE.2.2.2.1, hNONE.2.2.2.2.1, hNONE.2.2.2.2.2]
      have bound := TcpLayerTopTimersTickRow.u64_val_le_far saved.timers.time_wait
      rw [Nat.min_self, Nat.min_eq_left bound, Nat.min_eq_right bound, Nat.min_eq_right bound]
    have htail := tick_tail_stopped htwTimers.1 htwTimers.2.1 htwTimers.2.2 hack hpers hw
    rw [htail] at hafter
    subst row1
    have hbtl : backToListen row.state (twOf rowI saved mask).state = false := by rw [hst]; rfl
    simp only [hbtl, Bool.false_eq_true, ↓reduceIte] at htick
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
    have hslot' : SlotSome mem (raiseFlags (twOf rowI saved mask)
        { s with rows := back (some (twOf rowI saved mask)) }) at_ (twOf rowI saved mask) :=
      (slot_cases hupTw hslot at_ _).2 (Or.inl ⟨rfl, rfl⟩)
    have hout : TickRowOut mem laws config key s l h at_ row now false
        (raiseFlags (twOf rowI saved mask) { s with rows := back (some (twOf rowI saved mask)) }) :=
      ⟨suffix, framed.1, hat1, hown1, hframe, fun hn _ => (hn hwake).elim,
        twOf rowI saved mask, hslot', ⟨(fun h0 => by cases h0), (fun h0 => by cases h0)⟩,
        Or.inr (Or.inr ⟨hst, Or.inr rfl⟩)⟩
    have hidTw : slotRecordId at_ (twOf rowI saved mask) = nm := by
      unfold slotRecordId tcpNameId; rw [htwGen]; rfl
    have quietTw : TcpLayerTopCloseSpec.isTimeWaitDue (twOf rowI saved mask) now = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨state, due⟩ := (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff _ _).mp yes
      exact hd ⟨state, due.imp (fun h => ⟨h.2, h.1⟩) id⟩
    have installed : DeferredR2Installed mem _ at_ row now false :=
      .timeWait hslot' rfl hrowINow quietTw
        TcpLayerTopTimersTickCloseSlot.timers_none.1 rfl savedEnds
        (fun h => hd ⟨rfl, Or.inl h⟩) (fun h => hd ⟨rfl, Or.inr h⟩)
    refine ⟨hout, ?_, installed⟩
    refine ⟨suffix, framed.1, hat1, hown1, records, postReads, postRows,
      framed.2.2.2.1, framed.2.2.2.2.1, otherRecords, temporalTw, fun hold => ?_⟩
    refine TcpLayerTopRowsInvPlusReturns.recordsInv_out_tw hold hslot hout otherRecords ?_ ?_
    · intro r hr
      rw [slot_eq hr hslot']
      refine Or.inr ⟨rfl, pre, prev, inc, by rw [hcs']; simp, ?_⟩
      rw [hidTw]
      exact hlastN
    · intro r pre' prev' inc' hr _ hL _ savedEst
      rw [slot_eq hr hslot']
      exact TcpLayerTopRowsInvPlusReturns.rowRecords_restored_of_rows hRows hslot hst hftw savedRead
        hL savedEst (by change row.now.val ≤ ready.now.val; rw [rr.now]; exact hle) hselfR

/-- Helper: `arm_idle` preserves the idle timer bounds on `backoff_waiting_first` when
`idle = .On` and `una = max`. -/
private theorem waiting_backoff_idle_bounds
    {row after : conn.Conn Bf Rn} {now : U64}
    (hft : HasFourTuple row.state) (huna : row.send.una = row.send.max)
    (hkaMs : row.keep_alive_ms = seq.FAR ∨ (1 ≤ row.keep_alive_ms.val ∧ row.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hutMs : row.user_timeout_ms = seq.FAR ∨ (1 ≤ row.user_timeout_ms.val ∧ row.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (_hidleOff : row.idle = .Off ↔ (row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR))
    (hkaOff : after.keep_alive_ms = seq.FAR → after.keep_alive_owed = .No)
    (hstate : after.state = row.state) (hsend : after.send = row.send)
    (hidleEq : after.idle = row.idle)
    (hkaMsEq : after.keep_alive_ms = row.keep_alive_ms)
    (hutMsEq : after.user_timeout_ms = row.user_timeout_ms)
    (hnow : after.now = now) (hkaFromLe : after.keep_alive_from.val ≤ now.val)
    (_hlastLe : after.last_heard.val ≤ now.val)
    (hrtoLo : 1000 ≤ after.rtt.rto.val)
    (hon : row.idle = .On)
    (hkaVal : after.keep_alive_at.val = keepAliveDeadline after)
    (hutVal : after.user_timeout_at.val = userTimeoutDeadline after)
    (hidleVal : after.timers.idle.val = min after.keep_alive_at.val after.user_timeout_at.val) :
    (after.user_timeout_at ≠ seq.FAR → after.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple after.state ∧
      (after.send.una.val < after.send.max.val ∨
        (after.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ after.probes_unanswered.val))) ∧
    (after.timers.idle ≠ seq.FAR → IdleEligibleOrUserTimeoutActive after ∧
      ∃ t_arm, t_arm ≤ after.now.val ∧ t_arm < after.timers.idle.val) ∧
    after.timers.idle.val = min after.keep_alive_at.val after.user_timeout_at.val ∧
    (after.keep_alive_ms = seq.FAR → after.keep_alive_owed = .No) ∧
    (after.idle = .Off → after.keep_alive_at = seq.FAR ∧ after.user_timeout_at = seq.FAR ∧
      after.keep_alive_owed = .No) ∧
    (after.idle = .On → after.keep_alive_at.val = keepAliveDeadline after ∧
      after.user_timeout_at.val = userTimeoutDeadline after) := by
  have hunaAfter : after.send.una = after.send.max := by rw [hsend]; exact huna
  have hnotLt : ¬ after.send.una.val < after.send.max.val := by rw [hunaAfter]; exact Nat.lt_irrefl _
  have hftAfter : HasFourTuple after.state := hstate.symm ▸ hft
  have hite_lt : ∀ {P : Prop} [Decidable P] {a : Nat},
      (if P then seq.FAR.val else a) < seq.FAR.val → ¬ P ∧ a < seq.FAR.val := by
    intro P _ a h
    by_cases hp : P
    · rw [ite_eq_left hp] at h; exact (Nat.lt_irrefl _ h).elim
    · rw [ite_eq_right hp] at h; exact ⟨hp, h⟩
  have hite_lt_else : ∀ {P : Prop} [Decidable P] {a : Nat},
      (if P then a else seq.FAR.val) < seq.FAR.val → P ∧ a < seq.FAR.val := by
    intro P _ a h
    by_cases hp : P
    · rw [ite_eq_left hp] at h; exact ⟨hp, h⟩
    · rw [ite_eq_right hp] at h; exact (Nat.lt_irrefl _ h).elim
  have hutValid : after.user_timeout_at ≠ seq.FAR →
      after.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple after.state ∧
      ¬ (after.send.window = 0#u64 ∧ after.probe_answered = .Yes ∧ after.send.una ≠ after.send.iss) ∧
      after.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ after.probes_unanswered.val := by
    intro hne
    have hlt := (u64_lt_far_iff _).mpr hne
    rw [hutVal] at hlt
    unfold userTimeoutDeadline at hlt
    dsimp only at hlt
    obtain ⟨h1, hlt⟩ := hite_lt hlt
    obtain ⟨h2, hlt⟩ := hite_lt hlt
    rw [ite_eq_right hnotLt] at hlt
    obtain ⟨h3, _⟩ := hite_lt_else hlt
    refine ⟨fun he => h1 (Or.inl he), hftAfter, ?_, h3.1, h3.2⟩
    rintro ⟨hw0, hpa, hns⟩
    exact h2 ⟨hw0, by rw [hpa], by simpa [beq_iff_eq] using hns⟩
  have hkaValid : after.keep_alive_at ≠ seq.FAR →
      after.keep_alive_ms ≠ seq.FAR ∧ after.keep_alive_owed = .No ∧
      (after.state = .Established ∨ after.state = .CloseWait ∨ after.state = .FinWait2) := by
    intro hne
    have hlt := (u64_lt_far_iff _).mpr hne
    rw [hkaVal] at hlt
    unfold keepAliveDeadline at hlt
    dsimp only at hlt
    obtain ⟨h1, _⟩ := hite_lt hlt
    refine ⟨fun h => h1 (Or.inl h), ?_, ?_⟩
    · cases ho : after.keep_alive_owed
      · rfl
      · exact (h1 (Or.inr (Or.inr (Or.inr (by rw [ho]))))).elim
    · cases hs : after.state
      · exact (h1 (Or.inr (Or.inl (by rw [hs])))).elim
      · exact (h1 (Or.inr (Or.inl (by rw [hs])))).elim
      · exact (h1 (Or.inr (Or.inl (by rw [hs])))).elim
      · exact (h1 (Or.inr (Or.inl (by rw [hs])))).elim
      · exact Or.inl rfl
      · exact (h1 (Or.inr (Or.inl (by rw [hs])))).elim
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact (h1 (Or.inr (Or.inl (by rw [hs])))).elim
      · exact (h1 (Or.inr (Or.inl (by rw [hs])))).elim
      · exact (h1 (Or.inr (Or.inl (by rw [hs])))).elim
  refine ⟨fun hne => by
      obtain ⟨h1, h2, _, h4, h5⟩ := hutValid hne
      exact ⟨h1, h2, Or.inr ⟨h4, h5⟩⟩,
    fun hne => ?_, hidleVal, hkaOff,
    (fun hoff => by rw [hidleEq, hon] at hoff; cases hoff),
    fun _ => ⟨hkaVal, hutVal⟩⟩
  have hidleLt := (u64_lt_far_iff _).mpr hne
  rw [hidleVal] at hidleLt
  have hkaPos : after.keep_alive_at ≠ seq.FAR → after.keep_alive_from.val < after.keep_alive_at.val := by
    intro hkaNe
    obtain ⟨hkaMsNe, _, _⟩ := hkaValid hkaNe
    have hkaLt := (u64_lt_far_iff _).mpr hkaNe
    have hkaGe1 : 1 ≤ after.keep_alive_ms.val := by
      rw [hkaMsEq] at hkaMsNe ⊢
      rcases hkaMs with h | h
      · exact (hkaMsNe h).elim
      · exact h.1
    rw [hkaVal] at hkaLt ⊢
    unfold keepAliveDeadline at hkaLt ⊢
    dsimp only at hkaLt ⊢
    obtain ⟨h1, hkaLt⟩ := hite_lt hkaLt
    rw [ite_eq_right h1]
    by_cases hp : 0 < after.probes_unanswered.val
    · rw [ite_eq_left hp] at hkaLt ⊢; omega
    · rw [ite_eq_right hp] at hkaLt ⊢; omega
  have hutPos : after.user_timeout_at ≠ seq.FAR → after.last_heard.val < after.user_timeout_at.val := by
    intro hutNe
    obtain ⟨hutMsNe, _, _, _, _⟩ := hutValid hutNe
    have hutLt := (u64_lt_far_iff _).mpr hutNe
    have hutGe1 : 1 ≤ after.user_timeout_ms.val := by
      rw [hutMsEq] at hutMsNe ⊢
      rcases hutMs with h | h
      · exact (hutMsNe h).elim
      · exact h.1
    rw [hutVal] at hutLt ⊢
    unfold userTimeoutDeadline at hutLt ⊢
    dsimp only at hutLt ⊢
    obtain ⟨h1, hutLt⟩ := hite_lt hutLt
    obtain ⟨h2, hutLt⟩ := hite_lt hutLt
    rw [ite_eq_right hnotLt] at hutLt
    obtain ⟨h3, hutLt⟩ := hite_lt_else hutLt
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hnotLt, ite_eq_left h3]
    omega
  constructor
  · refine ⟨by rw [hidleEq]; exact hon, ?_⟩
    by_cases hkaNe : after.keep_alive_at ≠ seq.FAR
    · obtain ⟨h1, h2, h3⟩ := hkaValid hkaNe
      exact Or.inl ⟨hkaNe, h1, h2, h3, hunaAfter.symm⟩
    · have hkaEq : after.keep_alive_at = seq.FAR := Classical.not_not.mp hkaNe
      have hutNe : after.user_timeout_at ≠ seq.FAR := fun h => by
        rw [hkaEq, h] at hidleLt; simp at hidleLt
      obtain ⟨h1, h2, h3, h4, h5⟩ := hutValid hutNe
      exact Or.inr ⟨hutNe, h1, h2, h3, Or.inr ⟨h4, h5⟩⟩
  · refine ⟨min after.keep_alive_from.val after.last_heard.val,
      by rw [hnow]; exact le_trans (Nat.min_le_left _ _) hkaFromLe, ?_⟩
    rw [hidleVal]
    refine lt_min ?_ ?_
    · by_cases hkaNe : after.keep_alive_at ≠ seq.FAR
      · exact lt_of_le_of_lt (Nat.min_le_left _ _) (hkaPos hkaNe)
      · have hkaEq : after.keep_alive_at = seq.FAR := Classical.not_not.mp hkaNe
        have hutNe : after.user_timeout_at ≠ seq.FAR := fun h => by
          rw [hkaEq, h] at hidleLt; simp at hidleLt
        have := hutPos hutNe
        have := (u64_lt_far_iff _).mpr hutNe
        rw [hkaEq]; omega
    · by_cases hutNe : after.user_timeout_at ≠ seq.FAR
      · exact lt_of_le_of_lt (Nat.min_le_right _ _) (hutPos hutNe)
      · have hutEq : after.user_timeout_at = seq.FAR := Classical.not_not.mp hutNe
        have hkaNe : after.keep_alive_at ≠ seq.FAR := fun h => by
          rw [h, hutEq] at hidleLt; simp at hidleLt
        have := hkaPos hkaNe
        have := (u64_lt_far_iff _).mpr hkaNe
        rw [hutEq]; omega

/-- Named field equalities between `row1`, `row`, `rowI`, and `marked` in `deferred_backoff_branch`. -/
private structure WaitingRowFields (row rowI row1 marked : conn.Conn Bf Rn)
    (rtt' : fictionet_core.rtt.Tcp) (deadline now : U64) : Prop where
  state : row1.state = row.state
  send : row1.send = row.send
  rtt : row1.rtt = rtt'
  rtt_config : row1.rtt_config = row.rtt_config
  settings : row1.settings = row.settings
  reopen : row1.reopen = row.reopen
  opened : row1.opened = row.opened
  probe_answered : row1.probe_answered = row.probe_answered
  idle : row1.idle = row.idle
  keep_alive_ms : row1.keep_alive_ms = row.keep_alive_ms
  user_timeout_ms : row1.user_timeout_ms = row.user_timeout_ms
  now : row1.now = now
  generation : row1.generation = row.generation
  ends : row1.ends = row.ends
  bound : row1.bound = row.bound
  reset : row1.reset = row.reset
  congestion : row1.congestion = row.congestion
  cc : row1.cc = row.cc
  agreed : row1.agreed = row.agreed
  send_cold : row1.send_cold = { row.send_cold with
    limited_sent := marked.send_cold.limited_sent,
    limited_credit := marked.send_cold.limited_credit }
  recv : row1.recv = row.recv
  recv_cold : row1.recv_cold = row.recv_cold
  send_buffer : row1.send_buffer = row.send_buffer
  recv_buffer : row1.recv_buffer = row.recv_buffer
  early : row1.early = row.early
  sacked : row1.sacked = row.sacked
  karn : row1.karn = row.karn
  resend : row1.resend = row.resend
  ecn : row1.ecn = { row.ecn with
    timer_hold := false
    reduced_until := TcpLayerTier1.waitingFirstReducedUntil row.send (decide (row.send.una = row.send.iss)) }
  probes_unanswered : row1.probes_unanswered = row.probes_unanswered
  last_heard : row1.last_heard = row.last_heard
  outstanding_since : row1.outstanding_since = row.outstanding_since
  tw_at_far : row1.tw_at_far = row.tw_at_far
  ack_delay_ms : row1.ack_delay_ms = row.ack_delay_ms
  challenge : row1.challenge = row.challenge
  tx_base_sum : row1.tx_base_sum = row.tx_base_sum
  tx_max_len : row1.tx_max_len = row.tx_max_len
  tos : row1.tos = row.tos
  hop_limit : row1.hop_limit = row.hop_limit
  nagle : row1.nagle = row.nagle
  has_rx_ack_window : row1.has_rx_ack_window = row.has_rx_ack_window
  last_rx_ack_window : row1.last_rx_ack_window = row.last_rx_ack_window
  ts_recent : row1.ts_recent = row.ts_recent
  last_ack_sent : row1.last_ack_sent = row.last_ack_sent
  timers_retransmit : row1.timers.retransmit = deadline
  timers_time_wait : row1.timers.time_wait = row.timers.time_wait
  owes : row1.owes = true
  reports : row1.reports = marked.reports
  retrans : row1.retrans = marked.retrans
  cold_mask : row1.cold_mask = marked.cold_mask
  keep_alive_from : row1.keep_alive_from = rowI.keep_alive_from
  keep_alive_owed : row1.keep_alive_owed = rowI.keep_alive_owed
  timers_ack_cases : row1.timers.ack = seq.FAR ∨ row1.timers.ack = row.timers.ack
  ack_owed_imp : row1.ack_owed = true → row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR
  ack_owed_mono : row.ack_owed = true → row1.ack_owed = true
  timers_persist_cases : row1.timers.persist = seq.FAR ∨ row1.timers.persist = row.timers.persist
  timers_wake_eq : row1.timers.wake.val = min row1.timers.retransmit.val
    (min row1.timers.ack.val (min row1.timers.time_wait.val
      (min row1.timers.persist.val row1.timers.idle.val)))
  isn : row1.isn = row.isn
  first_handoff : row1.retrans.first_handoff = row.retrans.first_handoff

/-- The row parts a waiting row's deferred RTO receipt changes. -/
private def waitingChangedParts : List Part :=
  [.keepAliveFrom, .keepAliveOwed, .ecnState, .retransState, .timersRetransmit, .rtt, .ackOwed, .timersAck]

/-- A waiting row's deferred RTO receipt keeps every other part. -/
private theorem waiting_parts_same {row rowI row1 marked : conn.Conn Bf Rn}
    {rtt' : fictionet_core.rtt.Tcp} {deadline now : U64}
    (hwf : WaitingRowFields row rowI row1 marked rtt' deadline now) (hle : row.now.val ≤ now.val) :
    ∀ part, part ∉ waitingChangedParts → part.Same row row1 := by
  intro part hnot
  cases part <;>
    first
    | exact False.elim (hnot (by decide))
    | { simp only [Part.Same, TcpLayerUser.connSynTimestampOffer, conn.Conn.offer_timestamps,
        hwf.state, hwf.send, hwf.rtt_config, hwf.settings, hwf.reopen, hwf.opened,
        hwf.probe_answered, hwf.idle, hwf.keep_alive_ms, hwf.user_timeout_ms,
        hwf.generation, hwf.ends, hwf.bound, hwf.reset, hwf.congestion, hwf.cc, hwf.agreed,
        hwf.send_cold, hwf.recv, hwf.recv_cold, hwf.send_buffer, hwf.recv_buffer,
        hwf.early, hwf.sacked, hwf.karn, hwf.resend, hwf.ecn, hwf.probes_unanswered, hwf.last_heard,
        hwf.outstanding_since, hwf.tw_at_far, hwf.ack_delay_ms, hwf.challenge,
        hwf.tx_base_sum, hwf.tx_max_len, hwf.tos, hwf.hop_limit, hwf.nagle,
        hwf.has_rx_ack_window, hwf.last_rx_ack_window, hwf.ts_recent, hwf.last_ack_sent,
        hwf.timers_time_wait, hwf.now, hle, and_self] }

/-- Observations kept by a waiting deferred backoff (identical to `backoffKept` without
`.listenCarried`, so `.SynSent` where `phase = .start` is covered directly and
`syn_recv_listen_carried` is discharged under its own `row1.state = .SynReceived` hypothesis). -/
private def waitingBackoffKept : List Obs :=
  [.names, .awaits, .live, .owed, .obl, .bytesSent, .phase, .calls, .syns,
    .stateFlags, .snd, .streams, .rcv, .sentAcks, .ts, .rxProc, .alive, .stall,
    .pfx, .pathRoom, .ackAllowance, .settingsRead]

private theorem waiting_backoff_log_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool)
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep)
      inc.start.isReopened) :
    let es := TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep
    ∀ o ∈ waitingBackoffKept, o.Kept nm l inc (l ++ es.map (closeEv nm inc.pair)) (es.map Ev.entry) := by
  dsimp only
  set es : List (Entry Msg) := TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep
  have hentries : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [appendOwn_entries, entries_map_entry]
  have hproj : proj (entries inc.log ++ es) = cwOpt cr t inc.proto :=
    proj_backoff (entries inc.log) t cong cr na rep
  have hproto : (Inc.appendOwn inc (es.map Ev.entry)).proto = cwOpt cr t inc.proto := by
    change proj (entries (Inc.appendOwn inc (es.map Ev.entry)).log) = _
    rw [hentries, hproj]
  have hnoOpen : ∀ e ∈ es.map Ev.entry, e.isOpen = false := by
    intro e he
    obtain ⟨entry, member, rfl⟩ := List.mem_map.1 he
    rcases mem_backoff member with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl
  intro o kept
  cases o <;>
    first
    | exact False.elim ((by decide : _ ∉ waitingBackoffKept) kept)
    | simp only [Obs.Kept, keptOf, appendOwn_agreed, appendOwn_start, hentries, hproto]
  case settingsRead =>
    apply settingsReads_append_noSettings
    intro entry member
    rcases mem_backoff member with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl
  case names =>
    rw [toHostLog_append]
    exact fun _ member => names_subset_append _ _ member
  case awaits =>
    rw [toHostLog_append, toHostLog_closeEvs]
    apply awaitsAt_append_conns
    intro tag member
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 member
    rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl
  case live =>
    refine ⟨by rw [ended_cw]; exact id, by rw [awaitingRstClose_cw]; exact id,
      pendingAbort_cw _ _ _ _, by rw [abortCall_backoff]; exact id, ?_⟩
    unfold connectionLive
    rw [openCall_backoff, hproj, phase_cw, ended_cw]
    exact id
  case owed => exact owedReplies_cw _ _ _ _
  case obl => exact fun _ => obligations
  case bytesSent => exact congrFun (bytesSent_cw _ _ _)
  case phase => exact phase_cw _ _ _ _
  case calls =>
    refine ⟨?_, ?_, closeCall_backoff _ _ _ _ _ _, ?_⟩
    · unfold listening
      rw [lastCall_backoff, hproj, ended_cw, peerSyn_cw, ourSyns_cw]
      rfl
    · rw [appendOwn_log]
      exact TcpLayerTopTimersTickReads.listens_append_noOpen _ _ hnoOpen
    · simp only [es, nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn,
        diffservNow, ttlNow, openedPassively, lastCall_backoff, and_self]
  case syns =>
    simp only [ourSyns_cw, peerSyns_cw, peerSyn_cw, passiveOpen_cw, crossingSyns_cw,
      crossingOptionsSettled_cw, established_cw, and_self]
  case stateFlags =>
    simp only [timeWait_cw, closing_cw, lastAck_cw, ourFinAcked_cw, and_self]
  case snd =>
    exact ⟨sndState_cw _ _ _ _, ourFinSeq_cw _ _ _, sentBefore_cw _ _ _ _,
      ackedStreamOffset_cw _ _ _ _⟩
  case streams =>
    simp only [es, sendStream_backoff, written_backoff, sentNew_backoff, receivedStream_backoff,
      urgentEndOffset_backoff, and_self]
  case rcv =>
    simp only [receiveState_cw, peerFinSeq_cw, rcvUpOffset_cw, rcvdData_cw,
      peerOctets_cw, acceptedBytes_cw, recvOctets_cw, and_self]
  case sentAcks =>
    refine ⟨receiveState_cw _ _ _ _, ?_⟩
    intro n e _ accepted
    simpa only [SentAcksOk, sentAcks_cw] using accepted
  case ts =>
    rw [tsState_cw]
    exact ⟨id, fun state stateEq => ⟨state, stateEq, rfl, rfl, rfl, rfl⟩⟩
  case rxProc => simp only [rxs_cw, and_self]
  case alive =>
    simp only [keepAlivesUnanswered_cw, lastKeepAliveTime_cw, probesAnswered_cw, and_self]
  case stall =>
    refine ⟨by rw [hproj, sndState_cw]; rfl, ?_⟩
    intro y outstandingY
    obtain ⟨_, stall, _, _⟩ :=
      stall_append tcpEndpointConfig inc.agreed y t es (entries inc.log)
        (fun _ member => stallQuiet_of_backoff member) outstandingY
    exact ⟨stall, TcpLayerTopTimersTickRtoRmiLog.rtoProbeSince_append_quiet inc.agreed y es
        (entries inc.log) (fun _ member => stallQuiet_of_backoff member) outstandingY, fun k same =>
      sameStall_append inc.agreed _ es y k (fun _ member => backoff_nonTxRx member) same⟩
  case pfx => exact ⟨es, rfl⟩
  case pathRoom =>
    intro old e member time mtu kind
    rcases mem_cw cr t inc.proto member with previous | reduced
    · exact old e previous time mtu kind
    · subst e
      rcases kind with impossible | impossible <;> cases impossible
  case ackAllowance => exact ackAllowance_cw _ _ _ _

private theorem rowPendingReports_r1_mem {B E : Type} (row : conn.Conn B E) (r0 : Report) :
    r0 ∈ rowPendingReports { row with reports := r1Reports row } ↔
      r0 ∈ rowPendingReports row ∨
        ((!row.retrans.r1_advised &&
          (match row.settings.reports with | .On => true | .Off => false)) = true ∧
          r0 = .excessiveRetransmission) := by
  unfold rowPendingReports r1Reports
  cases row.retrans.r1_advised <;> cases row.settings.reports <;>
    cases row.reports.r1 <;> cases row.reports.close <;>
    simp <;> tauto

/-- The marker after `backoff_waiting_first` (layers/tcp/src/output.rs:1810,
`TcpLayerTier1.waitingFirstReducedUntil`) covers the data end and ISS + 1
(`MarkerCovers`, RFC 3168 section 6.1.2): a timeout before any data counts as
this window's reduction, so with SND.UNA = ISS and SND.MAX = ISS (the first
SYN or SYN,ACK deferred) the marker is ISS + 1, the window the SYN opens, and
otherwise it is SND.MAX, past ISS (`TcpLayerTier1.eceDataEnd_le_max`). -/
theorem waitingBackoff_marker_covers {B E : Type} (row : conn.Conn B E)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una.val ≤ row.send.max.val)
    (hlim : row.send.max.val < seq.LIMIT.val) :
    max (TcpLayerTier1.eceDataEnd row.send).val (row.send.iss.val + 1) ≤
      (TcpLayerTier1.waitingFirstReducedUntil row.send
        (decide (row.send.una = row.send.iss))).val := by
  have hde := TcpLayerTier1.eceDataEnd_le_max row.send
  have hL : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  unfold TcpLayerTier1.waitingFirstReducedUntil
  split
  · rename_i hs
    have hu : row.send.una = row.send.iss := of_decide_eq_true hs
    have huv : row.send.una.val = row.send.iss.val := by rw [hu]
    split
    · rename_i hmi
      have hmv : row.send.max.val = row.send.iss.val := by rw [hmi]
      rw [core.num.U64.saturating_add_val_eq]
      have hmx : UScalar.max .U64 = 2 ^ 64 - 1 := by
        rw [UScalar.max_def]; simp [UScalarTy.numBits]
      have h1 : (1#u64).val = 1 := rfl
      rw [hmx, h1]
      exact Nat.max_le.mpr ⟨by omega, by omega⟩
    · rename_i hmi
      have hne : row.send.max.val ≠ row.send.iss.val := fun h => hmi (UScalar.eq_of_val_eq h)
      exact Nat.max_le.mpr ⟨hde, by omega⟩
  · rename_i hs
    have hne : row.send.una.val ≠ row.send.iss.val := fun h => hs (decide_eq_true (UScalar.eq_of_val_eq h))
    exact Nat.max_le.mpr ⟨hde, by omega⟩

private theorem deferred_backoff_rmi
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {l : List (CallsEv Msg)} {nm : Nat} {p}
    {row rowI row1 marked : conn.Conn Bf Rn} {inc : Inc Msg}
    {rtt' : fictionet_core.rtt.Tcp} {deadline now : U64}
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (hbounds : HasFourTuple row.state → RowBounds row)
    (hcongClean : HasFourTuple row.state → established inc.agreed inc.proto = true →
      dupAcks inc.agreed (entries inc.log) = 0 ∧
      inRecovery inc.agreed (entries inc.log) = false ∧
      (lossEpisode inc.agreed (entries inc.log)).1 = none)
    (hft : HasFourTuple row.state) (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hlim : row.send.max.val < seq.LIMIT.val)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hle : row.now.val ≤ now.val) (hpair : p = inc.pair)
    (hrec : RowRecovery row inc) (horig : DeferredOriginFacts row inc)
    (htr0 : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig
      (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).agreed
      (entries (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).log)
      (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).start.isReopened)
    (hproto' : (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).proto = inc.proto)
    (hwf : WaitingRowFields row rowI row1 marked rtt' deadline now)
    (hrtoVal : rtt'.rto.val = min 60000 (2 * row.rtt.rto.val))
    (hssVal : rtt'.short_syn_timeout = (row.rtt.short_syn_timeout || decide (row.send.una = row.send.iss)))
    (hkeepFromLe : row.keep_alive_from.val ≤ row1.keep_alive_from.val) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ (waitingBackoffEntries row now).map (closeEv nm p)) nm row1
      (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)) := by
  let na : Bool := @decide (RtoR1Due row now) (Classical.propDecidable _)
  let rep : Bool := na && !row.retrans.r1_advised &&
    (match row.settings.reports with | .On => true | .Off => false)
  let entriesB : List (Entry Msg) := waitingBackoffEntries row now
  have hwb : waitingBackoffEntries row now = rtoBackoffEntries now.val none false na rep := rfl
  have hentriesB : entriesB = rtoBackoffEntries now.val none false na rep := rfl
  let inc' : Inc Msg := Inc.appendOwn inc (entriesB.map Ev.entry)
  have hkept : ∀ o ∈ waitingBackoffKept,
      o.Kept nm l inc (l ++ entriesB.map (closeEv nm inc.pair)) (entriesB.map Ev.entry) := by
    rw [hentriesB]
    exact waiting_backoff_log_kept nm l inc now.val none false na rep (by
      simpa only [appendOwn_agreed, appendOwn_start, appendOwn_entries, entries_map_entry,
        hwb] using hno')
  have hpartsSame := waiting_parts_same hwf hle
  rw [hpair]
  refine rowMatchesInc_frame hm hbounds waitingChangedParts hpartsSame waitingBackoffKept hkept ?_
  frame_rest
  case listen_sync => exact listen_sync_backoff hft hwf.state
  case syn_recv_listen_carried =>
    simp only [Fld.holds, hwf.state, hwf.opened, hwf.reopen, hwf.bound, hwf.ends,
      appendOwn_agreed, appendOwn_start, appendOwn_log]
    intro hsr hop hnr
    have hph : phase inc.agreed inc.proto ≠ .start := by
      rw [hm.phase_eq]; simp [rowPhase, hsr]
    have hlc : listenCarried inc.agreed (inc.log ++ (waitingBackoffEntries row now).map Ev.entry) =
        listenCarried inc.agreed inc.log := by
      rw [hwb]
      exact listenCarried_append inc.agreed _ inc.log hph
        (fun _ member => backoff_listenQuiet _ member)
    have hawaits : awaitsAt nm (toHostLog (l ++ (waitingBackoffEntries row now).map (closeEv nm inc.pair))) =
        awaitsAt nm (toHostLog l) := by
      rw [toHostLog_append, toHostLog_closeEvs]
      apply awaitsAt_append_conns
      intro tag member
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 member
      rw [hwb] at he
      rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hm.syn_recv_listen_carried hsr hop hnr
    refine ⟨s1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [hlc]
    · rwa [hlc]
    · rwa [hlc]
    · rwa [hawaits]
    · rwa [hlc]
    · intro Secret cfgOf secret net a h1 h2 h3
      rw [hlc]
      exact s7 Secret cfgOf secret net a h1 h2 h3
  case tw_una_max =>
    intro htw'; rw [hwf.state] at htw'; exact (hntw htw').elim
  case last_send_rto =>
    intro four _ y _ _ hout _
    have heo0 : earliestOutstanding inc.agreed inc.proto = none :=
      TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm (hwf.state ▸ four) hiss huna
    change outstanding (sndState inc.agreed inc'.proto) y = true at hout
    rw [hproto', not_outstanding_of_earliest_none inc.agreed inc.proto y heo0] at hout
    cases hout
  case cong_sync =>
    simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry,
      hwf.state, hwf.send, hwf.congestion, hwf.cc, hwf.send_cold, hwf.resend,
      hwf.agreed, hwf.ends, hwf.has_rx_ack_window, hwf.last_rx_ack_window]
    intro four hest
    have hest0 : established inc.agreed inc.proto = true := by
      change established inc.agreed inc'.proto = true at hest; rwa [hproto'] at hest
    obtain ⟨hdup0, hir0, hle0⟩ := hcongClean four hest0
    have prev := hm.cong_sync four hest0
    unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at prev ⊢
    simp only [appendOwn_agreed, appendOwn_entries, entries_map_entry, hwf.send, hwf.send_cold]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, _, _⟩ := prev
    have heo0 : earliestOutstanding inc.agreed inc.proto = none :=
      TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm four hiss huna
    have hdup' : dupAcks inc.agreed (entries inc.log ++ entriesB) = 0 := by
      rw [hentriesB]; exact dupAcks_backoff inc.agreed (entries inc.log) now.val none false na rep
    have hir' : inRecovery inc.agreed (entries inc.log ++ entriesB) = false := by
      rw [hentriesB]; exact inRecovery_backoff inc.agreed (entries inc.log) now.val none false na rep
    have hloss' : lossEpisode inc.agreed (entries inc.log ++ entriesB) =
        lossEpisode inc.agreed (entries inc.log) := by
      rw [hentriesB, lossEpisode_backoff inc.agreed (entries inc.log) now.val none false na rep]
      cases hp : lossEpisode inc.agreed (entries inc.log) with
      | mk fst snd => rw [hp] at hle0; dsimp only at hle0; subst hle0; simp [prevAfterTimeout, hp]
    have hrtorec' : rtoRecoveryPoint inc.agreed (entries inc.log ++ entriesB) =
        rtoRecoveryPoint inc.agreed (entries inc.log) := by
      rw [hentriesB, rtoRecoveryPoint_backoff inc.agreed (entries inc.log) now.val none false na rep]
      change (if (earliestOutstanding inc.agreed inc.proto).isSome then _ else _) = _
      rw [heo0]; rfl
    have hcongNow' : congestionNow (entries inc.log ++ entriesB) = congestionNow (entries inc.log) := by
      rw [hentriesB]; exact congestionNow_backoff (entries inc.log) now.val none false na rep
    refine ⟨(by rw [hcongNow']; exact c1), c2, c3,
      (by rw [hdup', ← hdup0]; exact c4), (by rw [hdup', ← hdup0]; exact c5),
      (by rw [hir', hloss', ← hir0]; exact c6), (by rw [hir', hloss', ← hir0]; exact c7),
      (fun ep hep => by rw [hloss', hle0] at hep; cases hep),
      (by rw [hrtorec']; exact c9),
      (by change row.has_rx_ack_window = true ↔ ((rxs inc'.proto).filter _).isEmpty = false; rw [hproto']; exact c10),
      (by intro r hr; change ((rxs inc'.proto).filter _).getLast? = some r at hr; rw [hproto'] at hr; exact c11 r hr),
      (by rw [hloss']; exact c12),
      (fun _ _ _ _ _ _ y hy1 hy2 _ => by rw [huna] at hy1; omega),
      rowRepairHistory_after_timer (entries inc.log)
        (TcpLayerTopTimersTickRtoRmiLog.backoffRest now.val none false na rep) now.val
        (by rw [appendOwn_entries, entries_map_entry, hwb];
            exact congrArg _ (rtoBackoffEntries_eq now.val none false na rep))
        (fun e he x m h => by
          subst h
          rcases restKind_of_mem he with ⟨_, h⟩ | h | h | h <;> cases h)⟩
  case cubic_sync =>
    intro _ _ active
    have cubic : row1.cc.cubic = row.cc.cubic := congrArg (·.cubic) hwf.cc
    rw [cubic] at active
    have old := hm.cubic_sync hft hntw active
    have heo : earliestOutstanding inc.agreed (proj (entries inc.log)) = none :=
      TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm hft hiss huna
    have logEq : cubicCaBounds inc.agreed (entries inc.log ++ waitingBackoffEntries row now) =
        cubicCaBounds inc.agreed (entries inc.log) := by
      rw [hwb]
      exact TcpLayerTopTimersTickRtoRmiLog.cubicCaBounds_quiet_backoff _ _ _ _ _
        (by rw [heo]; rfl)
    rw [show inc'.proto = inc.proto from hproto', appendOwn_agreed, appendOwn_entries,
      entries_map_entry, logEq, hwf.settings, hwf.congestion, hwf.send, cubic]
    exact old
  case ecn_sync =>
    simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry,
      hwf.state, hwf.agreed, hwf.ecn, hwf.send]
    intro four
    obtain ⟨e1, e2, e3, e4, e5, e6, _, _, _, _, _⟩ := hm.ecn_sync four
    have markerBound := TcpLayerTier1.waitingFirstReducedUntil_le_ceiling
      row.send (decide (row.send.una = row.send.iss))
    have hprotoEq : (Inc.appendOwn inc (List.map Ev.entry (waitingBackoffEntries row now))).proto = inc.proto := hproto'
    rw [hprotoEq]
    refine ⟨e1, e2, e3, e4, e5, e6,
      fun _ => by rw [hwb]; exact reducedThisWindow_backoff inc.agreed (entries inc.log) now.val none false na rep,
      ?_, by
        rw [hwb]
        exact reductionWindow_at_sent
          ((lastReductionOffset_backoff _ _ _ _ _ _ _).trans
            (congrArg some (sentNew_backoff _ _ _ _ _ _ _).symm)) markerBound
          (waitingBackoff_marker_covers row hiss (by rw [huna]) hlim)⟩
    intro _ i x m hi _ _ _ _ _ _ _ hnoTe
    have hilt : i < (entries inc.log).length := by
      by_contra hge
      have hmem' : Entry.received x m ∈ entriesB := by
        have := List.getElem?_append_right (Nat.not_lt.mp hge) (l₁ := entries inc.log) (l₂ := entriesB)
        rw [this] at hi; exact List.mem_of_getElem? hi
      rw [hentriesB] at hmem'
      rcases mem_backoff hmem' with h0 | ⟨_, h0⟩ | h0 | h0 | h0 <;> cases h0
    have hne := hnoTe (entries inc.log).length hilt
      (by rw [List.length_append, hwb, rtoBackoffEntries_eq]; simp)
      (.timerExpired now.val)
      (by rw [List.getElem?_append_right (le_refl _), Nat.sub_self, hwb, rtoBackoffEntries_eq]; rfl)
    simp [Entry.ecnHoldExpiry?] at hne
  case owed_sync =>
    simp only [Fld.holds, hwf.state, hwf.send, hwf.recv]
    intro four r0 hr0
    have hprotoEq : inc'.proto = inc.proto := hproto'
    rw [hprotoEq] at hr0
    rcases hm.owed_sync four r0 hr0 with ⟨n, rfl, ha, hle'⟩ | ⟨rfl, ha⟩ | ⟨rfl, hnx⟩
    · exact Or.inl ⟨n, rfl, hwf.ack_owed_mono ha, hle'⟩
    · exact Or.inr (Or.inl ⟨rfl, hwf.ack_owed_mono ha⟩)
    · exact Or.inr (Or.inr ⟨rfl, hnx⟩)
  case alive_sync =>
    simp only [Fld.holds, hwf.state, hwf.send, hwf.probe_answered, hwf.idle,
      hwf.probes_unanswered, hwf.last_heard]
    intro four
    have hprotoEq : inc'.proto = inc.proto := hproto'
    rw [hprotoEq]
    obtain ⟨c1, c2, c3⟩ := hm.alive_sync four
    refine ⟨c1, fun hon => ?_, c3⟩
    obtain ⟨d1, d2, d3⟩ := c2 hon
    exact ⟨d1, fun x hx => (d2 x hx).trans hkeepFromLe, fun t0 ht0 => (d3 t0 ht0).trans hkeepFromLe⟩
  case ack_allowance_sync =>
    simp only [Fld.holds, hwf.state, hwf.agreed, hwf.recv, hwf.recv_cold, hwf.recv_buffer]
    intro four hns
    have hprotoEq : inc'.proto = inc.proto := hproto'
    rw [hprotoEq]
    obtain ⟨a1, a2, a3⟩ := hm.ack_allowance_sync four hns
    refine ⟨a1, a2, fun ha => ?_⟩
    rcases hwf.ack_owed_imp ha with ho | hf
    · exact a3 ho
    · exact Or.inl (le_trans (hm.ack_timer_unacked four hns hf) a1)
  case ack_timer_unacked =>
    exact ack_timer_unacked_backoff hm hwf.state
      (show row1.recv.unacknowledged = row.recv.unacknowledged by rw [hwf.recv])
      hwf.timers_ack_cases
  case tw_retransmit_clear =>
    intro htw'; rw [hwf.state] at htw'; exact (hntw htw').elim
  case retrans_sync =>
    intro _ hlt; rw [hwf.send, huna] at hlt; exact (Nat.lt_irrefl _ hlt).elim
  case rto_sync =>
    rw [hwb]
    exact deferred_rto_sync_backoff hm hwf.state hiss huna hdef hrec horig htr0
      (by rw [hwf.rtt, hrtoVal]) (by rw [hwf.rtt, hssVal]) na rep
  case retrans_timer_ge_lastSend =>
    intro _ _ hlt; rw [hwf.send, huna] at hlt; exact (Nat.lt_irrefl _ hlt).elim
  case karn_sync =>
    simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry,
      hwf.state, hwf.send, hwf.agreed, hwf.karn]
    intro four
    obtain ⟨k1, _⟩ := hm.karn_sync four
    refine ⟨(fun ha => by obtain ⟨a1, a2, _⟩ := k1 ha; rw [huna] at a1; omega),
      (fun _ _ _ _ _ _ _ _ _ _ hy1 hy2 _ => by rw [huna] at hy1; omega)⟩

/-- Every entry after the expiry of an RTO backoff is quiet for the row records. -/
private theorem quiet_of_restKind {t : Nat} {e : Entry Msg} (h : RestKind t e) :
    TcpLayerTopRowRecovery.Quiet e := by
  rcases h with ⟨c, rfl⟩ | rfl | rfl | rfl
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inr ⟨t, rfl⟩, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩

/-- **The row records across `backoff_waiting_first`.** A waiting deferred first send
(SND.UNA = SND.MAX, `first_handoff = Deferred`) whose RTO backs off keeps its records against
the log with the expiry, the negative advice and the R1 report appended: nothing is
outstanding, so the recovery ends, the Limited Transmit count and the SACK board read
nothing new; the deferred origin and its position stay, and its counted expiries are the
native count (RFC 6298 section 5.5, RFC 1122 section 4.2.3.5); the estimate is kept
(the spec's expiry and `Estimator::expire` both leave SRTT and RTTVAR). -/
private theorem deferred_backoff_rowRecords
    {l : List (CallsEv Msg)} {nm : Nat}
    {row rowI row1 marked : conn.Conn Bf Rn} {rtt' : fictionet_core.rtt.Tcp} {deadline now : U64}
    {inc : Inc Msg} {na rep : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    (hr0 : RowRecords (runsLaw laws) row inc)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (hft : HasFourTuple row.state) (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hsynSent : row.state ≠ .SynSent → row.state ≠ .SynReceived →
      row.send.iss.val < row.send.max.val)
    (hdef : row.retrans.first_handoff = .Deferred)
    (horig : DeferredOriginFacts row inc)
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened)
    (hsack : TcpLayerSackInv.SackBoardInv (runsLaw laws) row)
    (hwf : WaitingRowFields row rowI row1 marked rtt' deadline now)
    (hle : row.now.val ≤ now.val)
    (since : row1.retrans.una_since = row.retrans.una_since)
    (handoff : row1.retrans.first_handoff = row.retrans.first_handoff)
    (probeSeen : row1.retrans.probe_seen = row.retrans.probe_seen)
    (probeSince : row1.retrans.probe_since = row.retrans.probe_since)
    (count : row1.retrans.retransmissions = rtoExpiryCount row)
    (estimate : (RttProofs.tcp row1.rtt).estimate = (RttProofs.tcp row.rtt).estimate)
    (lastSend : row1.incarnation.last_send = row.incarnation.last_send)
    (_isn : row1.isn = row.isn) (armed : row.timers.retransmit ≠ seq.FAR) :
    RowRecords (runsLaw laws) row1
      (Inc.appendOwn inc ((rtoBackoffEntries now.val none false na rep).map Ev.entry)) := by
  set inc' := Inc.appendOwn inc ((rtoBackoffEntries now.val none false na rep : List (Entry Msg)).map Ev.entry)
  have hag : inc'.agreed = inc.agreed := rfl
  have hent0 : entries inc'.log = entries inc.log ++ rtoBackoffEntries now.val none false na rep := by
    rw [appendOwn_entries, entries_map_entry]
  have hent : entries inc'.log =
      (entries inc.log ++ [.timerExpired now.val]) ++ backoffRest now.val none false na rep := by
    rw [hent0, append_backoff_eq]
  have hq : ∀ e ∈ (backoffRest now.val none false na rep : List (Entry Msg)),
      TcpLayerTopRowRecovery.Quiet e := fun e he => quiet_of_restKind (restKind_of_mem he)
  have hproto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log)
    rw [hent0, TcpLayerTopTimersRtoRfc.proj_rtoBackoffEntries]
    rfl
  have heo : earliestOutstanding inc.agreed inc.proto = none :=
    TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm hft hiss huna
  have heo' : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := heo
  have hnot_lt : ¬ row.send.una.val < row.send.max.val := by
    rw [huna]; exact Nat.lt_irrefl _
  obtain ⟨hrec0, hrd0, hpath0, _⟩ := hr0
  obtain ⟨hpos0, _, _⟩ := hrec0.retryDeferred hft huna hdef
  have hcount := (deferred_rtoStallSince_and_count (now := now) hm hft hntw hiss huna hdef hrec0
    horig htr armed).2.2.2.2
  have g_ecn_ece : row1.ecn.ece_owed = row.ecn.ece_owed := by rw [hwf.ecn]
  have g_hold : row1.ecn.timer_hold = false := by rw [hwf.ecn]
  have g_tsb : row1.send_cold.ts_bytes = row.send_cold.ts_bytes := by rw [hwf.send_cold]
  have g_tsa : row1.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at := by rw [hwf.send_cold]
  have g_ple : row1.send_cold.prev_loss_end = row.send_cold.prev_loss_end := by rw [hwf.send_cold]
  have g_pmss : row1.send_cold.path_mss = row.send_cold.path_mss := by rw [hwf.send_cold]
  have hnow1 : row.now.val ≤ row1.now.val := by rw [hwf.now]; exact hle
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `RowRecovery row1 inc'`
    refine
      { newreno_sync := fun _ hsyn => by
          rw [hwf.send, hwf.congestion]
          rw [hwf.send] at hsyn
          rw [hag, hent,
            TcpLayerTopRowRecovery.append_quiet_of_snoc _
              (TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_quiet inc.agreed) _ _ hq,
            TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_timer]
          simp only [heo', Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          exact hrec0.newreno_sync hft hsyn
        limited_sync := fun _ _ _ _ => by
          rw [hag, hent,
            TcpLayerTopRowRecovery.append_quiet_of_snoc _
              (TcpLayerTopRowRecovery.limitedSent_snoc_quiet inc.agreed) _ _ hq,
            TcpLayerTopRowRecovery.limitedSent_snoc_timer]
          exact Nat.zero_le _
        retrans_origin_sync := fun _ hfl => by
          rw [hwf.send] at hfl; exact (hnot_lt hfl).elim
        rto_sync := fun _ hsyn rp hrp => by
          rw [hwf.send, hwf.congestion]
          rw [hwf.send] at hsyn
          rw [hag, hent,
            TcpLayerTopRowRecovery.append_quiet_of_snoc _
              (TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_quiet inc.agreed) _ _ hq,
            TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_timer] at hrp
          simp only [heo', Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hrp
          exact hrec0.rto_sync hft hsyn rp hrp
        handoff_sync := fun _ _ => by
          rw [handoff, hdef]
          refine ⟨fun _ => ?_, fun h0 => by cases h0⟩
          obtain ⟨o, ho, hseq, htime, _, _⟩ := (hrec0.handoff_sync hft huna).1 hdef
          have hpos1 : earliestRtoPosition inc.agreed (entries inc.log ++ [.timerExpired now.val]) =
              some (UInt32.ofNat row.send.una.val) := by
            rw [earliestRtoPosition_snoc_timer, hpos0]
          obtain ⟨p1, _, p3⟩ := TcpLayerTopRowRecovery.rto_append_quiet inc.agreed _ _ hq _ hpos1
          refine ⟨o, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hag, hent,
              TcpLayerTopRowRecovery.append_quiet_of_snoc _
                (TcpLayerTopRowRecovery.deferredRtoOrigin_snoc_quiet inc.agreed) _ _ hq,
              deferredRtoOrigin_snoc_timer, ho]
          · rw [hwf.send]; exact hseq
          · rw [since]; exact htime
          · rw [hag, hent, hwf.send]; exact p1
          · rw [count, hag, hent, hwf.send, p3]; exact hcount
        syn_resent_timeout := fun hss hsyns => by
          rw [hproto] at hsyns
          rw [hwf.congestion]
          exact hrec0.syn_resent_timeout (hwf.state ▸ hss) hsyns
        karn_before := by
          intro _ _ act
          rw [hwf.karn] at act
          obtain ⟨h1, h2, _⟩ := (hm.karn_sync hft).1 act
          have := congrArg UScalar.val huna
          omega
        rto_est_sync := fun _ => by
          have hepos : (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true := by
            rw [hpos0]; rfl
          rw [estimate, hag, hent0, rtoAfter_backoff,
            TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_timerExpired _ _ _ _ hepos]
          exact hrec0.rto_est_sync hft
        last_send_sync := fun _ t0 ht0 => by
          unfold TcpLayerTopRowRecovery.lastTextSendAt at ht0
          change ((txs inc'.proto).filter _).getLast?.map _ = some t0 at ht0
          rw [hproto] at ht0
          rw [lastSend]
          exact hrec0.last_send_sync hft t0 ht0
        karn_after := by
          intro _ _ active
          rw [hwf.karn] at active
          obtain ⟨lo, hi, _⟩ := (hm.karn_sync hft).1 active
          have := congrArg UScalar.val huna
          omega
        deferred_origin := fun _ =>
          { unheld_deferred := fun _ _ _ _ _ _ => by rw [handoff, hdef]
            flight_no_handoff := fun hfl => by
              rw [hwf.send] at hfl; exact absurd hfl hnot_lt
            non_live_no_handoff := fun hnl => by
              rw [hwf.state] at hnl; rw [handoff]
              exact (hrec0.deferred_origin hft).non_live_no_handoff hnl
            fin_acked_no_handoff := fun hfw => by
              rw [hwf.state] at hfw; rw [handoff]
              exact (hrec0.deferred_origin hft).fin_acked_no_handoff hfw
            syn_prefix_sync := by
              rw [hag, hent]
              exact TcpLayerTopRowRecovery.syn_prefix_sync_append_quiet inc.agreed _ _ hq
                (TcpLayerTopRowRecovery.syn_prefix_sync_snoc_timer inc.agreed (entries inc.log)
                  now.val (hrec0.deferred_origin hft).syn_prefix_sync)
            idle_probe_sync := fun _ _ _ o ho => by
              rw [hag, hent,
                TcpLayerTopRowRecovery.append_quiet_of_snoc _
                  (TcpLayerTopRowRecovery.deferredRtoOrigin_snoc_quiet inc.agreed) _ _ hq,
                deferredRtoOrigin_snoc_timer] at ho
              refine Or.inl ?_
              rw [hwf.send, probeSince]
              exact (hrec0.deferred_origin hft).probe hft huna hdef armed o ho }
        una_since_far := hrec0.una_since_far.of_armed hft (Or.inr hdef) armed since
        flight_cover := TcpLayerTopRowRecovery.flightCover_of_idle
          (Nat.le_of_eq (by rw [hwf.send, huna]))
        resent_sync := hrec0.resent_sync.timer_idle (t := now.val) (fun _ => hft) (congrArg (·.iss) hwf.send)
          (congrArg (·.una) hwf.send) (congrArg (·.max) hwf.send) (by rw [hwf.send_cold])
          (by rw [hwf.congestion]) (Nat.le_of_eq (by rw [huna])) heo' hag (by rw [hent]; simp) hq }
  · -- `RowReads row1 inc'`: the receipt changes the timers, the RTT, what the row owes and the
    -- ECN hold and reduction, and appends timer entries.
    refine TcpLayerTopRowReads.RowReads.frame hrd0 waitingChangedParts (waiting_parts_same hwf hle)
      [.ecnHold, .reducedUntil]
      (by
        intro p hp
        cases p
        all_goals first
          | exact False.elim (hp (by decide))
          | exact handoff
          | exact hwf.challenge
          | exact probeSeen
          | exact _isn
          | exact g_ecn_ece
          | (show row1.send_cold.active_ts_offer = row.send_cold.active_ts_offer
             rw [hwf.send_cold]))
      (.challenge :: TcpLayerTopRowReads.RObs.protoGroups)
      (fun o ho => by
        rcases List.mem_cons.mp ho with rfl | ho
        · exact TcpLayerTopRowReads.RObs.challenge_of_append hag _ hent0
        · exact TcpLayerTopRowReads.RObs.kept_of_proto hag hproto o ho)
      TcpLayerTopRowReads.allStates (TcpLayerTopRowReads.mem_allStates _) ?_
    reads_rest
    case syn_sent =>
        intro hss
        have hold_ss := hrd0.syn_sent
        have hss0 : row.state = .SynSent := hwf.state ▸ hss
        have sf0 := hold_ss hss0
        exact
          { ack_far := by
              rcases hwf.timers_ack_cases with hfar | hsame
              · exact hfar
              · exact hsame.trans sf0.ack_far
            unacked_zero := by rw [hwf.recv]; exact sf0.unacked_zero
            urgent_clear := by rw [hwf.recv_cold]; exact sf0.urgent_clear
            no_kept_fin := by rw [hwf.recv, hwf.recv_cold]; exact sf0.no_kept_fin
            no_owed := by rw [hag, hproto]; exact sf0.no_owed
            ts_bytes_small := by rw [g_tsb]; exact sf0.ts_bytes_small
            ts_bytes_at_le := by rw [g_tsa]; exact le_trans sf0.ts_bytes_at_le hnow1
            prev_loss_zero := by rw [g_ple]; exact sf0.prev_loss_zero
            ece_clear := by rw [g_ecn_ece]; exact sf0.ece_clear
            hold_clear := g_hold
            early_far := by rw [hwf.recv_cold]; exact sf0.early_far
            bytes_zero := fun t => by rw [hproto]; exact sf0.bytes_zero t
            stamps_off := by rw [hwf.agreed]; exact sf0.stamps_off
            probe_far := by rw [probeSince]; exact sf0.probe_far
            our_syn := TcpLayerTopRowReads.ourSynIss_of_same sf0.our_syn
              (congrArg (·.iss) hwf.send) (congrArg (·.max) hwf.send) (by rw [hproto])
            ecn_off := by rw [hwf.agreed]; exact sf0.ecn_off
            active := by rw [hwf.opened]; exact sf0.active
            recover_iss := by rw [hwf.congestion, hwf.send]; exact sf0.recover_iss
            handoff_sent := by rw [hwf.send, handoff]; exact sf0.handoff_sent
            not_fast := by rw [hwf.congestion]; exact sf0.not_fast
            unsent_ts_offer := by rw [hwf.send, hwf.send_cold]; exact sf0.unsent_ts_offer }
    case fin_ack_owed =>
      rcases hwf.timers_ack_cases with hfar | hsame
      · intro _ _ _ hne; exact absurd hfar hne
      · exact TcpLayerTopRowReads.finAckOwed_of_same hrd0.fin_ack_owed hwf.state
          (congrArg (·.fin) hwf.recv) hsame hwf.ack_owed_mono
    case synack_ack =>
      exact TcpLayerTopRowReads.synAckAck_of_step hrd0.synack_ack hwf.state
        (fun h => by rw [hag, hproto] at h; exact h)
        (congrArg (·.max) hwf.send) (congrArg (·.iss) hwf.send) hwf.ack_owed_mono
        (congrArg (·.una) hwf.send)
    case seat_reads =>
      intro opening unsent due
      rw [hwf.state] at opening
      have empty : row.send.max = row.send.iss := by simpa only [hwf.send] using unsent
      rw [hwf.isn] at due
      have none := (hrd0.seat_reads opening empty due).2.1
      rw [hdef] at none
      cases none
    case rto_armed => exact TcpLayerTopRowReads.rtoArmed_of_una_eq_max (by rw [hwf.send]; exact huna)
    case fast_recover_lt_ru =>
      -- SND.UNA = SND.MAX: fast recovery would have SND.UNA <= recover (`fast_una_le`) and
      -- recover + 1 <= SND.MAX (`newreno_sync`); SYN-SENT and SYN-RECEIVED have none
      refine TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast ?_
      rw [hwf.congestion]
      intro fast
      by_cases h1 : row.state = .SynSent
      · exact (hrd0.syn_sent h1).not_fast fast
      by_cases h2 : row.state = .SynReceived
      · exact (hrd0.syn_recv_fresh h2).not_fast fast
      have hle := hrd0.fast_una_le hft fast
      have hnr := hrec0.newreno_sync hft (hsynSent h1 h2)
      have hu := congrArg UScalar.val huna
      cases he : newRenoRecoveryEnd inc.agreed (entries inc.log) with
      | none => have := hnr.2 he; omega
      | some e => have := (hnr.1 e he).2.2; omega
    case iss_guard =>
      -- the receipt clears the hold and puts the marker at SND.MAX or ISS + 1
      refine TcpLayerTopRowReads.issGuard_of_max g_hold ?_
      rw [hwf.ecn, hwf.send]
      exact TcpLayerTopRowReads.max_le_waitingFirst _ _
  · -- `RowPathCong row1 inc'`
    have hv : TcpLayerTopRowPath.rowIpVersion row1 = TcpLayerTopRowPath.rowIpVersion row := by
      unfold TcpLayerTopRowPath.rowIpVersion; rw [hwf.ends]
    have ho : TcpLayerTopRowPath.rowOptions row1 = TcpLayerTopRowPath.rowOptions row := by
      unfold TcpLayerTopRowPath.rowOptions; rw [hwf.agreed]
    exact
      { path_sync := fun _ hntw' rb k => by
          rw [g_pmss, hv, hproto]; rw [hwf.state] at hntw'
          exact hpath0.path_sync hft hntw' rb k
        mss_path := fun _ hntw' hfar => by
          rw [hwf.congestion, ho, g_pmss]; rw [hwf.state] at hntw'; rw [g_pmss] at hfar
          exact hpath0.mss_path hft hntw' hfar
        path_floor := fun _ hntw' => by
          rw [g_pmss]; rw [hwf.state] at hntw'
          exact hpath0.path_floor hft hntw' }
  · -- `RowSackCong (runsLaw laws) row1 inc'`
    refine { sack_board := fun _ rn hrn p hp1 hp2 => ?_
             sack_right := fun _ blk hb => ?_
             sack_above := fun _ rn hrn _ p hp1 hp2 => ?_
             sack_hist := fun _ blk hb => ?_ }
    · rw [hwf.sacked] at hrn
      obtain ⟨hlo, hhi⟩ := hsack.within rn hrn
      exact absurd (lt_of_le_of_lt (le_trans hlo hp1) (lt_of_lt_of_le hp2 hhi)) hnot_lt
    · rw [hag, hent0, TcpLayerTopTimersTickRtoRmiLog.sackedBlocks_rtoBackoff] at hb
      cases hb
    · rw [hwf.sacked] at hrn
      obtain ⟨hlo, hhi⟩ := hsack.within rn hrn
      exact absurd (lt_of_le_of_lt (le_trans hlo hp1) (lt_of_lt_of_le hp2 hhi)) hnot_lt
    · rw [hag, hent0, TcpLayerTopTimersTickRtoRmiLog.sackedBlocks_rtoBackoff] at hb
      cases hb

private theorem deferred_backoff_branch
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI ready rowRto row1 : conn.Conn Bf Rn}
    {now : U64} {closed : Bool} {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l) (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now) (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hft : HasFourTuple row.state) (hntw : row.state ≠ .TimeWait)
    (huna : row.send.una = row.send.max) (hdef : row.retrans.first_handoff = .Deferred)
    (hwake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (hret : row.timers.retransmit.val ≤ now.val)
    (hretFar : row.timers.retransmit.val < seq.FAR.val)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1)
    (hready : DeferredReady row rowI ready now)
    (hrto : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst ready now = ok rowRto)
    {ack : Bool} {ackAt persist wake : U64}
    (hack : if rowRto.timers.ack.val ≤ now.val ∧ rowRto.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack)
    (hpers : persist = seq.FAR ∨ persist = rowRto.timers.persist)
    (hw : wake.val = min rowRto.timers.retransmit.val
      (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))))
    (hafter : row1 = { rowRto with
      incarnation.ack_owed := ack,
      incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } })
    (hnoR2 : ¬ RtoR2Hit row now)
    (hinputs : DeferredHostInputs mem s cs)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
    TickRowRecordsKeep laws config key s s' cs l h at_ row now := by
  have harmed : row.timers.retransmit ≠ seq.FAR := fun h0 => by
    rw [h0] at hretFar; exact Nat.lt_irrefl _ hretFar
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  obtain ⟨p2, p3, p4, p5, p6, p7, p8, p9⟩ := ready_retransmit_premises hS hft hready
  obtain ⟨rowRto', hok2, _, hbackoffSpec⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ready now p2 p3 p4 p5 p6 p7 p8 p9
  obtain rfl : rowRto = rowRto' := ok_inj (hrto.symm.trans hok2)
  have hnoR2Ready : ¬ R2Hit ready now := fun hr => hnoR2 ((r2Hit_ready_iff hready).mp hr)
  have rr := readyRowFields_of hready
  have rf := readyFields_of hready
  have hunaReady : ready.send.max = ready.send.una := by rw [rr.send]; exact huna.symm
  rcases hbackoffSpec hnoR2Ready with ⟨_, hwaiting⟩ | ⟨hne, _⟩
  · clear hbackoffSpec
    classical
    let r1Hit : Prop := R1Hit ready now
    let marked : conn.Conn Bf Rn :=
      if r1Hit then
        { clearLimitedTransmit ready with
          incarnation.cold_mask := if ready.retrans.r1_advised then (clearLimitedTransmit ready).cold_mask
            else (clearLimitedTransmit ready).cold_mask ||| conn.COLD_RX,
          incarnation.retrans := { ready.retrans with
            retransmissions := rtoExpiryCount ready, r1_advised := true, negative_advice_owed := true },
          reports := r1Reports ready }
      else
        { clearLimitedTransmit ready with
          incarnation.retrans := { ready.retrans with retransmissions := rtoExpiryCount ready } }
    have hwaitMarked : TcpLayerTopTimersTickRto.WaitingBackoff
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        marked rowRto now := by
      have ite_conn_left_any : ∀ {P : Prop} (inst : Decidable P) (a b : conn.Conn Bf Rn),
          P → @ite _ P inst a b = a := fun _ _ _ h => ite_eq_left h
      have ite_conn_right_any : ∀ {P : Prop} (inst : Decidable P) (a b : conn.Conn Bf Rn),
          ¬ P → @ite _ P inst a b = b := fun _ _ _ h => ite_eq_right h
      by_cases h1 : r1Hit
      · simp only [marked, h1, ↓reduceIte]
        have h1' := h1; unfold r1Hit R1Hit at h1'; dsimp only at h1'
        rw [ite_conn_left_any _ _ _ h1'] at hwaiting
        exact hwaiting
      · simp only [marked, h1, ↓reduceIte]
        have h1' := h1; unfold r1Hit R1Hit at h1'; dsimp only at h1'
        rw [ite_conn_right_any _ _ _ h1'] at hwaiting
        exact hwaiting
    clear hwaiting
    obtain ⟨rtt', deadline, hrttBnd, hrtoVal, hrtoLo, hrtoHi, hssVal, hdeadVal, hidleCases⟩ :=
      hwaitMarked
    have hr1Iff : r1Hit ↔ RtoR1Due row now := r1Hit_ready_iff hready
    have hcmMarked : ColdMaskSound marked ∧
        (marked.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
      have hcmCleared := coldMaskSound_clearLimitedTransmit ready hready.cold_sound
      have hdefReady : (ready.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
        refine hready.deferred_bit.trans ?_
        obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle
        rw [hrI]
      have hdefCleared : ((clearLimitedTransmit ready).cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (row.cold_mask.val &&& conn.COLD_DEFERRED.val) :=
        (TcpLayerTopTimersTickRto.clearLimitedTransmit_deferred ready).trans hdefReady
      by_cases hr1 : r1Hit
      · simp only [marked, hr1, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · exact coldMaskSound_r2_cleared (row := clearLimitedTransmit ready) hcmCleared 255#u8
            (by unfold conn.COLD_TX; decide) (by unfold conn.COLD_RX; decide)
            (by
              apply UScalar.eq_of_val_eq
              rw [UScalar.val_and]
              have hlt : (if ready.retrans.r1_advised = true then (clearLimitedTransmit ready).cold_mask
                  else (clearLimitedTransmit ready).cold_mask ||| conn.COLD_RX).val < 2 ^ 8 := by
                have hb := (if ready.retrans.r1_advised = true then (clearLimitedTransmit ready).cold_mask
                  else (clearLimitedTransmit ready).cold_mask ||| conn.COLD_RX).hBounds
                dsimp only [UScalar.max, UScalarTy.numBits] at hb; omega
              exact (Nat.mod_eq_of_lt hlt).symm.trans (Nat.and_two_pow_sub_one_eq_mod _ 8).symm)
            (fun ht => by simpa [coldTx, clearLimitedTransmit] using ht)
            (fun ha _ => by unfold coldRx; simp [ha])
        · exact (TcpLayerTopTimersTickRto.r1_cold_mask_deferred ready.retrans.r1_advised
            (clearLimitedTransmit ready).cold_mask).trans hdefCleared
      · simp only [marked, hr1, ↓reduceIte]
        refine ⟨?_, hdefCleared⟩
        exact ⟨fun ht => hcmCleared.1 (by simpa [coldTx] using ht),
          fun hr => hcmCleared.2 (by simpa [coldRx] using hr)⟩
    have hmarkedSc : marked.send_cold = { ready.send_cold with
        limited_sent := marked.send_cold.limited_sent,
        limited_credit := marked.send_cold.limited_credit } := by
      dsimp only [marked, clearLimitedTransmit]
      by_cases h1 : r1Hit <;> simp only [h1, ↓reduceIte]
    have hwf : WaitingRowFields row rowI row1 marked rtt' deadline now := by
      have hmarkedEq :
          marked.state = row.state ∧ marked.send = row.send ∧ marked.rtt_config = row.rtt_config ∧
          marked.settings = row.settings ∧ marked.reopen = row.reopen ∧ marked.opened = row.opened ∧
          marked.probe_answered = row.probe_answered ∧ marked.idle = row.idle ∧
          marked.keep_alive_ms = row.keep_alive_ms ∧ marked.user_timeout_ms = row.user_timeout_ms ∧
          marked.now = now ∧ marked.generation = row.generation ∧ marked.ends = row.ends ∧
          marked.bound = row.bound ∧ marked.reset = row.reset ∧ marked.congestion = row.congestion ∧
          marked.cc = row.cc ∧ marked.agreed = row.agreed ∧ marked.recv = row.recv ∧
          marked.recv_cold = row.recv_cold ∧ marked.send_buffer = row.send_buffer ∧
          marked.recv_buffer = row.recv_buffer ∧ marked.early = row.early ∧ marked.sacked = row.sacked ∧
          marked.karn = row.karn ∧ marked.resend = row.resend ∧
          (∀ reduced : U64, { marked.ecn with reduced_until := reduced } =
            { row.ecn with timer_hold := false, reduced_until := reduced }) ∧
          marked.probes_unanswered = row.probes_unanswered ∧ marked.last_heard = row.last_heard ∧
          marked.outstanding_since = row.outstanding_since ∧ marked.tw_at_far = row.tw_at_far ∧
          marked.ack_delay_ms = row.ack_delay_ms ∧ marked.challenge = row.challenge ∧
          marked.tx_base_sum = row.tx_base_sum ∧ marked.tx_max_len = row.tx_max_len ∧
          marked.tos = row.tos ∧ marked.hop_limit = row.hop_limit ∧ marked.nagle = row.nagle ∧
          marked.has_rx_ack_window = row.has_rx_ack_window ∧
          marked.last_rx_ack_window = row.last_rx_ack_window ∧
          marked.ts_recent = row.ts_recent ∧ marked.last_ack_sent = row.last_ack_sent ∧
          marked.timers.ack = row.timers.ack ∧ marked.timers.time_wait = row.timers.time_wait ∧
          marked.timers.persist = row.timers.persist ∧ marked.ack_owed = row.ack_owed ∧
          marked.owes = true ∧ marked.keep_alive_from = rowI.keep_alive_from ∧
          marked.keep_alive_owed = rowI.keep_alive_owed := by
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;>
          exact ⟨rr.state, rr.send, rr.rtt_config, rr.settings, rr.reopen, rr.opened,
            rr.probe_answered, rr.idle, rr.keep_alive_ms, rr.user_timeout_ms, rr.now,
            rr.generation, rr.ends, rr.bound, rr.reset, rr.congestion, rr.cc, rr.agreed,
            rr.recv, rr.recv_cold, rr.send_buffer, rr.recv_buffer, rr.early, rr.sacked,
            rr.karn, rr.resend, hready.ecn_with_reduction, rr.probes_unanswered, rr.last_heard,
            rr.outstanding_since, rr.tw_at_far, rr.ack_delay_ms, rr.challenge, rr.tx_base_sum,
            rr.tx_max_len, rr.tos, rr.hop_limit, rr.nagle, rr.has_rx_ack_window,
            rr.last_rx_ack_window, rr.ts_recent, rr.last_ack_sent, rr.timers_ack,
            rr.timers_time_wait, rr.timers_persist, rr.ack_owed, rr.owes,
            rf.keep_alive_from, rf.keep_alive_owed⟩
      obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18,
        m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, m30, m31, m32, m33, m34, m35, m36,
        m37, m38, m39, m40, m41, m42, m43, m44, m45, m46, m47, m48, m49⟩ := hmarkedEq
      have mIsn : marked.isn = row.isn := by
        have hri := ready_isn hready
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact hri
      have mFh : marked.retrans.first_handoff = row.retrans.first_handoff := by
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;>
          exact congrArg (·.first_handoff) rr.retrans
      have hackRowRto : rowRto.timers.ack = row.timers.ack ∧ rowRto.ack_owed = row.ack_owed ∧
          rowRto.timers.persist = row.timers.persist := by
        rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
          exact ⟨m43, m46, m45⟩
      have hackFacts : (ackAt = seq.FAR ∨ ackAt = row.timers.ack) ∧
          (ack = true → row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR) ∧
          (row.ack_owed = true → ack = true) := by
        split at hack
        · rename_i hdueAck
          obtain ⟨rfl, rfl⟩ := hack
          refine ⟨Or.inl rfl, fun _ => Or.inr (fun hf => by
            rw [hackRowRto.1] at hdueAck; rw [hf] at hdueAck; exact Nat.lt_irrefl _ hdueAck.2),
            fun _ => rfl⟩
        · obtain ⟨rfl, rfl⟩ := hack
          exact ⟨Or.inr hackRowRto.1, fun h0 => Or.inl (hackRowRto.2.1 ▸ h0),
            fun h0 => hackRowRto.2.1.trans h0⟩
      rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> rw [hafter] <;>
        exact {
          state := m1, send := m2, rtt := rfl, rtt_config := m3, settings := m4, reopen := m5,
          opened := m6, probe_answered := m7, idle := m8, keep_alive_ms := m9,
          user_timeout_ms := m10, now := m11, generation := m12, ends := m13, bound := m14,
          reset := m15, congestion := m16, cc := m17, agreed := m18,
          send_cold := by rw [hmarkedSc, rr.send_cold]
          recv := m19, recv_cold := m20, send_buffer := m21, recv_buffer := m22, early := m23,
          sacked := m24, karn := m25, resend := m26, ecn := by simp [m27, m2], probes_unanswered := m28,
          last_heard := m29, outstanding_since := m30, tw_at_far := m31, ack_delay_ms := m32,
          challenge := m33, tx_base_sum := m34, tx_max_len := m35, tos := m36, hop_limit := m37,
          nagle := m38, has_rx_ack_window := m39, last_rx_ack_window := m40, ts_recent := m41,
          last_ack_sent := m42, timers_retransmit := rfl, timers_time_wait := m44, owes := m47,
          reports := rfl, retrans := rfl, cold_mask := rfl, keep_alive_from := m48,
          keep_alive_owed := m49, timers_ack_cases := hackFacts.1, ack_owed_imp := hackFacts.2.1,
          ack_owed_mono := hackFacts.2.2,
          timers_persist_cases := hpers.imp id (fun h0 => h0.trans hackRowRto.2.2),
          timers_wake_eq := hw, isn := mIsn, first_handoff := mFh }
    have hcold1 : ColdMaskSound row1 := by
      refine ⟨fun ht => ?_, fun hr => ?_⟩
      · rw [hwf.cold_mask]
        exact hcmMarked.1.1 (by
          unfold coldTx at ht ⊢
          rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> rw [hafter] at ht <;> exact ht)
      · rw [hwf.cold_mask]
        exact hcmMarked.1.2 (by
          unfold coldRx at hr ⊢
          rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> rw [hafter] at hr <;> exact hr)
    set nm := slotRecordId at_ row
    set p := endsToPair row.ends
    let na : Bool := @decide (RtoR1Due row now) (Classical.propDecidable _)
    let rep : Bool := na && !row.retrans.r1_advised &&
      (match row.settings.reports with | .On => true | .Off => false)
    let entriesB : List (Entry Msg) := waitingBackoffEntries row now
    have hentriesB : entriesB = rtoBackoffEntries now.val none false na rep := rfl
    let es : List (CallsEv Msg) := entriesB.map (closeEv nm p)
    have hci := hRel.clock_inv
    have hle : row.now.val ≤ now.val := by rw [← hnow]; exact hS.row_now_le
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hutMs, hidleOff, _, _, hF⟩ := hS.slot_wf
    obtain ⟨h1, hiss, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, _, _, _,
      b21, hus, houtS, hlastH, hchk, hcw, hfin, hrecvR, hps, inc, hlast, hm, hgen⟩ := hF hft
    obtain ⟨pre, hcs⟩ := List.getLast?_eq_some_iff.1 hlast
    have hnm : nm ∈ names (toHostLog l) := hm.in_names
    have hmem : inc ∈ cs nm := by rw [hcs]; simp
    have hok : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
      (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hmem
    have ⟨net, hnet, _, htr0⟩ := hok
    have hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ now.val := by
      rw [← hnow]; exact hci.host_time_le
    have htimes : ∀ ev ∈ inc.log, ∀ ta, ev.time = some ta → ta ≤ now.val :=
      TcpLayerTopTimersTickShared.ev_time_le_of_recReads (hR.1 nm hnm)
        (fun x hx ta hta => hhost_t _ (TcpLayerTopRecoverable.mem_subLog hx) ta hta) inc hmem
    obtain ⟨hrec, horig⟩ := hinputs at_ row hslot inc hlast
    have hpair : p = inc.pair := hm.pair_eq hft
    obtain ⟨hok', hno', hproto'⟩ := deferred_backoff_ok hm hft hntw hiss huna hdef
      hS.retrans_limits_wf hrec horig (hus.trans hle) (hps.imp id (fun h0 => h0.trans hle))
      hret hnoR2 hok htimes harmed
    let inc' : Inc Msg := Inc.appendOwn inc (entriesB.map Ev.entry)
    let cs' : Nat → List (Inc Msg) := TcpLayerTopTimersTickReads.csAppend cs nm pre inc (entriesB.map Ev.entry)
    have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' := by
      rw [toHostLog_append, toHostLog_closeEvs]
      refine TcpLayerTopTimersTickReads.hostReads_append_tick_reopens hR hnm hcs hpair entriesB
        hhost_t ?_ ?_ ?_ ?_ hok'
      · intro e he; rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl
      · intro e he; rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> trivial
      · intro t0 ht0; rcases mem_backoff ht0 with h0 | ⟨_, h0⟩ | h0 | h0 | h0 <;> cases h0
      · intro hend
        change ended inc'.proto = true at hend
        rw [hproto', hm.not_ended] at hend; cases hend
    have hcongClean := cong_clean_of_row hm hiss huna h8 htr0
    have hkeepFromLe : row.keep_alive_from.val ≤ row1.keep_alive_from.val := by
      rw [hwf.keep_alive_from]
      rcases hready.idle with rfl | ⟨_, r1, _, _, _, _, hr1, rfl, _⟩
      · exact le_refl _
      · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩
        · exact le_refl _
        · exact le_refl _
        · exact b21.trans hle
    have hkeepFromNow : row1.keep_alive_from.val ≤ now.val := by
      rw [hwf.keep_alive_from]
      rcases hready.idle with rfl | ⟨_, r1, _, _, _, _, hr1, rfl, _⟩
      · exact b21.trans hle
      · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩
        · exact b21.trans hle
        · exact b21.trans hle
        · exact le_refl _
    have hbounds : HasFourTuple row.state → RowBounds row := fun _ =>
      ⟨hiss, h3.trans h4, h6⟩
    have hmarkedRtt : marked.rtt = row.rtt := by
      by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact rr.rtt
    have hmarkedSend : marked.send = row.send := by
      by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact rr.send
    have hrm1 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) nm row1 inc' :=
      deferred_backoff_rmi hm hbounds hcongClean hft hntw hiss huna h5 hdef hle hpair
        hrec horig htr0 hno' hproto' hwf (by rw [hrtoVal, hmarkedRtt])
        (by rw [hssVal, hmarkedRtt, hmarkedSend]) hkeepFromLe
    have hup := slotUpdate_raise (laws := laws) (row1 := row1) hmut
    have hlive : row.state ≠ .Closed := ne_closed_of_ft hft
    have hE : ∀ e ∈ entriesB, TcpLayerTopTimersTickCloseLog.CloseEntry now.val e := by
      have hE0 : ∀ (na0 rep0 : Bool) (e : Entry Msg),
          e ∈ (rtoBackoffEntries now.val none false na0 rep0 : List (Entry Msg)) →
          TcpLayerTopTimersTickCloseLog.CloseEntry now.val e := by
        intro na0 rep0 e he
        rw [rtoBackoffEntries_eq] at he
        cases na0 <;> cases rep0 <;> simp [TcpLayerTopTimersTickRtoRmiLog.backoffRest] at he
        · subst he; simp [TcpLayerTopTimersTickCloseLog.CloseEntry]
        · rcases he with rfl | rfl <;> simp [TcpLayerTopTimersTickCloseLog.CloseEntry]
        · rcases he with rfl | rfl <;> simp [TcpLayerTopTimersTickCloseLog.CloseEntry]
        · rcases he with rfl | rfl | rfl <;> simp [TcpLayerTopTimersTickCloseLog.CloseEntry]
      intro e he; rw [hentriesB] at he; exact hE0 na rep e he
    obtain ⟨hhost, hxopen, hxtime, hsilent, htime, howed⟩ := closeEvs_frame (nm := nm) (p := p) hE
    have hpendReports : ∀ r0, r0 ∈ rowPendingReports row1 ↔
        r0 ∈ rowPendingReports row ∨ (rep = true ∧ r0 = .excessiveRetransmission) := by
      have hrepEq : rep = (if r1Hit then !row.retrans.r1_advised &&
          (match row.settings.reports with | .On => true | .Off => false) else false) := by
        dsimp only [rep, na]
        by_cases h1 : RtoR1Due row now
        · rw [decide_eq_true h1, ite_eq_left (hr1Iff.mpr h1)]; rfl
        · rw [decide_eq_false h1, ite_eq_right (fun h => h1 (hr1Iff.mp h))]; rfl
      intro r0
      rw [hrepEq]
      by_cases h1 : r1Hit
      · have hB : row1.reports = r1Reports row := by
          rw [hwf.reports]; simp only [marked, h1, ↓reduceIte]
          unfold r1Reports; rw [rr.retrans, rr.settings, rr.reports]
        simp only [h1, ↓reduceIte]
        have hEq : rowPendingReports row1 = rowPendingReports { row with reports := r1Reports row } := by
          unfold rowPendingReports; rw [hB]
        rw [hEq]; exact rowPendingReports_r1_mem row r0
      · have hB : row1.reports = row.reports := by
          rw [hwf.reports]; simp only [marked, h1, ↓reduceIte]; exact rr.reports
        simp only [h1, ↓reduceIte, Bool.false_eq_true, false_and, or_false]
        unfold rowPendingReports; rw [hB]
    have hprs : ∀ prs, pendingReports l = some prs → prs.Nodup →
        (∀ r, (nm, r) ∈ prs ↔ r ∈ rowPendingReports row) →
        ∃ prs', pendingReports (l ++ es) = some prs' ∧ prs'.Nodup ∧
          ∀ n r, (n, r) ∈ prs' ↔ ((n, r) ∈ prs ∧ n ≠ nm) ∨ (n = nm ∧ r ∈ rowPendingReports row1) := by
      have foldReports (na0 rep0 : Bool) (prs : List (Nat × Report)) :
          pendingReportsFrom prs
            ((rtoBackoffEntries now.val none false na0 rep0 : List (Entry Msg)).map (closeEv nm p)) =
          some (if rep0 then upsertReport prs nm .excessiveRetransmission else prs) := by
        cases na0 <;> cases rep0 <;> rfl
      have hpf : ∀ prs, pendingReportsFrom prs es =
          some (if rep then upsertReport prs nm .excessiveRetransmission else prs) := by
        intro prs; dsimp only [es]; rw [hentriesB]; exact foldReports na rep prs
      intro prs hprs0 hnd hmem0
      refine ⟨if rep then upsertReport prs nm .excessiveRetransmission else prs, ?_, ?_, ?_⟩
      · unfold pendingReports at hprs0 ⊢
        rw [pendingReportsFrom_append, hprs0, Option.bind_some, hpf]
      · cases hrep : rep
        · exact hnd
        · exact (TcpLayerTopTimersTickShared.upsertReport_r1_spec nm prs hnd).1
      · intro n r
        cases hrep : rep with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hn : n = nm
          · subst n
            simp only [hmem0, hpendReports, hrep, Bool.false_eq_true, false_and, or_false,
              ne_eq, not_true_eq_false, and_false, false_or, true_and]
          · simp only [hn, ne_eq, not_false_eq_true, and_true, false_and, or_false]
        | true =>
          simp only [↓reduceIte]
          rw [(TcpLayerTopTimersTickShared.upsertReport_r1_spec nm prs hnd).2]
          by_cases hn : n = nm
          · subst n
            constructor
            · rintro (heq | hmem')
              · obtain ⟨_, rfl⟩ := Prod.mk.inj heq
                exact Or.inr ⟨rfl, (hpendReports _).2 (Or.inr ⟨hrep, rfl⟩)⟩
              · exact Or.inr ⟨rfl, (hpendReports _).2 (Or.inl ((hmem0 r).1 hmem'))⟩
            · rintro (⟨_, hne⟩ | ⟨_, hr1⟩)
              · exact (hne rfl).elim
              · rcases (hpendReports r).1 hr1 with hold | ⟨_, rfl⟩
                · exact Or.inr ((hmem0 r).2 hold)
                · exact Or.inl rfl
          · constructor
            · rintro (heq | hmem')
              · exact (hn (Prod.mk.inj heq).1).elim
              · exact Or.inl ⟨hmem', hn⟩
            · rintro (⟨hmem', _⟩ | ⟨heq, _⟩)
              · exact Or.inr hmem'
              · exact (hn heq).elim
    obtain ⟨_, _, _, hp2, _⟩ := hRel.host_queue.pending_reports_match
    have hpend' : row1.reports.pending = true ↔ rowPendingReports row1 ≠ [] := by
      have hp0 := hp2 at_ row hslot
      by_cases h1 : r1Hit
      · have hB : row1.reports = r1Reports row := by
          rw [hwf.reports]; simp only [marked, h1, ↓reduceIte]
          unfold r1Reports; rw [rr.retrans, rr.settings, rr.reports]
        exact TcpLayerTopTimersTickReturnEvents.pending_r1 hB hp0
      · have hB : row1.reports = row.reports := by
          rw [hwf.reports]; simp only [marked, h1, ↓reduceIte]; exact rr.reports
        simpa only [rowPendingReports, hB] using hp0
    have hidleBounds :
        (row1.user_timeout_at ≠ seq.FAR → row1.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple row1.state ∧
          (row1.send.una.val < row1.send.max.val ∨
            (row1.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row1.probes_unanswered.val))) ∧
        (row1.timers.idle ≠ seq.FAR → IdleEligibleOrUserTimeoutActive row1 ∧
          ∃ t_arm, t_arm ≤ row1.now.val ∧ t_arm < row1.timers.idle.val) ∧
        row1.timers.idle.val = min row1.keep_alive_at.val row1.user_timeout_at.val ∧
        (row1.keep_alive_ms = seq.FAR → row1.keep_alive_owed = .No) ∧
        (row1.idle = .Off → row1.keep_alive_at = seq.FAR ∧ row1.user_timeout_at = seq.FAR ∧
          row1.keep_alive_owed = .No) ∧
        (row1.idle = .On → row1.keep_alive_at.val = keepAliveDeadline row1 ∧
          row1.user_timeout_at.val = userTimeoutDeadline row1) := by
      have hI : SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed at_ rowI :=
        TcpLayerTopTimersTickCalmIdle.slotInv_idle_kept
          (TcpLayerTopTimersTickCalmIdle.slotInv_owes_true
            (TcpLayerTopTimersTickNow.slotInv_now_bump hS hle (by show now.val ≤ s.clock.val; rw [hnow]))
            hft) hft rfl hready.idle
      have hkaOff1 : row1.keep_alive_ms = seq.FAR → row1.keep_alive_owed = .No := by
        intro hfar
        rw [hwf.keep_alive_owed]
        apply hI.idle_deadlines_exact.2.1
        obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle
        rw [hrI]; exact hwf.keep_alive_ms.symm.trans hfar
      rcases hidleCases with ⟨hoff, rfl⟩ | ⟨hon, ka, ut, idleT, wakeT, harm, rfl⟩
      · have hoffRow : row.idle = .Off := by
          have : marked.idle = row.idle := by
            by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact rr.idle
          exact this.symm.trans hoff
        have hoffI : rowI.idle = .Off := by
          obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle; rw [hrI]; exact hoffRow
        obtain ⟨hkaF, hutF, hkoN⟩ := hI.idle_deadlines_exact.2.2.1 hoffI
        have hidleF : rowI.timers.idle = seq.FAR := by
          apply UScalar.eq_of_val_eq
          rw [hI.idle_deadlines_exact.1, hkaF, hutF, Nat.min_self]
        have hkaEq : row1.keep_alive_at = seq.FAR := by
          rw [hafter]; change marked.keep_alive_at = seq.FAR
          have : marked.keep_alive_at = ready.keep_alive_at := by
            by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte]
          rw [this, rf.keep_alive_at]; exact hkaF
        have hutEq : row1.user_timeout_at = seq.FAR := by
          rw [hafter]; change marked.user_timeout_at = seq.FAR
          have : marked.user_timeout_at = ready.user_timeout_at := by
            by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte]
          rw [this, rf.user_timeout_at]; exact hutF
        have hidEq : row1.timers.idle = seq.FAR := by
          rw [hafter]; change marked.timers.idle = seq.FAR
          have : marked.timers.idle = ready.timers.idle := by
            by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte]
          rw [this, rf.timers_idle]; exact hidleF
        refine ⟨fun h => (h hutEq).elim, fun h => (h hidEq).elim,
          by rw [hidEq, hkaEq, hutEq, Nat.min_self], hkaOff1,
          fun _ => ⟨hkaEq, hutEq, by rw [hwf.keep_alive_owed]; exact hkoN⟩,
          fun h => by rw [hwf.idle, hoffRow] at h; cases h⟩
      · have honRow : row.idle = .On := by
          have : marked.idle = row.idle := by
            by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact rr.idle
          exact this.symm.trans hon
        let backed : conn.Conn Bf Rn := { marked with
          incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil marked.send (decide (marked.send.una = marked.send.iss)),
          incarnation.timers.retransmit := deadline, incarnation.rtt := rtt' }
        obtain ⟨ka', ut', idleT', wakeT', harm', hka', hut', hidle', _⟩ :=
          TcpLayerTopTimersTickRow.arm_idle_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            backed
            (fun _ => by
              change marked.send.iss.val ≤ marked.send.una.val
              have : marked.send = row.send := by
                by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact rr.send
              rw [this]; exact hiss)
        have heq := ok_inj (harm.symm.trans harm')
        have hkaEq : ka = ka' := congrArg (·.incarnation.keep_alive_at) heq
        have hutEq : ut = ut' := congrArg (·.incarnation.user_timeout_at) heq
        have hidEq : idleT = idleT' := congrArg (·.incarnation.timers.idle) heq
        have hkaSame : keepAliveDeadline row1 = keepAliveDeadline backed := by
          rw [hafter]; rfl
        have hutSame : userTimeoutDeadline row1 = userTimeoutDeadline backed := by
          rw [hafter]; rfl
        exact waiting_backoff_idle_bounds hft huna hS.slot_wf.2.2.2.2.2.2.2.2.2.2.1 hutMs hidleOff
          hkaOff1 hwf.state hwf.send hwf.idle hwf.keep_alive_ms hwf.user_timeout_ms
          hwf.now hkeepFromNow (by rw [hwf.last_heard]; exact hlastH.trans hle)
          (by rw [hwf.rtt]; exact hrtoLo) honRow
          (by rw [hkaSame, hafter, hkaEq]; exact hka')
          (by rw [hutSame, hafter, hutEq]; exact hut')
          (by rw [hafter, hidEq, hkaEq, hutEq]; exact hidle')
    have hisn1 : row1.isn = row.isn := by
      have hI : ready.incarnation.isn = row.incarnation.isn := by
        obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle
        rcases hready.fields_eq with h0 | ⟨_, _, h0, _⟩ <;> rw [h0, hrI]
      have hM : marked.incarnation.isn = ready.incarnation.isn := by
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte]
      rw [hafter]
      rcases hidleCases with ⟨_, h0⟩ | ⟨_, _, _, _, _, _, h0⟩ <;> rw [h0] <;> exact hM.trans hI
    have hslot1 : SlotInv laws config key cs' (l ++ es) s.clock
        (row1.reports.pending || s.reports_owed)
        (row1.retrans.negative_advice_owed || s.advice_owed) at_ row1 := by
      have hid : slotRecordId at_ row1 = nm := by
        dsimp only [nm]; unfold slotRecordId tcpNameId; rw [hwf.generation]
      have hlast' : (cs' (slotRecordId at_ row1)).getLast? = some inc' := by
        rw [hid]; simp [cs', TcpLayerTopTimersTickReads.csAppend,
          TcpLayerTopTimersTickReads.extendMany, inc', Inc.appendOwn]
      have hact0 : ActiveAt laws cs l at_ row inc := ⟨hlive, hlast, hm⟩
      have hcur : ∀ c, ActiveAt laws cs' (l ++ es) at_ row1 c → c = inc' := fun c hc => by
        have := hc.2.1; rw [hlast'] at this; exact (Option.some.inj this).symm
      have hrm1' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row1) row1 inc' := by
        rw [hid]; exact hrm1
      have hrtoFloor : row1.timers.retransmit ≠ seq.FAR → ∃ t_arm, t_arm ≤ row1.now.val ∧
          min (t_arm + max 1000 row1.rtt.rto.val) seq.FAR.val ≤ row1.timers.retransmit.val := by
        intro _
        refine ⟨now.val, by rw [hwf.now], ?_⟩
        rw [hwf.rtt, Nat.max_eq_right hrtoLo, hwf.timers_retransmit, hdeadVal]
      have hpersFloor : row1.timers.persist ≠ seq.FAR → ∃ t_arm, t_arm ≤ row1.now.val ∧
          min (t_arm + 1) seq.FAR.val ≤ row1.timers.persist.val := by
        intro hne
        rcases hwf.timers_persist_cases with hfar | hsame
        · exact (hne hfar).elim
        · obtain ⟨t0, ht0, hb0⟩ := hS.persist_floor inc hact0 (fun h0 => hne (hsame.trans h0))
          exact ⟨t0, by rw [hwf.now]; exact ht0.trans hle, hsame ▸ hb0⟩
      have hpersAtUna : PersistWake s.clock row1 := by
        intro hne
        rcases hwf.timers_persist_cases with hfar | hsame
        · exact (hne hfar).elim
        · rcases hS.persist_at_una inc hact0 (fun h0 => hne (hsame.trans h0)) with hnu | ⟨hst, hbd⟩
          · exact Or.inl (by rw [hwf.send]; exact hnu)
          · exact Or.inr ⟨by rw [hwf.agreed]; exact hst, by rw [hsame]; exact hbd⟩
      have howed : RowReadyOrDeferred row1 := Or.inl hwf.owes
      have hr2SynEq : row1.retrans.r2_syn_ms = row.retrans.r2_syn_ms := by
        rw [hwf.retrans]
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact congrArg (·.r2_syn_ms) rr.retrans
      have hunaSinceEq : row1.retrans.una_since = row.retrans.una_since := by
        rw [hwf.retrans]
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact congrArg (·.una_since) rr.retrans
      have hprobeSinceEq : row1.retrans.probe_since = row.retrans.probe_since := by
        rw [hwf.retrans]
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact congrArg (·.probe_since) rr.retrans
      have hcloseRepEq : row1.reports.close = row.reports.close := by
        rw [hwf.reports]
        dsimp only [marked]
        by_cases h1 : r1Hit
        · simp only [h1, ↓reduceIte]
          exact (TcpLayerTopTimersTickReturnRows.r1Reports_close ready).trans
            (congrArg (·.close) rr.reports)
        · simp only [h1, ↓reduceIte]; exact congrArg (·.close) rr.reports
      refine {
        row_now_le := by rw [hwf.now, hnow]
        row_ecn_hold_clock := fun _ _ hold _ => by rw [hwf.ecn] at hold; cases hold
        reports_owed_sound := fun h0 => (Bool.or_eq_false_iff.1 h0).1
        advice_owed_sound := fun h0 => (Bool.or_eq_false_iff.1 h0).1
        cold_mask_sound := hcold1
        live_no_reset := by simpa only [hwf.state, hwf.reset] using hS.live_no_reset
        live_no_close_report := by simpa only [hwf.state, hcloseRepEq] using hS.live_no_close_report
        est_fin_none := by simpa only [hwf.state, hwf.send] using hS.est_fin_none
        est_recv_fin := by simpa only [hwf.state, hwf.recv] using hS.est_recv_fin
        rx_shift_eq := by simpa only [hwf.recv_buffer] using hS.rx_shift_eq
        retrans_limits_wf := by simpa only [hr2SynEq] using hS.retrans_limits_wf
        syn_una_iss_sync := by simpa only [hwf.state, hwf.send] using hS.syn_una_iss_sync
        ts_offset_sync := by simpa only [hwf.state, hwf.ends, hwf.send_cold] using hS.ts_offset_sync
        receive_shift_sync := by simpa only [hwf.state, hwf.agreed] using hS.receive_shift_sync
        pre_sync_clean := by
          simpa only [hwf.state, hwf.send, hwf.recv, hwf.recv_buffer, hwf.send_buffer, hwf.early,
            hwf.agreed] using hS.pre_sync_clean
        send_max_le_buf := by
          simpa only [hwf.state, hwf.send, textStart, hwf.send_buffer] using hS.send_max_le_buf
        slot_wf := by
          obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, _, _, _⟩ := hS.slot_wf
          refine ⟨by simpa only [hwf.recv_buffer] using r1,
            by simpa only [hwf.send_buffer] using r2,
            by simpa only [hwf.recv_buffer] using r3,
            by simpa only [hwf.send_buffer] using r4,
            by simpa only [hwf.early] using r5,
            by simpa only [hwf.sacked] using r6,
            by simpa only [TcpLayerSackInv.SackBoardInv, hwf.send, hwf.sacked] using r7,
            by simpa only [hwf.recv, hwf.recv_buffer, hwf.early] using r8,
            by simpa only [hwf.ack_delay_ms] using r9,
            by simpa only [hwf.settings, hwf.challenge] using r10,
            by simpa only [hwf.keep_alive_ms] using r11,
            by simpa only [hwf.user_timeout_ms] using r12,
            by simpa only [hwf.idle, hwf.keep_alive_ms, hwf.user_timeout_ms] using r13,
            fun hc => absurd (hwf.state.symm.trans hc) hlive,
            fun hl => absurd (hwf.state.symm.trans hl) (ne_listen_of_ft hft),
            fun _ => by
              simp only [hwf.send, hwf.rtt, hwf.rtt_config, hwf.now, hwf.ends, hwf.congestion,
                hwf.cc, hwf.agreed, hwf.send_cold, hwf.recv, hwf.recv_cold, hwf.send_buffer,
                hwf.recv_buffer, hwf.last_heard, hwf.outstanding_since, hunaSinceEq, hprobeSinceEq]
              refine ⟨h1, hiss, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
                hrttBnd, hrtoLo, hrtoHi, hkeepFromNow, hus.trans hle, houtS.trans hle,
                hlastH.trans hle,
                by simpa only [TxChecksumAndMtuOk, hwf.ends, hwf.tx_base_sum, hwf.tx_max_len] using hchk,
                hcw, by simpa only [textStart, hwf.send, hwf.send_buffer] using hfin,
                hrecvR, hps.imp id (fun h0 => h0.trans hle), inc', hlast', hrm1',
                by rw [hwf.generation]; exact hgen⟩⟩
        reopen_saved_sync := fun inc0 ha htw' => by
          obtain rfl := hcur inc0 ha
          rw [hwf.reopen] at htw'
          obtain ⟨b1, b2, sv, pre0, prev, hs, hc, hb, hbSeat⟩ := hS.reopen_saved_sync inc hact0 htw'
          have hpre : pre = pre0 ++ [prev] := List.append_inj_left' (by rw [← hcs, hc]; simp) rfl
          refine ⟨hwf.state.trans b1, b2, sv, pre0, prev, by rw [hwf.reopen]; exact hs,
            by rw [hid]; simp [cs', TcpLayerTopTimersTickReads.csAppend,
              TcpLayerTopTimersTickReads.extendMany, inc', Inc.appendOwn, hpre], ?_, TcpLayerTopInv.ReopenSeatIss.of_eqs hbSeat hwf.send hwf.reopen hisn1⟩
          rw [hwf.settings, hwf.reopen, hwf.ends, hwf.recv_buffer, hwf.now]
          exact TcpLayerTopTimersTickSlot.reopenBody_now_mono
            (reopenBody_backoff now.val none false na rep hb) hle
        rto_floor := fun _ _ hne => hrtoFloor hne
        persist_floor := fun _ _ hne => hpersFloor hne
        persist_at_una := fun _ _ => hpersAtUna
        time_wait_exact := fun _ _ htw' => absurd (hwf.state.symm.trans htw') hntw
        time_wait_only := fun _ => by
          change row1.timers.time_wait = seq.FAR ∧ row1.tw_at_far = false
          rw [hwf.timers_time_wait, hwf.tw_at_far]; exact hS.time_wait_only hntw
        user_timeout_valid := hidleBounds.1
        idle_positive_and_eligible := hidleBounds.2.1
        idle_deadlines_exact := hidleBounds.2.2
        rtt_min_floor := by simpa only [hwf.rtt_config] using hS.rtt_min_floor
        timers_wake_eq := hwf.timers_wake_eq
        owed_conn_replies := fun _ _ _ => howed
        active_open_syn_due := fun _ _ _ _ => Or.inl howed
        ack_deadline_armed := fun inc0 idx rx ha hrx hneed hnoAck => by
          obtain rfl := hcur inc0 ha
          rw [hproto'] at hrx hneed hnoAck
          obtain ⟨c1, c2, c3, hd⟩ := hS.ack_deadline_armed inc idx rx hact0 hrx hneed hnoAck
          refine ⟨by rw [hwf.state]; exact c1, by rw [hwf.state]; exact c2,
            by rw [hwf.state]; exact c3, ?_⟩
          rcases hd with ⟨ho, _⟩ | ⟨ho, _, _⟩ | ⟨hfinA, hdeadA⟩
          · exact Or.inl ⟨hwf.ack_owed_mono ho, hwf.owes⟩
          · exact Or.inl ⟨hwf.ack_owed_mono ho, hwf.owes⟩
          · rcases hwf.timers_ack_cases with hfar | hsame
            · have hackTrue : row1.ack_owed = true := by
                split at hack
                · rw [hafter]; exact hack.1
                · exfalso
                  have h1 : row1.timers.ack = row.timers.ack := by
                    rw [hafter]; exact hack.2.trans (by
                      rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
                        (by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact rr.timers_ack))
                  exact hfinA (h1.symm.trans hfar)
              exact Or.inl ⟨hackTrue, hwf.owes⟩
            · exact Or.inr (Or.inr ⟨hsame.symm ▸ hfinA, hsame.symm ▸ hdeadA⟩)
        unacked_rto_armed := fun inc0 t0 ha heo => by
          obtain rfl := hcur inc0 ha
          rw [hproto'] at heo
          change earliestOutstanding inc.agreed inc.proto = some t0 at heo
          have := TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm hft hiss huna
          rw [this] at heo; cases heo
        unacked_retransmit_armed := fun _ _ hlt => by
          rw [hwf.send, huna] at hlt
          exact absurd hlt (Nat.lt_irrefl _)
        zwp_armed := fun _ _ _ _ _ => ⟨fun _ => Or.inl howed, fun _ => Or.inl howed⟩
        fin_queued_progress := fun _ _ _ => Or.inl howed
        fin_queued_ready := fun _ _ _ _ _ => howed
        unsent_progress := fun _ _ _ _ _ _ => Or.inl howed
        pending_reset_tracked := fun _ => hwf.owes
        pending_report_pullable := fun inc0 ha hnot => by
          obtain rfl := hcur inc0 ha
          exact (hnot hno').elim }
    let installed : Tcp M Bf Rn Rw Ow := raiseFlags row1 { s with rows := back (some row1) }
    have hatNow := TcpLayerTopTimersTickShared.at_of_time_list (tcpHostForm config.receive_bytes key) htime
    have hownEs : ∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e :=
      fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩
    have hstep : TcpLayerTopFrameHost.SlotStep mem laws s installed cs cs' l es s.clock.val
        at_ row row1 pre inc inc' :=
      { slot := hslot, at_row := hup.at_row, count := hup.count, other := hup.other,
        generation_eq := hwf.generation,
        cs_nm := hcs,
        cs'_nm := by
          simp only [cs', TcpLayerTopTimersTickReads.csAppend,
            TcpLayerTopTimersTickReads.extendMany, nm, ↓reduceIte, inc', Inc.appendOwn]
        cs'_other := fun n hn => by simp only [cs', TcpLayerTopTimersTickReads.csAppend, nm]; exact ite_eq_right hn
        start_eq := rfl, pair_eq := rfl, carried_eq := rfl, agreed_eq := rfl,
        match0 := hm,
        quiet := fun tagged found => by
          rw [hhost, List.mem_map] at found
          obtain ⟨x, hx, rfl⟩ := found
          exact ⟨x, rfl, hxopen x hx, by rw [hnow]; exact hxtime x hx⟩
        clk_le := by rw [hup.clock]
        reports_owed := raiseFlags_ro }
    have hretr : row1.retrans.una_since = row.retrans.una_since ∧
        row1.retrans.first_handoff = row.retrans.first_handoff ∧
        row1.retrans.probe_seen = row.retrans.probe_seen ∧
        row1.retrans.probe_since = row.retrans.probe_since ∧
        row1.retrans.retransmissions = rtoExpiryCount row := by
      have hexp : rtoExpiryCount ready = rtoExpiryCount row := by
        unfold rtoExpiryCount
        simp only [rr.send, rr.retrans, rr.probe_answered]
      rw [hwf.retrans]
      by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;>
        exact ⟨congrArg (·.una_since) rr.retrans, congrArg (·.first_handoff) rr.retrans,
          congrArg (·.probe_seen) rr.retrans, congrArg (·.probe_since) rr.retrans, hexp⟩
    have hest : (RttProofs.tcp row1.rtt).estimate = (RttProofs.tcp row.rtt).estimate := by
      rw [hafter, ← rr.rtt]
      change (RttProofs.tcp rowRto.rtt).estimate = (RttProofs.tcp ready.rtt).estimate
      exact TcpLayerTopTimersTickRto.retransmit_timeout_backoff_estimate _ _ _ _ ready rowRto now
        p2 p3 p4 p5 p6 p7 p8 p9 hnoR2Ready hrto
    have hls : row1.incarnation.last_send = row.incarnation.last_send := by
      have hI : ready.incarnation.last_send = row.incarnation.last_send := by
        obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle
        rcases hready.fields_eq with h0 | ⟨_, _, h0, _⟩ <;> rw [h0, hrI]
      have hM : marked.incarnation.last_send = ready.incarnation.last_send := by
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte]
      rw [hafter]
      rcases hidleCases with ⟨_, h0⟩ | ⟨_, _, _, _, _, _, h0⟩ <;> rw [h0] <;> exact hM.trans hI
    have hkeep : RecordsInv laws s cs → RecordsInv laws installed cs' := fun hold =>
      TcpLayerTopRowsInvPlus.recordsInv_after hstep hold
        (deferred_backoff_rowRecords (na := na) (rep := rep) ((hold at_ row hslot).last inc hlast)
          hm hft hntw hiss huna
          (fun h1 h2 => TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
            (by simpa [TcpLayerTopRowReads.syncedStates] using
              TcpLayerTopRowReads.mem_syncedStates_of_four hft hntw h2 h1) hlast hm)
          hdef horig htr0 hS.slot_wf.2.2.2.2.2.2.1 hwf hle hretr.1 hretr.2.1
          hretr.2.2.1 hretr.2.2.2.1 hretr.2.2.2.2 hest hls hisn1 harmed)
        (ReopenKept.of_same hwf.state hwf.reopen (by rw [hwf.now]; exact hle))
    have framed := TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log
      (recordsFit := fun records =>
        (TcpTopRel mem laws config key installed (l ++ es) h →
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) records →
        RowsInv mem laws config key installed records (l ++ es) →
        OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val) ∧ records = cs')
      hRel hslot hup raiseFlags_ro raiseFlags_ao
      hwf.generation hwf.ends hwf.bound hwf.reset hlive (Or.inl hwf.state)
      (fun _ hb => ⟨hlive, by
        have hbit : (row1.cold_mask.val &&& conn.COLD_DEFERRED.val) =
            (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
          rw [hwf.cold_mask]; exact hcmMarked.2
        rwa [← hbit]⟩)
      hhost (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close_of_close hE) hxopen
      (by rw [hnow]; exact hxtime) hsilent (by rw [hnow]; exact htime) howed hprs hpend'
      hR hRows oldNotBefore oldDue (by
        intro _
        refine ⟨cs', inc', hR',
          (fun n hn => by simp only [cs', TcpLayerTopTimersTickReads.csAppend, nm]; exact ite_eq_right hn),
          (fun c hc => ?_),
          hRows.reopen_no_syn_data nm hnm inc hmem,
          (fun hns => by
            have he := ended_of_nextStart_listen inc'.toConn hns
            change ended inc'.proto = true at he; rw [hproto', hm.not_ended] at he; cases he),
          (by rw [hproto']; exact hRows.all_syns_ws nm hnm inc hmem),
          (by rw [hup.clock]; exact hslot1),
          (fun hc => absurd (hwf.state.symm.trans hc) hlive),
          (fun _ => hrm1),
          ⟨fun post postReads postRows => by
            have htimed := onTime_backoff_of_step (reduced := false) hRel hR hRows post postReads
              postRows hstep hup.clock hlive hwf.state hproto'
              (by simpa only [hnow] using hatNow) hownEs (fun e he t0 fb => by
                obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
                rcases hE e0 he0 with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> intro h0 <;> cases h0)
            simpa only [hnow] using htimed.2.2, rfl⟩⟩
        · simp only [cs', TcpLayerTopTimersTickReads.csAppend, nm, ↓reduceIte, List.mem_append,
            List.mem_singleton] at hc
          rcases hc with hc | rfl
          · left; rw [hcs, List.dropLast_concat]; exact hc
          · right; rfl)
    obtain ⟨hRelPost, csPost, hRPost, hRowsPost, hnbPost, hduePost, hotherPost, hfit⟩ := framed
    have hTR : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
      unfold TickRun; rw [ite_eq_left (Or.inl hwake), output_tick_bumped]; exact hrun
    have hout := tick_row_out_of_due hslot hmut (Or.inl hwake) hTR (Or.inl hwf.state)
      ⟨es, hRelPost, hatNow, hownEs⟩ htick
    have hbtl : backToListen row.state row1.state = false := by
      rw [hwf.state, backToListen_same]
    rw [tick_row_for_take_spec mem s at_ now row row1 back hmut hTR, hbtl] at htick
    simp only [Bool.false_eq_true, ↓reduceIte] at htick
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj htick)
    obtain ⟨hfitT, rfl⟩ := hfit
    exact ⟨hout, es, hRelPost, hatNow, hownEs, _, hRPost, hRowsPost, hnbPost, hduePost,
      hotherPost, hfitT hRelPost hRPost hRowsPost, fun hold => hkeep hold⟩
  · exact (hne hunaReady).elim

/-- Unified dispatcher over the 4 branches of `retransmit_timeout` on a waiting deferred
first handoff (shared by `unheld` and `heldExpiry`). -/
private theorem deferred_ready_receipt
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI ready rowRto row1 : conn.Conn Bf Rn}
    {now : U64} {closed : Bool} {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l) (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now) (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hft : HasFourTuple row.state) (hntw : row.state ≠ .TimeWait)
    (huna : row.send.una = row.send.max) (hdef : row.retrans.first_handoff = .Deferred)
    (hwake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (hret : row.timers.retransmit.val ≤ now.val)
    (hretFar : row.timers.retransmit.val < seq.FAR.val)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1)
    (hready : DeferredReady row rowI ready now)
    (hrto : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst ready now = ok rowRto)
    {ack : Bool} {ackAt persist wake : U64}
    (hack : if rowRto.timers.ack.val ≤ now.val ∧ rowRto.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack)
    (hpers : persist = seq.FAR ∨ persist = rowRto.timers.persist)
    (hw : wake.val = min rowRto.timers.retransmit.val
      (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))))
    (hafter : row1 = { rowRto with
      incarnation.ack_owed := ack,
      incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } })
    (hinputs : DeferredHostInputs mem s cs)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
    TickRowRecordsKeep laws config key s s' cs l h at_ row now ∧
    (RtoR2Hit row now → DeferredR2Installed mem s' at_ row now closed) := by
  by_cases hr2 : RtoR2Hit row now
  · have keeps : TickRowOut mem laws config key s l h at_ row now closed s' ∧
        TickRowRecordsKeep laws config key s s' cs l h at_ row now ∧
        DeferredR2Installed mem s' at_ row now closed := by
      by_cases hsr : row.state = .SynReceived
      · by_cases htw : row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true
        · exact deferred_return_tw_branch hRel hR hRows oldNotBefore oldDue hnow hslot hmut hsr
            htw.1 htw.2 huna hdef hwake hret hretFar hrun hready hrto hack hpers hw hafter hr2 hinputs
            htick
        · by_cases hpass : row.opened = conn.Opened.Passive
          · exact deferred_return_listen_branch hRel hR hRows oldNotBefore oldDue hnow hslot hmut
              hsr hpass htw huna hdef hwake hret hretFar hrun hready hrto hack hpers hw hafter hr2
              hinputs htick
          · exact deferred_r2_abort_branch hRel hR hRows oldNotBefore oldDue hnow hslot hmut hft hntw
              huna hdef hwake hret hretFar hrun hready hrto hack hpers hw hafter hr2
              (fun ⟨_, h0⟩ => h0.elim htw hpass) hinputs htick
      · exact deferred_r2_abort_branch hRel hR hRows oldNotBefore oldDue hnow hslot hmut hft hntw
          huna hdef hwake hret hretFar hrun hready hrto hack hpers hw hafter hr2
          (fun ⟨h0, _⟩ => hsr h0) hinputs htick
    exact ⟨keeps.1, keeps.2.1, fun _ => keeps.2.2⟩
  · have keeps := deferred_backoff_branch hRel hR hRows oldNotBefore oldDue hnow hslot hmut hft hntw
      huna hdef hwake hret hretFar hrun hready hrto hack hpers hw hafter hr2 hinputs htick
    exact ⟨keeps.1, keeps.2, fun reached => (hr2 reached).elim⟩

end UnifiedBranches

/-! ## Section 4: Exported `unheld`, `heldExpiry`, and `TickDeferredReceipt` constructors -/

section ExportedReceipts

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Waiting deferred unheld receipt (`TickDeferredDue`).**
Closes the `unheld` branch of `TickDeferredReceipt` for any row satisfying `RowRecovery`
and `DeferredOriginFacts` across all four `retransmit_timeout` outcomes (return to `TIME-WAIT`,
return to `LISTEN`, R2 abort close, and `backoff_waiting_first`). -/
theorem tick_deferred_unheld_receipt_with_r2
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r) (guard : TickDeferredDue r s.clock)
    (inputs : DeferredHostInputs mem s cs)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s')) :
    TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    TickRowRecordsKeep laws config key s s' cs l h i r s.clock ∧
    (RtoR2Hit r s.clock → DeferredR2Installed mem s' i r s.clock closed) ∧
    r.retrans.first_handoff = .Deferred := by
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore present
  have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv (Or.inl guard.2.1)
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
  have mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some r, back) := by
    obtain ⟨_, _, _, slotRead⟩ := present
    rw [read] at slotRead; rw [readMut, ok_inj slotRead]
  obtain ⟨row1, run⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    s.clock inv four
  obtain ⟨hft, hntw, huna, rowI, ready, rowRto, ack, ackAt, persist, wake,
    hready, hrto, hack, hpers, hw, hafter⟩ :=
    tick_deferred_unheld_shape inv rfl guard run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hF⟩ := inv.slot_wf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, _, _⟩ := hF hft
  obtain ⟨_, horig⟩ := inputs i r present inc hlast
  have hretNeFar : r.timers.retransmit ≠ seq.FAR := fun h0 => by
    have hlt := guard.2.2.2.1.2
    rw [h0] at hlt; exact Nat.lt_irrefl _ hlt
  have hdef : r.retrans.first_handoff = .Deferred :=
    horig.unheld_deferred hft huna hretNeFar guard.2.2.2.2.2
  obtain ⟨out, keep, installed⟩ :=
    deferred_ready_receipt rel reads rows notBefore dueBefore rfl present mutable hft hntw
      huna hdef guard.2.1 guard.2.2.2.1.1 guard.2.2.2.1.2 run hready hrto hack hpers hw hafter
      inputs tick
  exact ⟨out, keep, installed, hdef⟩

theorem tick_deferred_unheld_receipt
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r) (guard : TickDeferredDue r s.clock)
    (inputs : DeferredHostInputs mem s cs)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s')) :
    TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    TickRowRecordsKeep laws config key s s' cs l h i r s.clock := by
  obtain ⟨out, keep, _⟩ :=
    tick_deferred_unheld_receipt_with_r2 rel reads rows notBefore dueBefore present guard inputs tick
  exact ⟨out, keep⟩

/-- **Waiting deferred ECN-hold-release expiry receipt (`TickHeldDeferred ∧ DeferredDeadlineDue`).**
Closes the `heldExpiry` branch of `TickDeferredReceipt` for any row satisfying `RowRecovery`
and `DeferredOriginFacts` across all four `retransmit_timeout` outcomes. -/
theorem tick_deferred_heldExpiry_receipt_with_r2
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r) (guard : TickHeldDeferred r s.clock ∧ DeferredDeadlineDue r s.clock)
    (inputs : DeferredHostInputs mem s cs)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s')) :
    TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    TickRowRecordsKeep laws config key s s' cs l h i r s.clock ∧
    (RtoR2Hit r s.clock → DeferredR2Installed mem s' i r s.clock closed) := by
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore present
  have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv (Or.inl guard.1.1.2.1)
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
  have mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some r, back) := by
    obtain ⟨_, _, _, slotRead⟩ := present
    rw [read] at slotRead; rw [readMut, ok_inj slotRead]
  obtain ⟨row1, run⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    s.clock inv four
  obtain ⟨hft, hntw, huna, rowI, ready, rowRto, ack, ackAt, persist, wake,
    hready, hrto, hack, hpers, hw, hafter⟩ :=
    tick_deferred_heldExpiry_shape inv rfl guard run
  exact deferred_ready_receipt rel reads rows notBefore dueBefore rfl present mutable hft hntw
    huna guard.1.2 guard.1.1.2.1 guard.1.1.2.2.2.1.1 guard.1.1.2.2.2.1.2 run hready hrto hack hpers
    hw hafter inputs tick

theorem tick_deferred_heldExpiry_receipt
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r) (guard : TickHeldDeferred r s.clock ∧ DeferredDeadlineDue r s.clock)
    (inputs : DeferredHostInputs mem s cs)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s')) :
    TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    TickRowRecordsKeep laws config key s s' cs l h i r s.clock := by
  obtain ⟨out, keep, _⟩ :=
    tick_deferred_heldExpiry_receipt_with_r2 rel reads rows notBefore dueBefore present guard inputs tick
  exact ⟨out, keep⟩

/-- Assembles `TickDeferredReceipt` from per-host deferred-origin inputs (`RowRecovery` +
`DeferredOriginFacts`) and the `heldFuture` pacing-release branch. -/
theorem tickDeferredReceipt_of_inputs
    (inputs : ∀ (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
      (h : List LayerEv),
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      DeferredHostInputs mem s cs)
    (heldFuture : SelectedTickReceipt laws config key
      (fun row now => TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now)
      (some fun es => ∀ nm pair t, closeEv nm pair (.timerExpired t) ∉ es)) :
    TickDeferredReceipt laws config key where
  unheld s _s' cs l h _i _r _closed rel reads rows nb due present guard tick :=
    let r := tick_deferred_unheld_receipt rel reads rows nb due present guard
      (inputs s cs l h rel reads rows nb due) tick
    ⟨r.1, r.2.records⟩
  heldFuture := heldFuture
  heldExpiry s _s' cs l h _i _r _closed rel reads rows nb due present guard tick :=
    let r := tick_deferred_heldExpiry_receipt rel reads rows nb due present guard
      (inputs s cs l h rel reads rows nb due) tick
    ⟨r.1, r.2.records⟩

end ExportedReceipts

#print axioms synAcked_false_iff_una_eq_iss
#print axioms zeroWindowRegime_iff_window_zero
#print axioms probeTransmissions_zero_of_earliest_none
#print axioms deferred_rtoStallSince_and_count
#print axioms deferred_thresholds_of_row
#print axioms rtoStallSince_snoc_timer_of_deferred
#print axioms deferred_r2_iff
#print axioms deferred_r2_cond_snoc_metadata
#print axioms deferred_r2_prefix_and_close_rfc
#print axioms deferred_r2_close_cond
#print axioms deferred_r2ToListen_cond
#print axioms deferred_r1_of_r2
#print axioms deferred_backoff_ok
#print axioms deferred_rto_sync_backoff
#print axioms tick_deferred_unheld_shape
#print axioms tick_deferred_heldExpiry_shape
#print axioms synRecv_deferred_retry_waiting_fields
#print axioms tick_deferred_unheld_receipt
#print axioms tick_deferred_heldExpiry_receipt
#print axioms tickDeferredReceipt_of_inputs

end TcpLayerTopTimersTickDeferredReceipt
