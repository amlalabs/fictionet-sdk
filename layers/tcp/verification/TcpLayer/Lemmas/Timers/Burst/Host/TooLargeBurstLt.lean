import TcpLayer.Lemmas.Timers.Burst.UnsentChosenRetryBurstLt
import TcpLayer.Lemmas.Timers.Burst.Host.SegmentLimitFrame
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Effect.Tcp.TooLargeChosen
import TcpLayer.Lemmas.Flight.SentTrace
import TcpLayer.Lemmas.Flight.RetryFields
import TcpLayer.Lemmas.Flight.FinHistory
import TcpLayer.Inv.TopInv.RowDefs.PlanningFlightWf

/-! # A size refusal on a selected row lowers the retry burst

`Layer::unsent` with `SendRefusal::TooLarge(limit)` runs `too_large_chosen`
(`Limit::Segment(limit)`). On the selected row the limit is written first
(`limit_segment`, `segment_limit_written`). When that lowers the row's send
MSS, the segment is chosen again at the new size: the row's MSS budget falls
(or the clock moves on), and nothing else the burst reads changes. When it
does not, the refusal is taken as `unsent_chosen` takes it, on the row with
the limit written: the row reads as it was for every count of the burst.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerTopInv
open TcpLayerStepClock (effNow effNow_val stepped stepped_eq step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerTopTimersBurst

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- Replacing one row by one that every count of the retry burst reads alike
keeps the retry burst. -/
theorem retryBurst_row_same {s s' : Tcp M Bf Rn Rw Ow} {n i : Usize} {old new : conn.Conn Bf Rn}
    (clock : s'.clock = s.clock) (deferred : L5 s' = L5 s) (owed : s'.owed_len = s.owed_len)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (newCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n)
    (bound : i.val < n.val)
    (oldRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some old))
    (newRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i = ok (some new))
    (other : ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (probe : probeAnsBit new = probeAnsBit old)
    (ticking : ∀ clk, tickingCount clk new = tickingCount clk old)
    (reset : resetBit new = resetBit old)
    (progress : rowSendProgress new = rowSendProgress old)
    (mss : rowMssBudget new = rowMssBudget old)
    (flight : new.flight = old.flight) :
    retryBurst mem s' = retryBurst mem s := by
  have otherBack : ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j :=
    fun j hj => (other j hj).symm
  have forward : rowBurstLe s.clock old new :=
    Or.inr ⟨probe, Or.inr ⟨ticking _, Or.inr ⟨reset, le_of_eq progress⟩⟩⟩
  have backward : rowBurstLe s'.clock new old :=
    Or.inr ⟨probe.symm, Or.inr ⟨(ticking _).symm, Or.inr ⟨reset.symm, le_of_eq progress.symm⟩⟩⟩
  have le1 := burst_le_of_row_update mem clock (le_of_eq deferred) (le_of_eq (congrArg UScalar.val owed))
    counted newCount bound oldRead newRead other forward
  have le2 := burst_le_of_row_update mem clock.symm (le_of_eq deferred.symm)
    (le_of_eq (congrArg UScalar.val owed.symm)) newCount counted bound newRead oldRead otherBack backward
  have burstEq : burst mem s' = burst mem s := le_antisymm le1 le2
  have mssEq := mssBudget_update mem counted newCount bound oldRead newRead other
  have repairEq := sumRows_update mem s.rows s'.rows
    (fun row => TcpLayerFlight.flightRetryWork row.flight) n i old new counted newCount bound
    oldRead newRead other
  simp only [flight] at repairEq
  unfold retryBurst repairBudget
  rw [burstEq, show mssBudget mem s' = mssBudget mem s by rw [mss] at mssEq; omega]
  omega

end TcpLayerTopTimersBurst

namespace TcpLayerTopTimersBurstHost

open TcpLayerTopTimersBurst TcpLayerTopTimersBurstSent

variable {M Bf Rn Rw Ow : Type}

/-- A size refusal (`TooLarge`) on the selected row lowers the retry burst. `ready` and
`hsent` are what the caller knows of the selected row and of `sent` on it. -/
theorem too_large_row_retry_burst_lt {mem : memory.Memory M Bf Rn Rw Ow}
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {law : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst}
    {s after : Tcp M Bf Rn Rw Ow} {i n len : Usize} {old : conn.Conn Bf Rn} {now : U64} {limit : U32}
    (selected : s.prepared = .Row i)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (bound : i.val < n.val)
    (observed : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some old))
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built len)
    (hsent : ∀ c1, output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock (effNow s now) { old with incarnation.wait_v6 := 0#u128 })
        s.built (effNow s now) = ok c1 →
      RowRetryProgress (effNow s now) old c1 ∧ c1.send.next.val ≤ c1.send.max.val)
    (flightWf : RowFlightWf law old)
    (run : Tcp.too_large_chosen mem s now (.Segment limit) = ok after) :
    retryBurst mem after < retryBurst mem s := by
  rw [TcpEffect.Tcp.too_large_chosen_eq, selected] at run
  obtain ⟨o0, back0, read0, mut0⟩ := storage.1 s.rows i
  rw [observed] at read0
  obtain rfl := (ok_inj read0).symm
  obtain ⟨⟨entry, back⟩, hmut, run⟩ := bind_ok_inv run
  have same := ok_inj (hmut.symm.trans mut0)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  obtain ⟨limited, hlim, run⟩ := bind_ok_inv run
  obtain ⟨sm, cg, pm, ow, written, smLe, recovery, owesKept⟩ := segment_limit_written hlim
  subst written
  obtain ⟨newCount, newRead⟩ := storage.2.1 s.rows i old back mut0 (segmentWritten old sm cg pm ow)
  have newCount' := newCount.trans counted
  have readAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some (segmentWritten old sm cg pm ow))) i =
      ok (some (segmentWritten old sm cg pm ow)) := by rw [newRead i]; simp
  have readOther : ∀ j, j ≠ i →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some (segmentWritten old sm cg pm ow))) j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
    intro j hj; rw [newRead j]; simp [hj]
  split at run
  · -- the send MSS fell: chosen again at the new size, the clock stepped
    rename_i lowered
    obtain ⟨⟨_, s2⟩, stepRun, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := (ok_inj run).symm
    rw [step_clock_eq] at stepRun
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj stepRun)
    let mid : Tcp M Bf Rn Rw Ow :=
      { s with rows := back (some (segmentWritten old sm cg pm ow)), prepared := .Nothing }
    by_cases ahead : s.clock.val < Machines.callTime now
    · apply retryBurst_lt_of_burst
      apply burst_lt_of_clock_gt
      show s.clock.val < (stepped mid now).clock.val
      rw [stepped_eq]
      show s.clock.val < (effNow mid now).val
      rw [effNow_val]
      exact Nat.lt_of_lt_of_le ahead (Nat.le_max_left _ _)
    · have kept : stepped mid now = mid := by
        rw [stepped_eq]
        have : effNow mid now = mid.clock := by
          apply UScalar.eq_of_val_eq
          rw [effNow_val]
          show max (Machines.callTime now) s.clock.val = s.clock.val
          omega
        rw [this]
      rw [kept]
      apply retryBurst_lt_of_mss
      · have forward : rowBurstLe s.clock old (segmentWritten old sm cg pm ow) :=
          Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, le_refl _⟩⟩⟩
        have backward : rowBurstLe mid.clock (segmentWritten old sm cg pm ow) old :=
          Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, le_refl _⟩⟩⟩
        exact le_antisymm
          (burst_le_of_row_update mem rfl (le_refl _) (le_refl _) counted newCount' bound observed
            readAt readOther forward)
          (burst_le_of_row_update mem rfl (le_refl _) (le_refl _) newCount' counted bound readAt
            observed (fun j hj => (readOther j hj).symm) backward)
      · have update := mssBudget_update mem (s' := mid) counted newCount' bound observed readAt readOther
        have fell : rowMssBudget (segmentWritten old sm cg pm ow) < rowMssBudget old :=
          rowMssBudget_live_lt ready.live rfl lowered
        show mssBudget mem mid < mssBudget mem s
        omega
  · -- the send MSS stayed: the refusal is taken on the written row
    rename_i kept
    have smEq : sm = old.incarnation.agreed.send_mss :=
      UScalar.eq_of_val_eq (le_antisymm smLe (Nat.le_of_not_lt kept))
    subst smEq
    have owEq := owesKept rfl
    subst owEq
    let s1 : Tcp M Bf Rn Rw Ow := { s with rows := back (some (segmentWritten old
      old.incarnation.agreed.send_mss cg pm old.owes)), prepared := .Row i }
    change Tcp.unsent_chosen mem s1 now = ok after at run
    have sameBurst : retryBurst mem s1 = retryBurst mem s :=
      retryBurst_row_same mem (s' := s1) rfl rfl rfl counted newCount' bound observed readAt readOther
        rfl (fun _ => rfl) rfl rfl rfl rfl
    rw [← sameBurst]
    refine unsent_chosen_row_retry_burst_lt mem storage s1 after now i n _ rfl newCount' bound
      readAt ?_ run
    intro c1 sentRun
    by_cases unchanged : cg = old.incarnation.congestion ∧ pm = old.incarnation.send_cold.path_mss
    · obtain ⟨rfl, rfl⟩ := unchanged
      exact hsent c1 sentRun
    · have cgEq : cg = { cg with recovery := old.incarnation.congestion.recovery } := by
        rw [← recovery]
      rw [cgEq] at sentRun ⊢
      let written := segmentWritten old old.incarnation.agreed.send_mss
        { cg with recovery := old.incarnation.congestion.recovery } pm old.owes
      let sendRow := rowAtClock (effNow s now) { written with incarnation.wait_v6 := 0#u128 }
      refine ⟨?_, sent_next_le_max _ _ _ _ _
        sendRow
        c1 s.built ready.next_max sentRun⟩
      have progress := sent_row_progress mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (effNow s now)
        sendRow
        c1 s.built
        (lt_of_le_of_lt ready.next_max ready.max_lt) ready.max_lt ready.iss_una ready.iss_next
        ready.next_max ready.una_max ready.rto_ge ready.ka_ms_ok ready.ut_ms_ok ready.idle_ok
        ⟨ready.plan_facts.seq_ge_una_or_ka, ready.plan_facts.seq_le_max,
          (ready.plan_facts.at_clock (effNow s now)).progress, ready.plan_facts.ka_exact⟩
        (fun hst hfin => ready.syn_received_no_fin hst hfin)
        sentRun
      cases progress with
      | ordinary less => exact .ordinary less
      | pathRepair otherWork repair =>
        -- `sent` reads neither the path MSS nor the congestion state past its
        -- recovery phase for the table: its writes (`sent_flight_trace`) are
        -- those of the row before the limit, whose retry `prepare` selected.
        have trace := TcpLayerFlight.sent_flight_trace mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst sentRun
        obtain ⟨stored, finished, mid, dataEnd, endSeq, _, _, repairRun, finWrite, midFlight, _, _,
          recordRun, _, _⟩ := trace.writes
        have oldRepair : PlanPathRetryProgress old s.built.plan := repair
        have chosenAt : output.Conn.plan_path_retry mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock (effNow s now) old) =
              ok (some s.built.plan) :=
          (TcpEffect.plan_path_retry_context_eq _ _ _ _ old (rowAtClock (effNow s now) old).now
            old.incarnation.cc).trans (ready.path_retry_selected oldRepair)
        have recordWork := TcpLayerFlight.sent_flight_record_keeps_work recordRun
        rw [midFlight] at recordWork
        have work : TcpLayerFlight.flightRetryWork c1.flight <
            TcpLayerFlight.flightRetryWork old.flight := by
          rw [recordWork]
          cases oldRepair.occupies with
          | data positive =>
            have oldRun : TcpEffect.SentRepairRun mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock (effNow s now) old)
                s.built.plan stored := by
              cases repairRun with
              | repaired cond endOk repaired => exact .repaired cond endOk repaired
              | retransmitted beforeMax hasText noRepair endOk minOk retransmitted =>
                exact .retransmitted beforeMax hasText noRepair endOk minOk retransmitted
              | skip noRetx => exact .skip noRetx
            have consumed := TcpLayerFlight.sent_path_retry_consumes_work
              (row := rowAtClock (effNow s now) old)
              (show (rowAtClock (effNow s now) old).incarnation.resend = .No from oldRepair.noResend)
              chosenAt positive oldRun
            have kept : TcpLayerFlight.flightRetryWork finished ≤
                TcpLayerFlight.flightRetryWork stored := by
              cases finWrite with
              | none _ => exact le_refl _
              | recorded _ _ recorded => exact (TcpLayerFlight.flight_record_fin_retry_work recorded).1
            exact kept.trans_lt consumed
          | fin pending _ empty flags _ =>
            have noText : ¬ (s.built.plan.text > 0#u64) := by rw [empty]; decide
            have untouched : stored = old.flight := by
              cases repairRun with
              | repaired cond _ _ =>
                unfold TcpEffect.sentRepairCond at cond
                rw [Bool.and_eq_true, Bool.and_eq_true] at cond
                exact (noText (of_decide_eq_true cond.1.2)).elim
              | retransmitted _ hasText _ _ _ _ => exact (noText hasText).elim
              | skip _ => rfl
            subst untouched
            have carriesFin : TcpEffect.sentHasFin s.built.plan ≠ 0#u64 := by
              rw [TcpEffect.sentHasFin, TcpEffect.sentSynFin, flags, arrive.ACK_eq, arrive.SYN_eq,
                arrive.FIN_eq]
              decide
            cases finWrite with
            | none noFin => exact (carriesFin noFin).elim
            | recorded _ _ recorded =>
              have capacity := TcpLayerFlight.flight_record_fin_capacity_of_storage flightWf.cap
                (flightWf.fin_storage (Or.inr pending)) recorded
              exact (TcpLayerFlight.flight_record_fin_retry_work recorded).2 capacity pending
        have mss : rowMssBudget c1 ≤ rowMssBudget (segmentWritten old old.incarnation.agreed.send_mss
            { cg with recovery := old.incarnation.congestion.recovery } pm old.owes) := by
          have sameMss : c1.incarnation.agreed.send_mss = old.incarnation.agreed.send_mss :=
            congrArg conn.Agreed.send_mss trace.agreed
          have live := ready.live
          have written : rowMssBudget (segmentWritten old old.incarnation.agreed.send_mss
              { cg with recovery := old.incarnation.congestion.recovery } pm old.owes) =
              old.incarnation.agreed.send_mss.val := by
            show (match old.incarnation.state with
              | .Closed | .Listen => 0
              | _ => old.incarnation.agreed.send_mss.val) = _
            cases state : old.incarnation.state <;> rw [state] at live <;> exact live.elim
          have bounded : rowMssBudget c1 ≤ c1.incarnation.agreed.send_mss.val := by
            unfold rowMssBudget
            split <;> omega
          rw [written, ← sameMss]
          exact bounded
        exact .repair otherWork mss work

end TcpLayerTopTimersBurstHost
