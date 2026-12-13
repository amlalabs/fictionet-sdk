import TcpLayer.Lemmas.Timers.Burst.UnsentChosenRetryBurstLt
import TcpLayer.Lemmas.Timers.Burst.Host.SegmentLimitFrame
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Effect.Tcp.TooLargeChosen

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
        mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock (effNow s now) old) s.built (effNow s now) = ok c1 →
      RowRetryProgress (effNow s now) old c1 ∧ c1.send.next.val ≤ c1.send.max.val)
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
      refine ⟨?_, sent_next_le_max _ _ _ _ _
        (rowAtClock (effNow s now) (segmentWritten old old.incarnation.agreed.send_mss
          { cg with recovery := old.incarnation.congestion.recovery } pm old.owes))
        c1 s.built ready.next_max sentRun⟩
      have progress := sent_row_progress mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (effNow s now)
        (rowAtClock (effNow s now) (segmentWritten old old.incarnation.agreed.send_mss
          { cg with recovery := old.incarnation.congestion.recovery } pm old.owes))
        c1 s.built
        (lt_of_le_of_lt ready.next_max ready.max_lt) ready.max_lt ready.iss_una ready.iss_next
        ready.next_max ready.una_max ready.rto_ge ready.ka_ms_ok ready.ut_ms_ok ready.idle_ok
        ⟨ready.plan_facts.seq_ge_una_or_ka, ready.plan_facts.seq_le_max,
          (ready.plan_facts.at_clock (effNow s now)).progress, ready.plan_facts.ka_exact⟩
        sentRun
      cases progress with
      | ordinary less => exact .ordinary less
      | pathRepair otherWork repair =>
        sorry

end TcpLayerTopTimersBurstHost
