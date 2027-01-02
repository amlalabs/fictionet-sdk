import TcpLayer.Lemmas.Close.Pull
import TcpLayer.Lemmas.Timers.Burst.Lex6Le

/-! # The TCP report drain

A pull either disables the report scan or removes one report. Passing
over a row with a stale pending flag does not change its report count. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopCloseSpec TcpLayerTopTimersBurst

set_option autoImplicit false

namespace TcpLayerTopClosePull

variable {M B E R O : Type} (mem : memory.Memory M B E R O)

private abbrev rows := mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

noncomputable def pendingReportCount (table : R) : Nat :=
  sumRows mem table (fun row => reportCount row.reports)

private theorem skimmed_pendingReportCount {before after : R} {lo hi : Nat} {count : Usize}
    (scanned : Skimmed mem before after lo hi)
    (countRead : (rows mem).count before = ok count) :
    pendingReportCount mem after = pendingReportCount mem before := by
  unfold pendingReportCount sumRows
  rw [rowsCount_of_eq mem after count (scanned.1.trans countRead),
      rowsCount_of_eq mem before count countRead]
  apply list_range_sum_congr
  intro k within
  by_cases read : lo ≤ k ∧ k < hi
  · let j : Usize := UScalar.ofNatCore k (Nat.lt_trans within count.hBounds)
    obtain ⟨slot, old, _, new⟩ := (scanned.2 j).1 read.1 read.2
    cases slot with
    | none =>
      apply rowVal_congr_at
      intro index value
      have eq : index = j := UScalar.eq_of_val_eq value
      subst index
      exact new.trans old.symm
    | some row =>
      rw [show k = j.val from rfl, rowVal_of_eq mem before _ _ _ old]
      by_cases stale : row.reports.pending = true ∧ firstReport row.reports = none
      · simp only [skim, ite_eq_left stale] at new
        rw [rowVal_of_eq mem after _ _ _ new]
        rfl
      · simp only [skim, ite_eq_right stale] at new
        rw [rowVal_of_eq mem after _ _ _ new]
  · exact rowVal_congr_at mem after before _ k (fun j value =>
      (scanned.2 j).2 (fun inside => read (value ▸ inside)))

/-- The translated pull returns on a lawful row table. Taking any report
strictly decreases the rank and leaves the row count unchanged. -/
theorem takes_pull_report_progress
    (law : Machines.Storage.RowsLawful (rows mem)) (s : Tcp M B E R O) (now : U64) {count : Usize}
    (countRead : (rows mem).count s.rows = ok count) :
    ∃ p next,
      Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
        mem s now = ok (p, next) ∧
      (rows mem).count next.rows = ok count ∧
      ((p = .Nothing ∧ next.reports_owed = false) ∨
        ∃ notice, p = .Up notice ∧ pendingReportCount mem next.rows < pendingReportCount mem s.rows) := by
  unfold rows at countRead
  rw [takes_pull_spec]
  cases owed : s.reports_owed with
  | false => exact ⟨.Nothing, _, rfl, countRead, Or.inl ⟨rfl, rfl⟩⟩
  | true =>
    let current := if s.clock.val < (TcpLayerStepClock.clockAt now).val then
      { s with clock := TcpLayerStepClock.clockAt now, reports_owed := true } else s
    have sameRows : current.rows = s.rows := by
      unfold current
      split <;> rfl
    have currentCount : (rows mem).count current.rows = ok count := by
      rw [sameRows]
      exact countRead
    obtain ⟨p, table, flag, run, result⟩ := pull_report_spec mem law current count currentCount
    rw [ite_eq_left rfl]
    refine ⟨p, { current with rows := table, reports_owed := flag }, run, ?_⟩
    rcases result with ⟨nothing, noReports, skimmed⟩ |
      ⟨i, row, report, kept, passed, _, within, skimmed, old, pending, _, took,
        afterCount, afterRows, _, _, _, output⟩
    · exact ⟨skimmed.1.trans currentCount, Or.inl ⟨nothing, noReports⟩⟩
    · refine ⟨afterCount.trans (skimmed.1.trans currentCount), Or.inr ⟨_, output, ?_⟩⟩
      obtain ⟨answer, state, readBack, _, readPending⟩ :=
        take_report_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row
      obtain ⟨resultEq, rowEq⟩ := Prod.mk.inj (Result.ok_injective (readBack.symm.trans took))
      have nonempty : answer ≠ none := by intro h; rw [resultEq] at h; cases h
      have smaller := ((readPending pending).2.2 nonempty).1
      have keptEq := congrArg conn.Conn.reports rowEq
      change state = kept at keptEq
      rw [keptEq] at smaller
      have beforePassed : (rows mem).row passed i = ok (some row) := by
        rw [(skimmed.2 i).2 (fun inside => Nat.lt_irrefl _ inside.2), old]
      have afterPassed : (rows mem).row table i = ok (some { row with reports := kept }) := by
        rw [afterRows i, ite_eq_left rfl]
      have passedCount := skimmed.1.trans currentCount
      have delta := sumRows_update mem passed table (fun r => reportCount r.reports)
        count i row { row with reports := kept } passedCount (afterCount.trans passedCount)
        within beforePassed afterPassed (fun j other => (afterRows j).trans (ite_eq_right other))
      have sameRank := skimmed_pendingReportCount mem skimmed currentCount
      change pendingReportCount mem table < pendingReportCount mem s.rows
      rw [← sameRows, ← sameRank]
      change pendingReportCount mem table + reportCount row.reports =
        pendingReportCount mem passed + reportCount kept at delta
      omega

/-- After a pull that found nothing, no report is owed. -/
theorem pull_nothing_owed (law : Machines.Storage.RowsLawful (rows mem)) {s next : Tcp M B E R O} {now : U64}
    (read : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
      mem s now = ok (.Nothing, next)) : next.reports_owed = false := by
  have native := read
  rw [takes_pull_spec] at native
  cases owed : s.reports_owed with
  | false =>
    rw [ite_eq_right (by simp [owed])] at native
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj native
    exact owed
  | true =>
    rw [ite_eq_left owed, TcpEffect.Tcp.pull_report_eq] at native
    obtain ⟨count, counted, _⟩ := Library.bind_ok_inv native
    obtain ⟨_, _, again, -, ⟨-, none_⟩ | ⟨_, rfl, -⟩⟩ := takes_pull_report_progress mem law s now (count := count)
      (by rw [← counted]; split <;> rfl) <;> cases Library.ok_inj (again.symm.trans read)
    exact none_

end TcpLayerTopClosePull
