import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Lemmas.Close.Pull

/-! # The next report TCP hands up, when it is a close -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open fictionet_interface_streams.tcp (TcpReport)
open Machines.Storage (RowsAgree RowsLawful)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- What the user hears for each way a connection closes. -/
def closeReport : conn.CloseReport → Option TcpReport
  | .None => none
  | .Normal => some .ClosedNormally
  | .Aborted => some .Aborted
  | .Refused => some .Refused
  | .UserTimeout => some .UserTimeout
  | .Closing => some .Closing

/-- The reports left once the close has been handed up. -/
def closeHandedUp (reports : conn.Reports) : conn.Reports :=
  { reports with
    close := .None
    pending := reports.urgent || reports.icmp.active || reports.r1 || decide (0 < reports.abandoned.val) }

private theorem firstReport_of_close {reports : conn.Reports} {report : TcpReport}
    (close : closeReport reports.close = some report)
    (order : reports.close = .Aborted → reports.r1 = false) :
    ∃ first, TcpLayerTopCloseSpec.firstReport reports = some first ∧
      reportNext reports = (if reports.pending then .close first else .idle) ∧
      tcp_report_of first = ok report := by
  cases h : reports.close <;>
    simp_all [closeReport, TcpLayerTopCloseSpec.firstReport, reportNext, TcpEffect.tcp_report_of_eq] <;>
    cases reports.pending <;> simp

/-- The first row with a report pending hands it up. When that is a close, the user hears
it for that row's connection, and the row keeps its other reports. `order` is the code's
order: with an abort, a retransmission warning (`r1`) goes up first, so the abort is next
only once `r1` is clear. -/
theorem tcp_close_report_pull (law : RowsLawful rowOps) {h : Tcp M Bf Rn Rw Ow} {i count : Usize}
    {b : conn.Conn Bf Rn} {put : Option (conn.Conn Bf Rn) → Rw} {report : TcpReport}
    (counted : (rowOps).count h.rows = ok count) (inside : i.val < count.val)
    (first : ∀ j : Usize, j.val < i.val → ∀ r, (rowOps).row h.rows j = ok (some r) → r.reports.pending = false)
    (row : (rowOps).row_mut h.rows i = ok (some b, put))
    (pending : b.reports.pending = true) (close : closeReport b.reports.close = some report)
    (order : b.reports.close = .Aborted → b.reports.r1 = false) :
    ∃ rows, Tcp.pull_report mem h =
        ok (.Up (.Report { «name» := { row := i, generation := b.generation }, report := report }),
          { h with rows := rows }) ∧
      RowsAgree rowOps rows (put (some { b with reports := closeHandedUp b.reports })) := by
  obtain ⟨up, isFirst, next, isReport⟩ := firstReport_of_close close order
  have read : (rowOps).row h.rows i = ok (some b) := by
    obtain ⟨o, back, atRow, atMut⟩ := law.1 h.rows i
    rw [row] at atMut
    cases Library.ok_inj atMut
    exact atRow
  have wrote := law.2.1 h.rows i b put row { b with reports := closeHandedUp b.reports }
  obtain ⟨p, rows, owed, run, out⟩ := TcpLayerTopClosePull.pull_report_spec mem law h count counted
  have notNone : ∀ {o}, TcpLayerTopClosePull.NoReport o → o = some b → False := fun no at_ => by
    have := no b at_ pending
    rw [isFirst] at this
    cases this
  rcases out with ⟨-, -, -, passed⟩ | ⟨k, r, rep, rs, mid, -, kIn, ⟨midCount, passed⟩, kRow, kPending, kFirst, took, rowsCount,
    rowsRead, rfl, tr, isTr, rfl⟩
  · obtain ⟨o, atRow, no, -⟩ := (passed i).1 (by simp) inside
    exact (notNone no (Library.ok_inj (atRow.symm.trans read))).elim
  · have same : k = i := by
      rcases Nat.lt_trichotomy k.val i.val with lt | eq | gt
      · rw [first k lt r kRow] at kPending; cases kPending
      · exact UScalar.eq_of_val_eq eq
      · obtain ⟨o, atRow, no, -⟩ := (passed i).1 (by simp) gt
        exact (notNone no (Library.ok_inj (atRow.symm.trans read))).elim
    subst same
    cases Library.ok_inj (kRow.symm.trans read)
    cases kFirst.symm.trans isFirst
    cases Library.ok_inj (isTr.symm.trans isReport)
    have left : rs = closeHandedUp b.reports := by
      have run := (conn.Conn.take_report_effect _ _ _ _ _ _ _).mp took
      rw [pending] at next
      cases run <;> simp_all [conn.Conn.refresh_has_report_eq, closeHandedUp]
    subst left
    refine ⟨rows, run, rowsCount.trans (midCount.trans wrote.1.symm), fun j => ?_⟩
    rw [rowsRead j, wrote.2 j]
    by_cases at_ : j = k
    · rw [ite_eq_left at_, ite_eq_left at_]
    · rw [ite_eq_right at_, ite_eq_right at_]
      by_cases below : j.val < k.val
      · obtain ⟨o, atRow, no, after⟩ := (passed j).1 (by simp) below
        rw [after, atRow]
        cases o with
        | none => rfl
        | some r => simp [TcpLayerTopClosePull.skim, first j below r atRow]
      · exact (passed j).2 (fun both => below both.2)

/-- With no report pending on any row, TCP hands up nothing, and no longer
owes the user a report. -/
theorem tcp_no_report_pull (law : RowsLawful rowOps) {h : Tcp M Bf Rn Rw Ow} {count : Usize}
    (counted : (rowOps).count h.rows = ok count)
    (quiet : ∀ j r, (rowOps).row h.rows j = ok (some r) → r.reports.pending = false) :
    ∃ rows, Tcp.pull_report mem h = ok (.Nothing, { h with rows := rows, reports_owed := false }) ∧
      RowsAgree rowOps h.rows rows := by
  obtain ⟨p, rows, owed, run, out⟩ := TcpLayerTopClosePull.pull_report_spec mem law h count counted
  rcases out with ⟨rfl, rfl, sameCount, passed⟩ | ⟨k, r, rep, rs, mid, -, kIn, -, kRow, kPending, -⟩
  · refine ⟨rows, run, sameCount.symm, fun j => ?_⟩
    by_cases below : j.val < count.val
    · obtain ⟨o, atRow, no, after⟩ := (passed j).1 (by simp) below
      rw [after, atRow]
      cases o with
      | none => rfl
      | some r => simp [TcpLayerTopClosePull.skim, quiet j r atRow]
    · exact ((passed j).2 (fun both => below both.2)).symm
  · rw [quiet k r kRow] at kPending; cases kPending

#print axioms tcp_close_report_pull
#print axioms tcp_no_report_pull

end TcpLayerTopJoin
