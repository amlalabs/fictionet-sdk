import CoreProofs.Lemmas.Loop.For
import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Effect.Tcp.PullReport
import TcpLayer.Effect.Tcp.PullReportLoop
import TcpLayer.Effect.Tcp.PullReportAt
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakesPull
import TcpLayer.Effect.Tcp.ResolutionFailure

/-! TCP reports agree across row tables that agree on their contents. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp fictionet_interface_streams

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}

local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "PulledReport" => layer.Pulled (Notice fictionet_interface_streams.tcp.TcpRowReport fictionet_interface_streams.tcp.TcpError)

private theorem pull_report_loop_rows
    (law : Machines.Storage.RowsLawful rowOps) {rows other : C}
    (same : RowsAgree rowOps rows other)
    {owed : Bool} {count index : Usize} {report : PulledReport} {written : C} {owedOut : Bool}
    (run : Tcp.pull_report_loop tcp rows owed count index = ok (report, written, owedOut)) :
    ∃ out, Tcp.pull_report_loop tcp other owed count index = ok (report, out, owedOut) ∧
      RowsAgree rowOps written out := by
  generalize distance : count.val - index.val = n
  induction n using Nat.strong_induction_on generalizing rows other index with
  | _ n ih =>
  subst n
  by_cases inRange : index < count
  · obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next index count inRange
    have less : count.val - next.val < count.val - index.val := by
      change index.val < count.val at inRange
      omega
    obtain ⟨value, put, putOther, borrow, borrowOther, back⟩ := same.borrow law index
    simp only [TcpEffect.Tcp.pull_report_loop_eq (t := rows) (count := count) («at» := index),
      inRange, ↓reduceIte, borrow, Std.bind_ok, uncurry_apply_pair] at run
    rw [TcpEffect.Tcp.pull_report_loop_eq]
    simp only [inRange, ↓reduceIte, borrowOther, Std.bind_ok, uncurry_apply_pair]
    cases value with
    | none =>
      simp only [added, Std.bind_ok] at run ⊢
      exact ih _ less back run rfl
    | some row =>
      by_cases pending : row.reports.pending = true
      · simp only [pending, ↓reduceIte] at run ⊢
        obtain ⟨⟨taken, updated⟩, took, finish⟩ := Library.bind_ok_inv run
        rw [took, Std.bind_ok]
        cases taken with
        | none =>
          simp only [uncurry_apply_pair, added, Std.bind_ok] at finish ⊢
          exact ih _ less (back updated) finish rfl
        | some item =>
          simp only [uncurry_apply_pair] at finish ⊢
          obtain ⟨converted, conversion, returns⟩ := Library.bind_ok_inv finish
          cases Library.ok_inj returns
          exact ⟨_, by simp only [conversion, Std.bind_ok], back updated⟩
      · simp only [pending, added, Std.bind_ok] at run ⊢
        exact ih _ less (back row) run rfl
  · rw [TcpEffect.Tcp.pull_report_loop_eq, ite_eq_right inRange] at run
    cases Library.ok_inj run
    exact ⟨other, by rw [TcpEffect.Tcp.pull_report_loop_eq, ite_eq_right inRange], same⟩

private theorem pull_report_rows (law : Machines.Storage.RowsLawful rowOps)
    {host : Tcp M B G C O} {other : C} (same : RowsAgree rowOps host.rows other)
    {report : PulledReport} {next : Tcp M B G C O}
    (run : Tcp.pull_report tcp host = ok (report, next)) :
    ∃ out, Tcp.pull_report tcp { host with rows := other } = ok (report, { next with rows := out }) ∧
      RowsAgree rowOps next.rows out := by
  rw [TcpEffect.Tcp.pull_report_eq] at run ⊢
  obtain ⟨count, counted, afterCount⟩ := Library.bind_ok_inv run
  obtain ⟨⟨notice, written, owed⟩, pulled, returned⟩ := Library.bind_ok_inv afterCount
  obtain ⟨out, pulledOther, agrees⟩ := pull_report_loop_rows law same pulled
  cases Library.ok_inj returned
  exact ⟨out, by simp only [← same.count, counted, Std.bind_ok, pulledOther, uncurry_apply_pair], agrees⟩

/-- Both pulls return the same report and preserve agreement. Each result
keeps the table returned by its own pull. -/
theorem tcp_pull_rows (law : Machines.Storage.RowsLawful rowOps)
    {host : Tcp M B G C O} {other : C} (same : RowsAgree rowOps host.rows other)
    {now : U64} {report : PulledReport} {next : Tcp M B G C O}
    (run : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      tcp host now = ok (report, next)) :
    ∃ out,
      Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
        tcp { host with rows := other } now = ok (report, { next with rows := out }) ∧
      RowsAgree rowOps next.rows out := by
  rw [TcpEffect.Tcp.takes_pull_eq] at run ⊢
  dsimp only
  by_cases pending : host.reports_owed = true
  · rw [ite_eq_left pending] at run ⊢
    simp only [TcpEffect.Tcp.pull_report_at_eq,
      TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, Std.bind_ok, uncurry_apply_pair] at run ⊢
    exact pull_report_rows law (host := { host with clock := TcpLayerStepClock.effNow host now }) same run
  · rw [ite_eq_right pending] at run ⊢
    cases Library.ok_inj run
    exact ⟨other, rfl, same⟩

/-- The local IPv6 resolution failure updates exactly the rows waiting for its
token, with the same report flag in both row views. -/
theorem tcp_failed_v6_rows (law : Machines.Storage.RowsLawful rowOps)
    {host next : Tcp M B G C O} {other : C} (same : RowsAgree rowOps host.rows other)
    {now token : U64}
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
      tcp host now token = ok next) :
    ∃ written, Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
      tcp { host with rows := other } now token = ok { next with rows := written } ∧
      RowsAgree rowOps next.rows written := by
  have callback := run
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 at callback
  obtain ⟨count, counted, _⟩ := Library.bind_ok_inv callback
  have countedOther : (rowOps).count other = ok count := same.count.symm.trans counted
  obtain ⟨actual, wrote, frame, actualCount, actualReports, actualRows⟩ :=
    TcpEffect.failed_v6_effect tcp law host now token counted
  obtain ⟨alt, wroteOther, frameOther, altCount, altReports, altRows⟩ :=
    TcpEffect.failed_v6_effect tcp law { host with rows := other } now token countedOther
  have result := Library.ok_inj (wrote.symm.trans run)
  subst next
  have reportEquiv : actual.reports_owed = true ↔ alt.reports_owed = true := by
    rw [actualReports, altReports]
    simp only [TcpEffect.failureOwesReport, ← same.row]
  have reportEq : actual.reports_owed = alt.reports_owed := Bool.eq_iff_iff.mpr reportEquiv
  have writeEq : alt = { actual with rows := alt.rows } := by
    conv_lhs => rw [frameOther]
    conv_rhs => rw [frame]
    rw [reportEq]
  refine ⟨alt.rows, wroteOther.trans (congrArg ok writeEq), ⟨actualCount.trans altCount.symm, ?_⟩⟩
  intro i
  rw [actualRows i, altRows i, same.row i]

#print axioms tcp_pull_rows
#print axioms tcp_failed_v6_rows

end StackGlue.Poll
