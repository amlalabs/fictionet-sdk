import StackProofs.Top.Glue.PollPublicTcpLoopbackFinLastAckIngress
import TcpLayer.Effect.Conn.TakeReport
import TcpLayer.Effect.Conn.RefreshHasReport
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Tcp.PullReport
import TcpLayer.Effect.Tcp.PullReportLoop
import TcpLayer.Effect.Tcp.TcpReportOf
import CoreProofs.Lemmas.Loop.For

/-! # Draining the server's native Normal close report -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β}
    {target : Result β} (step : run = ok a) (next : f a = target) :
    (do let x ← run; f x) = target := by
  rw [step, Std.bind_ok, next]


private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The native close report is the only pending report on the server row. -/
structure LoopbackSoleNormalReport (row : LoopbackTcpRow) : Prop where
  pending : row.reports.pending = true
  close : row.reports.close = .Normal
  urgent : row.reports.urgent = false
  icmp : row.reports.icmp.active = false
  retransmission : row.reports.r1 = false
  abandoned : row.reports.abandoned = 0#u64

def loopbackNormalReportDrainedRow (row : LoopbackTcpRow) : LoopbackTcpRow :=
  { row with reports := { row.reports with close := .None, pending := false } }

theorem LoopbackLastAckRowReadback.soleNormalReport {before after : LoopbackTcpRow}
    (readback : LoopbackLastAckRowReadback before after)
    (urgent : before.reports.urgent = false) (icmp : before.reports.icmp.active = false)
    (retransmission : before.reports.r1 = false) (abandoned : before.reports.abandoned = 0#u64) :
    LoopbackSoleNormalReport after := by
  constructor <;> rw [readback.reports] <;> assumption

/-- The actual drained Closed row is quiet when the original row had no
pending reset. The original generation survives both native calls. -/
theorem LoopbackLastAckRowReadback.drainedQuiet {before after : LoopbackTcpRow}
    (readback : LoopbackLastAckRowReadback before after) (reset : before.reset = .None) :
    let row := loopbackNormalReportDrainedRow after
    row.reset = .None ∧ row.generation = before.generation ∧
      row.incarnation.timers.wake = seq.FAR ∧ row.owes = false := by
  dsimp only
  exact ⟨readback.reset.trans reset, readback.generation,
    congrArg conn.Timers.wake (readback.timers.trans conn.Timers.NONE_eq),
    by rw [show (loopbackNormalReportDrainedRow after).owes = after.owes from rfl,
      readback.owes, reset]; rfl⟩

def loopbackNormalReportHost (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) : AppVecTcpHost :=
  { host with rows := loopbackTcpRowsOf (loopbackNormalReportDrainedRow server) client extra }

private theorem normal_report_take (row : LoopbackTcpRow) (report : LoopbackSoleNormalReport row) :
    conn.Conn.take_report
      vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
      vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
      vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
      vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst row =
        ok (some .ClosedNormally, loopbackNormalReportDrainedRow row) := by
  rw [conn.Conn.take_report_eq]
  simp [report.pending, report.close, report.urgent, report.icmp, report.retransmission,
    report.abandoned, conn.Conn.refresh_has_report_eq, loopbackNormalReportDrainedRow]

private def loopbackReportCount (extra : Option LoopbackTcpRow) : Usize :=
  match extra with | none => 2#usize | some _ => 3#usize

private theorem loopbackReportCount_pos (extra : Option LoopbackTcpRow) :
    0#usize < loopbackReportCount extra := by
  cases extra with
  | none => decide
  | some row => change 0#usize < 3#usize; decide

private theorem loopbackReportCount_client (extra : Option LoopbackTcpRow) :
    1#usize < loopbackReportCount extra := by
  cases extra with
  | none => decide
  | some row => change 1#usize < 3#usize; decide

private theorem skip_report_slot (rows : alloc.vec.Vec LoopbackTcpRow)
    (row : LoopbackTcpRow) (owed : Bool) {count index next : Usize}
    (inside : index < count) (step : index + 1#usize = ok next)
    (pending : row.reports.pending = false)
    {put : Option LoopbackTcpRow → alloc.vec.Vec LoopbackTcpRow}
    (read : tcpRows.row_mut rows index = ok (some row, put))
    (restore : put (some row) = rows) :
    Tcp.pull_report_loop vecTcpMemory rows owed count index =
      Tcp.pull_report_loop vecTcpMemory rows owed count next := by
  rw [TcpEffect.Tcp.pull_report_loop_eq (t := rows) (count := count) («at» := index)]
  simp only [inside, ↓reduceIte, read, Std.bind_ok, Std.uncurry_apply_pair,
    pending, Bool.false_eq_true, step, restore]

/-- The first native pull returns the actual slot-zero generation and report.
The second native pull scans the same physical rows and clears the host flag. -/
theorem loopback_native_drain_server_normal_report
    (host : AppVecTcpHost) (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (report : LoopbackSoleNormalReport server)
    (quietClient : client.reports.pending = false)
    (quietExtra : ∀ row, extra = some row → row.reports.pending = false) :
    let one := loopbackNormalReportHost host server client extra
    Tcp.pull_report vecTcpMemory host =
        ok (.Up (.Report
          { «name» := { row := 0#usize, generation := server.generation }, report := .ClosedNormally }), one) ∧
    Tcp.pull_report vecTcpMemory one = ok (.Nothing, { one with reports_owed := false }) := by
  dsimp only
  have take := normal_report_take server report
  obtain ⟨put, read, restore⟩ := loopbackTcpRowsOf_row_mut0 server client extra
  have count0 := loopbackReportCount_pos extra
  constructor
  · rw [TcpEffect.Tcp.pull_report_eq, rows]
    apply thenOk (show tcpRows.count (loopbackTcpRowsOf server client extra) =
      ok (loopbackReportCount extra) from loopbackTcpRowsOf_count _ _ _)
    rw [TcpEffect.Tcp.pull_report_loop_eq]
    simp only [count0, ↓reduceIte, read, Std.bind_ok, Std.uncurry_apply_pair,
      report.pending, take, TcpEffect.tcp_report_of_eq, restore, loopbackNormalReportHost]
  · let drained := loopbackNormalReportDrainedRow server
    let table := loopbackTcpRowsOf drained client extra
    let count := loopbackReportCount extra
    have countEq : tcpRows.count table = ok count := loopbackTcpRowsOf_count _ _ _
    obtain ⟨write0, read0, restore0⟩ := loopbackTcpRowsOf_row_mut0 drained client extra
    obtain ⟨write1, read1, restore1⟩ := loopbackTcpRowsOf_row_mut1 drained client extra
    have count1 : 1#usize < count := loopbackReportCount_client extra
    have walk0 := skip_report_slot table drained host.reports_owed count0
      (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl) rfl read0 (restore0 drained)
    have walk1 := skip_report_slot table client host.reports_owed count1
      (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl) quietClient read1 (restore1 client)
    rw [TcpEffect.Tcp.pull_report_eq]
    change (do
      let n ← tcpRows.count table
      let (out, written, owed) ← Tcp.pull_report_loop vecTcpMemory table host.reports_owed n 0#usize
      ok (out, { host with rows := written, reports_owed := owed })) = _
    apply thenOk countEq
    rw [walk0, walk1]
    cases extra with
    | none =>
      dsimp only [count, loopbackReportCount]
      rw [TcpEffect.Tcp.pull_report_loop_eq, ite_eq_right (by decide : ¬ 2#usize < 2#usize)]
      exact thenOk rfl rfl
    | some spare =>
      dsimp only [count, loopbackReportCount]
      have read2 : tcpRows.row_mut table 2#usize =
          ok (some spare, fun next => alloc.vec.Vec.mk (table.slice.set_opt 2#usize next)) :=
        loopback_vec_row_mut _ _
      have restore2 := loopback_restore_tcp_row table 2#usize spare rfl
      rw [skip_report_slot _ spare host.reports_owed (by decide : 2#usize < 3#usize)
        (StackDifftest.usize_add_eq 2#usize 1#usize 3#usize rfl)
        (quietExtra spare rfl) read2 restore2,
        TcpEffect.Tcp.pull_report_loop_eq, ite_eq_right (by decide : ¬ 3#usize < 3#usize)]
      exact thenOk rfl rfl

#print axioms loopback_native_drain_server_normal_report

end StackGlue.Poll
