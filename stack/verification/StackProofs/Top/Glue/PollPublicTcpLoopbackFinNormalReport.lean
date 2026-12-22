import StackProofs.Top.Glue.PollPublicTcpLoopbackFinLastAckIngress
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Top.Join.CloseReportPull

/-! # Draining the server's native Normal close report -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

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

private def loopbackReportCount (extra : Option LoopbackTcpRow) : Usize :=
  match extra with | none => 2#usize | some _ => 3#usize

private theorem loopbackReportCount_pos (extra : Option LoopbackTcpRow) :
    0#usize < loopbackReportCount extra := by
  cases extra with
  | none => decide
  | some row => change 0#usize < 3#usize; decide

private theorem vec_rows_at (v : alloc.vec.Vec LoopbackTcpRow) (i : Usize) :
    tcpRows.row v i = ok v.slice.val[i.val]? := by
  change layer.Rows.Blanket.row (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow)
      (alloc.vec.Vec.Insts.CoreConvertAsMutSlice LoopbackTcpRow) v i = _
  unfold layer.Rows.Blanket.row
  exact (Std.bind_ok _ _).trans rfl

private theorem vec_rows_count (v : alloc.vec.Vec LoopbackTcpRow) : tcpRows.count v = ok v.slice.len := by
  change layer.Rows.Blanket.count (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow)
      (alloc.vec.Vec.Insts.CoreConvertAsMutSlice LoopbackTcpRow) v = _
  unfold layer.Rows.Blanket.count
  exact (Std.bind_ok _ _).trans rfl

/-- Two tables in a `Vec` that read the same are the same. -/
private theorem vec_rows_eq {left right : alloc.vec.Vec LoopbackTcpRow}
    (same : Machines.Storage.RowsAgree tcpRows left right) : left = right := by
  have len : left.slice.val.length = right.slice.val.length := by
    have := congrArg UScalar.val (Library.ok_inj ((vec_rows_count left).symm.trans (same.count.trans (vec_rows_count right))))
    simpa [Slice.len_val] using this
  apply alloc.vec.Vec.ext
  refine List.ext_getElem? fun i => ?_
  by_cases inside : i ≤ Usize.max
  · obtain ⟨n, value⟩ : ∃ n : Usize, n.val = i := ⟨Usize.ofNatCore i (by scalar_tac), by simp⟩
    subst value
    exact Library.ok_inj ((vec_rows_at left n).symm.trans ((same.row n).trans (vec_rows_at right n)))
  · have bound := left.slice.property
    rw [List.getElem?_eq_none (by scalar_tac), List.getElem?_eq_none (by scalar_tac)]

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
  obtain ⟨put, read, restore⟩ := loopbackTcpRowsOf_row_mut0 server client extra
  obtain ⟨once, pulled, same⟩ := TcpLayerTopJoin.tcp_close_report_pull vecTcpStorageLaws.rows (h := host)
    (report := .ClosedNormally) (by rw [rows]; exact loopbackTcpRowsOf_count server client extra)
    (loopbackReportCount_pos extra) (fun j below => absurd below (by simp)) (by rw [rows]; exact read)
    report.pending (by rw [report.close]; rfl) (by rw [report.close]; nofun)
  have left : TcpLayerTopJoin.closeHandedUp server.reports =
      { server.reports with close := .None, pending := false } := by
    simp [TcpLayerTopJoin.closeHandedUp, report.urgent, report.icmp, report.retransmission, report.abandoned]
  have drained := vec_rows_eq same
  rw [restore, left] at drained
  subst drained
  refine ⟨pulled, ?_⟩
  obtain ⟨twice, nothing, same⟩ := TcpLayerTopJoin.tcp_no_report_pull vecTcpStorageLaws.rows
    (h := loopbackNormalReportHost host server client extra) (loopbackTcpRowsOf_count _ client extra) (fun j row at_ => by
      have mem := List.mem_of_getElem? (Library.ok_inj ((vec_rows_at _ j).symm.trans at_))
      cases extra with
      | none =>
        change row ∈ [loopbackNormalReportDrainedRow server, client] at mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · rfl
        · exact quietClient
      | some spare =>
        change row ∈ [loopbackNormalReportDrainedRow server, client, spare] at mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl
        · rfl
        · exact quietClient
        · exact quietExtra _ rfl)
  rw [← vec_rows_eq same] at nothing
  exact nothing

#print axioms loopback_native_drain_server_normal_report

end StackGlue.Poll
