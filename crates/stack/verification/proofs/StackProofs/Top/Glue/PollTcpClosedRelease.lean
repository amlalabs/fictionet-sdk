import StackProofs.Top.Glue.PollTcpReadInPlaceCall
import StackProofs.Top.Glue.PollPublicTcpApplicationOps
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveLookup

/-! # What TCP does with the release of a CLOSED row

A CLOSED row is no connection, so the release of its name is refused, and so is the abort that the
stack tries next. Neither changes anything. With no report and no reset to send the row is settled:
TCP resets it at once. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {M B G C O : Type} {mem : memory.Memory M B G C O}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

theorem tcp_release_closed
    {host : Tcp M B G C O} {at_ : Usize} {row : conn.Conn B G} {back : Option (conn.Conn B G) → C}
    (place : layer.Rows.row_mut rowOps host.rows at_ = ok (some row, back)) (same : back (some row) = host.rows)
    (closed : row.incarnation.state = .Closed) (generation : U64) :
    Tcp.host_call mem host 0#u64 (.Release ⟨at_, generation⟩) =
      ok (.Refused .ConnectionDoesNotExist, host) := by
  obtain ⟨named, matched⟩ : ∃ b, conn.Conn.matches_name mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row generation = ok b := by
    unfold conn.Conn.matches_name; split <;> exact ⟨_, rfl⟩
  unfold Tcp.host_call
  rw [tcp_step_clock_zero, Std.bind_ok, Std.uncurry_apply_pair]
  unfold Tcp.host_release stream.Tcp.named_mut
  dsimp only
  rw [place, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only
  rw [closed, Std.bind_ok, matched, Std.bind_ok]
  simp [same]

theorem tcp_abort_closed
    {host : Tcp M B G C O} {at_ : Usize} {row : conn.Conn B G} {back : Option (conn.Conn B G) → C}
    (place : layer.Rows.row_mut rowOps host.rows at_ = ok (some row, back)) (same : back (some row) = host.rows)
    (closed : row.incarnation.state = .Closed) :
    stream.Tcp.abort_at mem host 0#u64 at_ = ok (some false, host) := by
  unfold stream.Tcp.abort_at
  rw [tcp_step_clock_zero, Std.bind_ok, Std.uncurry_apply_pair, place, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only
  rw [closed, Std.bind_ok, Std.uncurry_apply_pair]
  simp only [Bool.true_or, ↓reduceIte]
  rw [← closed, show ({ row with incarnation := { row.incarnation with state := row.incarnation.state } } :
    conn.Conn B G) = row from rfl, same]

/-- The row that settling leaves, and the whole host with it. -/
theorem tcp_settle_closed_row_host (laws : TcpLayerTopInv.TcpStorageLaws mem) {host : Tcp M B G C O} {at_ : Usize}
    {row : conn.Conn B G} {back : Option (conn.Conn B G) → C}
    (place : layer.Rows.row_mut rowOps host.rows at_ = ok (some row, back))
    (closed : row.incarnation.state = .Closed) (reports : row.reports.pending = false)
    (reset : row.reset = .None) (prepared : host.prepared = .Nothing) :
    ∃ clean, Tcp.settle mem host at_ = ok (true, { host with rows := back (some clean) }) ∧
      clean.incarnation.state = .Closed ∧ clean.recv_buffer.len = 0#usize ∧ clean.send_buffer.len = 0#usize ∧
      clean.recv_buffer.storage = row.recv_buffer.storage ∧ clean.send_buffer.storage = row.send_buffer.storage := by
  have iw : congestion.initial_window conn.DEFAULT_MSS_V4 = ok 2144#u64 := by
    rw [conn.DEFAULT_MSS_V4_eq]; unfold congestion.initial_window
    rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]; rfl
  have cc := TcpEffect.Congestion.new_of_iw iw
  let rto : U128 := UScalar.cast .U128 fictionet_core.rtt.TcpConfig.DEFAULT.initial_rto
  have rtt : fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT =
      ok { estimate := none, rto := rto, backoffs := 0#u8, short_syn_timeout := false } := by
    unfold fictionet_core.rtt.Tcp.new; simp [lift, rto]
  obtain ⟨clean, run, facts⟩ : ∃ clean, conn.Conn.reset_closed_in_place mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok clean ∧ clean.incarnation.state = .Closed ∧
      clean.recv_buffer.len = 0#usize ∧ clean.send_buffer.len = 0#usize ∧
      clean.recv_buffer.storage = row.recv_buffer.storage ∧ clean.send_buffer.storage = row.send_buffer.storage := by
    simp only [conn.Conn.reset_closed_in_place_eq, conn.Incarnation.EMPTY_eq, cc, rtt, Std.bind_ok,
      TcpEffect.ring_reset_eq _ _ ((TcpLayerTopInv.bufLaw laws).as_ref _), TcpEffect.runs_clear_eq, TcpEffect.flight_clear_eq]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨clean, ?_, facts⟩
  rw [TcpEffect.Tcp.settle_eq, rowsLawful_row_of_row_mut laws.rows place, Std.bind_ok]
  simp only [closed, reports, reset, prepared, Bool.or_false, decide_eq_true_eq, not_true_eq_false,
    ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, place, run]

#print axioms tcp_release_closed
#print axioms tcp_abort_closed
#print axioms tcp_settle_closed_row_host

end StackGlue.Poll
