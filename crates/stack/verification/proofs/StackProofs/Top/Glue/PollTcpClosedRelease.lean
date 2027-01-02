import StackProofs.Top.Glue.PollTcpReadInPlaceCall
import StackProofs.Top.Glue.PollPublicTcpApplicationOps
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveLookup

/-! # What TCP does with the release of a CLOSED row

A CLOSED row is no connection, so the release of its name is refused, and so is the abort that the
stack tries next. Neither changes anything. -/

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

#print axioms tcp_release_closed
#print axioms tcp_abort_closed

end StackGlue.Poll
