import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynRows
import StackProofs.Top.Glue.PollTcpUnsentEmpty
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.SendableUnsent
import TcpLayer.Effect.Tcp.PlanRow

/-! # A loopback row that waits for nothing keeps its persist timer in a pull

A pull first looks for what has waited for the window since before it. On a
loopback row nothing has: either there is nothing to send, or the window is
open and the six octets fit it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

variable {row : LoopbackTcpRow}

/-- With no text left, and an open window or no FIN to go, the row stays as it is. -/
theorem loopback_wait_kept (empty : row.send_buffer.len = 0#usize)
    (still : row.incarnation.send.window ≠ 0#u64 ∨ TcpEffect.finUnsent row = false) :
    output.Conn.resume_wait bRef bMut eRef eMut row = ok row := by
  unfold output.Conn.resume_wait
  split
  case isTrue closed =>
    have fin : output.Conn.fin_unsent bRef bMut eRef eMut row = ok false := by
      have gone := still.resolve_left (fun opened => opened closed)
      unfold TcpEffect.finUnsent at gone
      unfold output.Conn.fin_unsent
      cases sent : row.incarnation.send.fin <;> simp_all
    unfold output.Conn.wait_from output.Conn.waits
    simp [tcp_unsent_empty bRef bMut eRef eMut empty, fin]
  case isFalse =>
    cases handoff : row.incarnation.retrans.first_handoff <;> simp only [Std.bind_ok, Std.uncurry_apply_pair] <;>
      rw [← handoff] <;> simp [tcp_unsent_empty bRef bMut eRef eMut empty]

/-- Six octets queued with nothing unacknowledged are all unsent. -/
theorem loopback_six_unsent (length : row.send_buffer.len = 6#usize)
    (drained : row.incarnation.send.next = row.incarnation.send.una) :
    conn.Conn.unsent bRef bMut eRef eMut row = ok 6#u64 := by
  rw [conn.Conn.unsent_eq, length, drained]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  rw [Library.u64_saturating_sub_val, Library.u64_saturating_sub_val, UScalar.cast_val_eq, Nat.sub_self]
  decide

/-- The planner may send all six octets when both windows have room for them. -/
theorem loopback_six_sendable (drained : row.incarnation.send.next = row.incarnation.send.una)
    (window : 6 ≤ row.incarnation.send.window.val) (cwnd : 6 ≤ row.incarnation.congestion.cwnd.val)
    (mss : row.incarnation.agreed.send_mss = 1460#u64) :
    output.Conn.sendable_unsent bRef bMut eRef eMut row 6#u64 row.incarnation.agreed.send_mss = ok 6#u64 := by
  have opened : (6#u64 : U64) ≤ row.incarnation.send.window := window
  have room : ¬ row.incarnation.congestion.cwnd < 6#u64 := not_lt_of_ge cwnd
  have least : seq.min64 row.incarnation.congestion.cwnd 6#u64 = ok 6#u64 := by
    rw [TcpEffect.min64_eq]
    simp [TcpEffect.lesser, room]
  exact (TcpEffect.sendable_unsent_effect bRef bMut eRef eMut _ _ _ _).2
    (.fast (by simp [TcpEffect.sendableFastGuard, drained, opened]) least (by rw [mss]; rfl))

/-- Six octets that fit the open window leave the row as it is. -/
theorem loopback_six_wait_kept (length : row.send_buffer.len = 6#usize)
    (drained : row.incarnation.send.next = row.incarnation.send.una)
    (window : 6 ≤ row.incarnation.send.window.val) (cwnd : 6 ≤ row.incarnation.congestion.cwnd.val)
    (mss : row.incarnation.agreed.send_mss = 1460#u64) (warm : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8) :
    output.Conn.resume_wait bRef bMut eRef eMut row = ok row := by
  have opened : row.incarnation.send.window ≠ 0#u64 := by
    intro closed
    rw [closed] at window
    exact absurd window (by decide)
  have whole : output.Conn.data_mss bRef bMut eRef eMut row = ok row.incarnation.agreed.send_mss := by
    unfold output.Conn.data_mss
    simp only [lift, Std.bind_ok, warm, ↓reduceIte]
  unfold output.Conn.resume_wait
  rw [ite_eq_right opened]
  cases handoff : row.incarnation.retrans.first_handoff <;> simp only [Std.bind_ok, Std.uncurry_apply_pair] <;>
    rw [← handoff] <;>
    simp [loopback_six_unsent length drained, whole, loopback_six_sendable drained window cwnd mss]

end StackGlue.Poll
