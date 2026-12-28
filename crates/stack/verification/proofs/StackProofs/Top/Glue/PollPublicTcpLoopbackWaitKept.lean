import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynRows
import StackProofs.Top.Glue.PollTcpUnsentEmpty
import TcpLayer.Effect.Output.DataMss
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.ResumeWait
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

/-- A row whose planner reads no cold field reads none for its MSS either. -/
theorem loopback_tx_warm (warm : row.incarnation.cold_mask &&& TcpEffect.planNewColdMask = 0#u8) :
    row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8 := by
  apply UScalar.eq_of_val_eq
  have hot := congrArg UScalar.val warm
  rw [UScalar.val_and, TcpEffect.planNewColdMask_eq] at hot
  rw [UScalar.val_and, conn.COLD_TX_val]
  change row.incarnation.cold_mask.val &&& 25 = 0 at hot
  change row.incarnation.cold_mask.val &&& (25 &&& 1) = 0
  rw [← Nat.and_assoc, hot]
  rfl

/-- With no text left, and no FIN to go or one that the open window takes, the row stays as it is. -/
theorem loopback_wait_kept (empty : row.send_buffer.len = 0#usize)
    (drained : row.incarnation.send.next = row.incarnation.send.una)
    (warm : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8)
    (still : (row.incarnation.send.window ≠ 0#u64 ∧ TcpEffect.finGoesValue row 0#u64 0#u64 = true) ∨
      TcpEffect.finUnsent row = false) :
    output.Conn.resume_wait bRef bMut eRef eMut row = ok row := by
  have unsent : TcpEffect.unsentOf row = 0#u64 :=
    Library.ok_inj ((conn.Conn.unsent_eq bRef bMut eRef eMut row).symm.trans (tcp_unsent_empty bRef bMut eRef eMut empty))
  have kept (since : U64) (gone : TcpEffect.finUnsent row = false) : TcpEffect.waitedFrom row since = row := by
    have none_ : TcpEffect.waitsWith row (TcpEffect.unsentOf row) = false :=
      (TcpEffect.waitsWith_eq_false).2 ⟨unsent, gone⟩
    unfold TcpEffect.waitedFrom TcpEffect.waitTimersFrom
    rw [ite_eq_right (by simp [none_])]
  refine (TcpEffect.resume_wait_effect bRef bMut eRef eMut row row).2 ?_
  cases handoff : row.incarnation.retrans.first_handoff
  · by_cases window : row.incarnation.send.window = 0#u64
    · have run := TcpEffect.ResumeWaitRun.closed (iR := bRef) (iM := bMut) (eR := eRef) (eM := eMut) window handoff
      rwa [kept _ (still.resolve_left fun opened => opened.1 window)] at run
    · exact .nothing window handoff
  · have mss := TcpEffect.data_mss_hot bRef bMut eRef eMut row warm
    have count : output.Conn.sendable_unsent bRef bMut eRef eMut row (TcpEffect.unsentOf row)
        row.incarnation.agreed.send_mss = ok 0#u64 := by
      rw [unsent]
      have least (a b : U64) (zero : min a.val b.val = 0) : seq.min64 a b = ok 0#u64 :=
        (TcpEffect.min64_eq a b).trans (congrArg ok (UScalar.eq_of_val_eq ((TcpEffect.lesser_val a b).trans zero)))
      exact (TcpEffect.sendable_unsent_effect bRef bMut eRef eMut _ _ _ _).2
        (.fast (by simp [TcpEffect.sendableFastGuard, drained]) (least _ _ (Nat.min_zero _)) (least _ _ (Nat.zero_min _)))
    rcases still with ⟨-, goes⟩ | gone
    · exact .fits handoff mss count fun _ => unsent ▸ goes
    · by_cases goes : TcpEffect.finGoesValue row 0#u64 (TcpEffect.unsentOf row) = true
      · exact .fits handoff mss count fun _ => goes
      · have run := TcpEffect.ResumeWaitRun.held handoff mss count (Bool.eq_false_of_not_eq_true goes)
        rwa [kept _ gone] at run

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
  have unsent : TcpEffect.unsentOf row = 6#u64 :=
    Library.ok_inj ((conn.Conn.unsent_eq bRef bMut eRef eMut row).symm.trans (loopback_six_unsent length drained))
  refine (TcpEffect.resume_wait_effect bRef bMut eRef eMut row row).2 ?_
  cases handoff : row.incarnation.retrans.first_handoff
  · exact .nothing opened handoff
  · exact .fits handoff (TcpEffect.data_mss_hot bRef bMut eRef eMut row warm)
      (unsent ▸ loopback_six_sendable drained window cwnd mss) (fun none_ => absurd (unsent.symm.trans none_) (by decide))

end StackGlue.Poll
