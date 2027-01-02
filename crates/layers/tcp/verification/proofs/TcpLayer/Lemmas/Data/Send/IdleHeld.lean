import TcpLayer.Effect.User.SendWrittenUrgent
import TcpLayer.Inv.TopInv.RowDefs.WindowProbeSync
import TcpLayer.Lemmas.Data.User.Helpers.IdleWaiting

/-! # The idle timer after a SEND

Text that waits for a closed window ends the deadlines of the keep-alives (`plainRow`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp TcpLayerTopInv
open TcpLayerTopDataUser (IdleLater IdleExact idle_of_waiting)
open TcpLayerArrive (cast_usize_u64)

set_option autoImplicit false

namespace TcpLayerTopDataSend

variable {B E : Type} {row : conn.Conn B E} {count : Usize} {held : ring.Ring B}

/-- More text goes on waiting for a closed window. -/
private theorem probing_held (len : row.send_buffer.len.val ≤ held.len.val) (probing : TcpEffect.probing row = true) :
    TcpEffect.probing { row with send_buffer := held } = true := by
  obtain ⟨window, max, past, waits⟩ := TcpEffect.probing_iff.mp probing
  refine TcpEffect.probing_iff.mpr ⟨window, max, past, ?_⟩
  unfold TcpEffect.waitsWith at waits ⊢
  rw [Bool.or_eq_true, decide_eq_true_eq] at waits ⊢
  refine waits.imp_left fun some_ => ?_
  have some_ : 0 < (TcpEffect.unsentOf row).val := some_
  change 0 < (TcpEffect.unsentOf { row with send_buffer := held }).val
  simp only [Library.u64_saturating_sub_val, cast_usize_u64] at some_ ⊢
  omega

/-- A SEND that is taken moves no probe of a closed window. -/
theorem windowProbeSync_of_send {M : Type} {after : conn.Conn B E} {a : TcpProtoSpec.Agreed}
    {log : List (TcpProtoSpec.Entry M)}
    (shape : after = { TcpEffect.plainRow row count after.send_buffer with
      owes := after.owes
      incarnation.send_cold := { row.incarnation.send_cold with
        urgent := after.incarnation.send_cold.urgent, urgent_active := after.incarnation.send_cold.urgent_active }
      incarnation.cold_mask := after.incarnation.cold_mask })
    (len : row.send_buffer.len.val ≤ after.send_buffer.len.val) (before : WindowProbeSync row a log) :
    WindowProbeSync after a log := by
  rw [shape]
  exact ⟨fun four up => ⟨fun probes => (TcpEffect.probing_frame rfl rfl).trans
      (probing_held len ((before.asks four up).probing probes)), (before.asks four up).handoff⟩, before.asked, before.told,
    fun four up shut => have old := before.stall four up shut
      ⟨old.unprobed, old.count, old.first, old.reported, old.advised,
        fun begun => (TcpEffect.probing_frame rfl rfl).trans (probing_held len (old.waits begun))⟩, before.next⟩

/-- The idle timer that is not armed again: the row probes a closed window only if it did before. -/
private theorem probing_same (len : held.len.val = row.send_buffer.len.val + count.val) (on : row.idle = .On)
    (kept : (decide (count > 0#usize) && TcpEffect.takesOver { row with send_buffer := held }) = false) :
    TcpEffect.probing { row with send_buffer := held } = TcpEffect.probing row := by
  by_cases some_ : count > 0#usize
  · have quiet : TcpEffect.probing { row with send_buffer := held } = false := by
      simpa only [some_, decide_true, Bool.true_and, TcpEffect.takesOver, TcpLayerIdleOn.idleOn,
        show row.incarnation.idle = .On from on] using kept
    rw [quiet, eq_comm, Bool.eq_false_iff]
    exact fun probing => nomatch quiet.symm.trans (probing_held (by omega) probing)
  · have none_ : count.val = 0 := Nat.eq_zero_of_not_pos some_
    have same : held.len = row.send_buffer.len := UScalar.eq_of_val_eq (by omega)
    simp only [TcpEffect.probing, TcpEffect.waitsWith, TcpEffect.finUnsent, TcpEffect.unsentOf, same]

/-- A SEND that is taken: the idle timer goes no earlier, and its deadlines are again those of the fields. -/
theorem idle_of_send {after : conn.Conn B E}
    (shape : after = { TcpEffect.plainRow row count after.send_buffer with
      owes := after.owes
      incarnation.send_cold := { row.incarnation.send_cold with
        urgent := after.incarnation.send_cold.urgent, urgent_active := after.incarnation.send_cold.urgent_active }
      incarnation.cold_mask := after.incarnation.cold_mask })
    (mark : after.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val =
      row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val)
    (len : after.send_buffer.len.val = row.send_buffer.len.val + count.val) (four : HasFourTuple row.state)
    (positive : row.user_timeout_ms ≠ seq.FAR → 1 ≤ row.user_timeout_ms.val)
    (past : row.send.iss.val ≤ row.send.una.val) (before : IdleExact row) : IdleLater row after ∧ IdleExact after :=
  idle_of_waiting (fin := row.incarnation.send.fin) shape rfl (fun over => (Bool.and_eq_true_iff.mp over).2)
    (fun kept on => probing_same len on kept) mark four positive past before

end TcpLayerTopDataSend
