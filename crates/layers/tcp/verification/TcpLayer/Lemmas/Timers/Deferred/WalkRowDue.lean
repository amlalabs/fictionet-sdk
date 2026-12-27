import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound

/-! # `DueInv` across the walk that takes the deferral off every row -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrameHostDue

set_option autoImplicit false

namespace TcpLayerTopTimersDeferred

theorem dueInv_cleared {deviceMtu : U32} {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow} {t' : Rw} {b : Bool} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (due : DueInv deviceMtu mem laws s cs l)
    (walked : ∀ i row', SlotSome mem (cleared s t') i row' ↔ ∃ row, SlotSome mem s i row ∧ row' = walkRow b row) :
    DueInv deviceMtu mem laws (cleared s t') cs l := by
  refine due_after_rows (Nat.le_refl s.clock.val) (fun _ _ => id) due (fun i row' inc here => .inl ?_) fun i row' here pending => ?_
  · obtain ⟨row, was, rfl⟩ := active_back walked here
    have owes := walkRow_owes b row
    have deferred : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
        (walkRow b row).owes = true ∨ ((walkRow b row).cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
      cases b
      · exact .inr
      · exact .inl ∘ walkRow_owes_of_deferred true row rfl
    obtain ⟨_, _, shape⟩ := walkRow_eq b row
    rw [shape] at owes deferred ⊢
    exact changedDue_of_frame due was.1 (fun _ => was) le_rfl (fun _ _ => id)
      (fun _ => (due.window_waits i row inc was).of_frame (·.elim (.inl ∘ owes) deferred) (owes := owes))
      (fun _ => (due.resend_kept i row inc was).of_frame (·.elim (.inl ∘ owes) deferred)) (owes := owes) (deferred := deferred)
  · obtain ⟨row, slot, rfl⟩ := slot_back walked here
    rw [walkRow_reset] at pending
    exact walkRow_owes b row (due.pending_reset_tracked i row slot pending)

end TcpLayerTopTimersDeferred
