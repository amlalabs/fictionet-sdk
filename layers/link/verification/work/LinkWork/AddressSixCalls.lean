import LinkWork.ReportQuery
import LinkWork.Deadline
import LinkWork.Loops.ShiftTable
import LinkWork.Loops.RingScan
import FictionetLayerLinkCounted.nd_needs_dad

/-! # Work of configured address withdrawal -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

private noncomputable def dueWork : Nat :=
  1 + (nd.Nd.owned.cost + (4 + 2 +
    8 * (1 + discovery.Link.ns_ready_at.cost + discovery.active_at.cost) + 2))

theorem discovery.Link.next_due_configured_work (self : ArrayLink) :
    Bounded (discovery.Link.next_due Mem self) dueWork := by
  unfold dueWork
  apply discovery.Link.next_due.work (O := 4) (N := 8) (R := 2)
  · exact owned_success_len_le self.nd
  · intro cache read
    change Array.Insts.CoreConvertAsRefSlice.as_ref self.nd.cache = ok cache at read
    rw [array_as_ref_eq] at read
    have e := Library.ok_inj read
    subst cache
    simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.nd.cache.property]
    scalar_tac
  · intro routers read
    change Array.Insts.CoreConvertAsRefSlice.as_ref self.nd.routers = ok routers at read
    rw [array_as_ref_eq] at read
    have e := Library.ok_inj read
    subst routers
    simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.nd.routers.property]
    scalar_tac

theorem discovery.Link.withdraw_own_configured_work (self : ArrayLink) (address : U128) :
    Bounded (discovery.Link.withdraw_own Mem self address) (1 + (8 + (12 + (1 + dueWork)))) := by
  unfold discovery.Link.withdraw_own
  apply Bounded.bind_tick
  apply Bounded.bind_dep (nd.Nd.own_place_configured_work self.nd address)
  intro at_ c run
  have native := (nd.Nd.own_place.erase Mem self.nd address at_).mpr ⟨c, run⟩
  have length := nd.Nd.own_place_success_len_le self.nd address at_ native
  bound_ite
  · exact Bounded.pure_le _ _
  · have shiftCost : Bounded
        (discovery.Link.withdraw_own_loop Mem self.nd.own self.nd.own_len at_) 12 := by
      apply (discovery.Link.withdraw_own_loop_rounds_le Mem self.nd.own self.nd.own_len at_).mono
      omega
    apply Bounded.bind shiftCost
    intro own
    apply Bounded.bind_lift
    intro len _
    apply Bounded.bind_storage
    intro pair _
    rcases pair with ⟨rows, back⟩
    apply Bounded.bind_lift
    intro out _
    apply Bounded.bind_lift
    intro generation _
    apply Bounded.bind (K₂ := 0) (discovery.Link.next_due_configured_work _)
    intro due
    exact Bounded.pure _

theorem discovery.Link.drop_owed_na_configured_work (self : ArrayLink) (address : U128)
    (N : Nat) (held : self.owed_len.val ≤ N) :
    Bounded (discovery.Link.drop_owed_na Mem self address) (2 + N * (9 + 3 * N)) := by
  unfold discovery.Link.drop_owed_na
  rw [show 2 + N * (9 + 3 * N) = 1 + (1 + N * (9 + 3 * N)) by omega]
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro rows _
  have loop := (discovery.Link.drop_owed_na_loop_rounds_le Mem self address (Slice.len rows)
    0#usize held).mono (show (self.owed_len.val - (0#usize).val) * (9 + 3 * N) ≤ N * (9 + 3 * N) by
      exact Nat.mul_le_mul_right _ (by omega))
  apply Bounded.bind (K₂ := 0) loop
  intro result
  exact Bounded.pure_le _ _

theorem discovery.Link.withdraw_configured_work (self : ArrayLink) (address : U128)
    (N : Nat) (held : self.owed_len.val ≤ N) :
    Bounded (discovery.Link.withdraw Mem self address)
      (1 + ((2 + N * (9 + 3 * N)) + (1 + (8 + (12 + (1 + dueWork)))))) := by
  unfold discovery.Link.withdraw
  apply Bounded.bind_tick
  apply Bounded.bind (discovery.Link.drop_owed_na_configured_work self address N held)
  intro next
  exact discovery.Link.withdraw_own_configured_work next address

theorem discovery.Link.request_withdraw_configured_work (self : ArrayLink) (now : U64)
    (address : U128) (N : Nat) (held : self.owed_len.val ≤ N) :
    Bounded (discovery.Link.request Mem self now (.Withdraw address))
      (1 + (1 + ((2 + N * (9 + 3 * N)) + (1 + (8 + (12 + (1 + dueWork))))))) := by
  unfold discovery.Link.request
  apply Bounded.bind_tick
  exact discovery.Link.withdraw_configured_work self address N held

end fictionet_layer_link.Counted
