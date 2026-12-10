import LinkWork.ReportQuery
import LinkWork.Deadline
import LinkWork.Loops.ShiftTable
import LinkWork.Loops.RingScan
import LinkWork.Loops.DadWork
import FictionetLayerLinkCounted.nd_needs_dad
import LinkLayer.Lemmas.Nd.Core.DropOwed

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

/-- Removing a held address leaves the other configured table capacities
unchanged and decreases the active address count. -/
theorem discovery.Link.request_withdraw_progress (self : ArrayLink) (now : U64)
    (at_ : Usize) (own : nd.Own) (next : ArrayLink) (cost : Nat)
    (ringStart : self.owed_start.val < 8) (ringLen : self.owed_len.val ≤ 8)
    (ownLen : self.nd.own_len.val ≤ 4) (active : at_.val < self.nd.own_len.val)
    (held : Array.index_usize self.nd.own at_ = ok own)
    (run : (discovery.Link.request Mem self now (.Withdraw own.address)).run = ok (next, cost)) :
    next.owed_start.val < 8 ∧ next.owed_len.val ≤ 8 ∧
      next.nd.own_len.val ≤ 4 ∧ next.nd.own_len.val < self.nd.own_len.val := by
  have native := (discovery.Link.request.erase Mem self now (.Withdraw own.address) next).mpr
    ⟨cost, run⟩
  change fictionet_layer_link.discovery.Link.withdraw Mem self own.address = ok next at native
  unfold fictionet_layer_link.discovery.Link.withdraw at native
  obtain ⟨mid, dropRun, native⟩ := Library.bind_ok_inv native
  obtain ⟨out, outRun, frame, start, len, _⟩ :=
    LinkLayerNdCore.drop_owed_na_spec self own.address ringStart ringLen
  rw [outRun] at dropRun
  have e := Library.ok_inj dropRun
  subst mid
  have ndEq : out.nd = self.nd := by
    have projected := congrArg (fun (s : ArrayLink) => s.nd) frame
    exact projected
  have outLen : out.nd.own_len.val ≤ 4 := by rw [ndEq]; exact ownLen
  obtain ⟨idx, place⟩ := LinkLayerNdCore.own_place_spec out.nd own.address outLen
  have four : (4#usize).val = 4 := rfl
  have listBound : at_.val < self.nd.own.val.length := by
    rw [self.nd.own.property, four]
    omega
  have indexBound : at_.val < self.nd.own.length := listBound
  obtain ⟨actual, read, value⟩ := Library.ok_of_spec
    (Array.index_usize_spec self.nd.own at_ indexBound)
  rw [read] at held
  have same := Library.ok_inj held
  have row : self.nd.own.val[at_.val]? = some own := by
    rw [List.getElem?_eq_getElem listBound]
    rw [← value, same]
  have beforeEnd : idx ≠ out.nd.own_len := by
    intro eq
    have prior : at_.val < idx.val := by rw [eq, ndEq]; exact active
    apply place.before at_.val prior
    rw [ndEq, row]
    rfl
  unfold fictionet_layer_link.discovery.Link.withdraw_own at native
  rw [place.run, bind_ok, ite_eq_right beforeEnd] at native
  obtain ⟨_, _, native⟩ := Library.bind_ok_inv native
  obtain ⟨count, countRun, native⟩ := Library.bind_ok_inv native
  have reduced := Counted.uscalar_sub_ok countRun
  obtain ⟨⟨_, _⟩, _, native⟩ := Library.bind_ok_inv native
  iterate 3 obtain ⟨_, _, native⟩ := Library.bind_ok_inv native
  have final := Library.ok_inj native
  subst next
  dsimp only
  have one : (1#usize).val = 1 := rfl
  refine ⟨start, by omega, ?_, ?_⟩
  · omega
  · rw [← ndEq]
    omega

private noncomputable def installTail : Nat :=
  nd.Nd.draw.cost + discovery.active_at.cost + Link.schedule.cost +
    discovery.Link.new_own.cost + 1 + 5

private noncomputable def installWork (N : Nat) : Nat :=
  1 + (Link.ipv6_disabled.cost + (nd.is_multicast.cost + (8 + (1 +
    ((2 + N * (9 + 3 * N)) + ((1 + (8 + (12 + (1 + dueWork)))) +
      (nd.Nd.own_capacity.cost + installTail)))))))

theorem discovery.Link.install_configured_work (self : ArrayLink) (now : U64)
    (address : U128) (anycast : Bool) (N : Nat) (held : self.owed_len.val ≤ N) :
    Bounded (discovery.Link.install Mem self now address anycast) (installWork N) := by
  unfold installWork discovery.Link.install
  apply Bounded.bind_tick
  apply Bounded.bind (Link.ipv6_disabled.bounded Mem self)
  intro disabled
  apply Bounded.bind (nd.is_multicast.bounded address)
  intro group
  bound_ite
  · exact Bounded.pure_le _ _
  · apply Bounded.bind (nd.Nd.own_place_configured_work self.nd address)
    intro prev
    apply Bounded.bind (K₁ := 1)
    · bound_ite
      · apply Bounded.bind_storage
        intro rows _
        bound_done_split
      · exact Bounded.pure_le _ _
    intro keep
    apply Bounded.bind (Bounded.ite_same (fun _ => Bounded.pure_le self _)
      (fun _ => discovery.Link.drop_owed_na_configured_work self address N held))
    intro next
    apply Bounded.bind (discovery.Link.withdraw_own_configured_work next address)
    intro updated
    apply Bounded.bind (nd.Nd.own_capacity.bounded Mem updated.nd)
    intro capacity
    have owe := Link.owe_up_configured_work
    unfold installTail
    bound_done_split

theorem discovery.Link.request_install_configured_work (self : ArrayLink) (now : U64)
    (address : U128) (anycast : Bool) (N : Nat) (held : self.owed_len.val ≤ N) :
    Bounded (discovery.Link.request Mem self now (.Install address anycast none none))
      (1 + installWork N) := by
  unfold discovery.Link.request
  apply Bounded.bind_tick
  exact discovery.Link.install_configured_work self now address anycast N held

end fictionet_layer_link.Counted
