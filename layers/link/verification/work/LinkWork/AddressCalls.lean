import FictionetLayerLinkCounted.Link_withdraw4_loop
import FictionetLayerLinkCounted.Link_ours_loop
import FictionetLayerLinkCounted.Link_place4_loop
import LinkWork.NextArp
import LinkLayer.Lemmas.Arp.Ring
import Library
import FictionetLayerLinkCounted.Link_address4
import FictionetLayerLinkCounted.Link_call

/-! # Configured address-table call costs -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.ours_loop_storage_rounds_le (limit : Usize) (address : U32)
    (rows : Slice U32) (at_ : Usize) :
    Bounded (Link.ours_loop limit address rows at_) ((Slice.len rows).val - at_.val) := by
  generalize hk : (Slice.len rows).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [Link.ours_loop]
    bound_ite
    · by_cases inRows : at_.val < (Slice.len rows).val
      · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len rows) inRows
        have IH : Bounded (Link.ours_loop limit address rows nxt)
            ((Slice.len rows).val - nxt.val) := ih _ (by scalar_tac) nxt rfl
        clear ih
        have budget : (Slice.len rows).val - at_.val =
            1 + ((Slice.len rows).val - nxt.val) := by scalar_tac
        rw [budget]
        apply Bounded.bind_tick
        apply Bounded.bind_lift
        intro value _
        bound_ite
        · exact Bounded.pure_le _ _
        · apply Bounded.bind_lift
          intro next run
          rw [hnxt] at run
          have eq := Library.ok_inj run
          subst next
          exact IH
      · unfold Bounded
        intro answer cost run
        obtain ⟨_, _, _, _, run, _⟩ := Counted.run_bind_inv_explicit run
        obtain ⟨_, _, _, read, _, _⟩ := Counted.run_bind_inv_explicit run
        have native := Counted.run_lift_ok read
        have outside : rows.val[at_.val]? = none := by
          apply List.getElem?_eq_none
          simpa only [Slice.len_val, Slice.length] using Nat.le_of_not_lt inRows
        unfold Slice.index_usize at native
        simp [outside] at native
    · bound_done

theorem Link.place4_loop_storage_rounds_le (limit : Usize) (address : U32)
    (rows : Slice U32) (at_ : Usize) :
    Bounded (Link.place4_loop limit address rows at_) ((Slice.len rows).val - at_.val) := by
  generalize hk : (Slice.len rows).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [Link.place4_loop]
    bound_ite
    · by_cases inRows : at_.val < (Slice.len rows).val
      · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len rows) inRows
        have IH : Bounded (Link.place4_loop limit address rows nxt)
            ((Slice.len rows).val - nxt.val) := ih _ (by scalar_tac) nxt rfl
        clear ih
        have budget : (Slice.len rows).val - at_.val =
            1 + ((Slice.len rows).val - nxt.val) := by scalar_tac
        rw [budget]
        apply Bounded.bind_tick
        apply Bounded.bind_lift
        intro value _
        bound_ite
        · exact Bounded.pure_le _ _
        · apply Bounded.bind_lift
          intro next run
          rw [hnxt] at run
          have eq := Library.ok_inj run
          subst next
          exact IH
      · unfold Bounded
        intro answer cost run
        obtain ⟨_, _, _, _, run, _⟩ := Counted.run_bind_inv_explicit run
        obtain ⟨_, _, _, read, _, _⟩ := Counted.run_bind_inv_explicit run
        have native := Counted.run_lift_ok read
        have outside : rows.val[at_.val]? = none := by
          apply List.getElem?_eq_none
          simpa only [Slice.len_val, Slice.length] using Nat.le_of_not_lt inRows
        unfold Slice.index_usize at native
        simp [outside] at native
    · bound_done

theorem Link.ours_configured_work (self : ArrayLink) (address : U32) :
    Bounded (Link.ours Mem self address) 6 := by
  unfold Link.ours
  apply (Bounded.bind_tick (K := 5))
  apply (Bounded.bind_storage (K := 4))
  intro rows run
  change Array.Insts.CoreConvertAsRefSlice.as_ref self.addresses = ok rows at run
  rw [array_as_ref_eq] at run
  have eq := Library.ok_inj run
  subst rows
  apply (Link.ours_loop_storage_rounds_le self.addresses_len address self.addresses.to_slice 0#usize).mono
  simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.addresses.property]
  decide

theorem Link.place4_configured_work (self : ArrayLink) (address : U32) :
    Bounded (Link.place4 Mem self address) 6 := by
  unfold Link.place4
  apply (Bounded.bind_tick (K := 5))
  apply (Bounded.bind_storage (K := 4))
  intro rows run
  change Array.Insts.CoreConvertAsRefSlice.as_ref self.addresses = ok rows at run
  rw [array_as_ref_eq] at run
  have eq := Library.ok_inj run
  subst rows
  apply (Link.place4_loop_storage_rounds_le self.addresses_len address self.addresses.to_slice 0#usize).mono
  simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.addresses.property]
  decide

theorem Link.next_arp_configured_work (self : ArrayLink) :
    Bounded (Link.next_arp Mem self)
      (1 + (Link.neighbours_len.cost + 8 * (2 + spaced_from.cost + Link.ready_at.cost))) := by
  apply Link.next_arp.work (N := 8)
  intro count run
  rw [LinkLayerArp.neighbours_len_eq] at run
  have eq := Library.ok_inj run
  subst count
  decide

theorem Link.install4_configured_work (self : ArrayLink) (address : U32) :
    Bounded (Link.address4 Mem self (fictionet_interface_packets.Address4Request.Install address))
      (8 + (1 + (Link.neighbours_len.cost + 8 * (2 + spaced_from.cost + Link.ready_at.cost)))) := by
  have queryCost := Link.ours_configured_work self address
  let D := 1 + (Link.neighbours_len.cost + 8 * (2 + spaced_from.cost + Link.ready_at.cost))
  change Bounded (Link.address4 Mem self (.Install address)) (1 + (6 + (1 + D)))
  unfold Link.address4
  apply Bounded.bind_tick
  apply (Bounded.bind (K₂ := 1 + D) queryCost)
  intro present
  bound_ite
  · exact Bounded.pure_le _ _
  · apply Bounded.bind_storage
    intro pair _
    rcases pair with ⟨places, back⟩
    dsimp only
    bound_ite
    · apply Bounded.bind_lift
      intro places' _
      apply Bounded.bind_lift
      intro len _
      apply (Bounded.bind (K₂ := 0) (Link.next_arp_configured_work
        { self with addresses := back places', addresses_len := len }))
      intro deadline
      exact Bounded.pure_le _ _
    · exact Bounded.pure_le _ _

end fictionet_layer_link.Counted
