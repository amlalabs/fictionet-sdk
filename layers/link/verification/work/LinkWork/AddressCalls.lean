import FictionetLayerLinkCounted.close_up_loop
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
      (1 + (Link.neighbours_len.cost + 8 * (2 + pending.cost + spaced_from.cost + Link.ready_at.cost))) := by
  apply Link.next_arp.work (N := 8)
  intro count run
  rw [LinkLayerArp.neighbours_len_eq] at run
  have eq := Library.ok_inj run
  subst count
  decide

private theorem update_length (places : Slice U32) (at_ : Usize) (value : U32)
    (out : Slice U32) (run : Slice.update places at_ value = ok out) :
    out.length = places.length := by
  unfold Slice.update at run
  split at run <;> simp_all [Slice.length]
  subst out
  simp only [Slice.from_val, List.length_set]

theorem close_up_loop_storage_rounds_le (limit at_ : Usize) (places : Slice U32) :
    Bounded (close_up_loop places at_ limit) ((Slice.len places).val - at_.val) := by
  generalize hk : (Slice.len places).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ places with
  | _ k ih =>
    subst hk
    rw [close_up_loop]
    apply Bounded.bind_lift
    intro nxt hnxt
    have nv := Counted.uscalar_add_ok hnxt
    bound_ite
    · by_cases inRows : nxt.val < (Slice.len places).val
      · have IH : ∀ out, out.length = places.length →
            Bounded (close_up_loop out nxt limit) ((Slice.len places).val - nxt.val) := by
          intro out same
          have lenEq : (Slice.len out).val = (Slice.len places).val := by
            simpa only [Slice.len_val] using same
          rw [← lenEq]
          apply ih _ (by rw [lenEq]; scalar_tac) nxt out rfl
        clear ih
        have budget : (Slice.len places).val - at_.val =
            1 + ((Slice.len places).val - nxt.val) := by scalar_tac
        rw [budget]
        apply Bounded.bind_tick
        apply Bounded.bind_lift
        intro value _
        apply Bounded.bind_lift
        intro out changed
        exact IH out (update_length places at_ value out changed)
      · unfold Bounded
        intro answer cost run
        obtain ⟨_, _, _, _, run, _⟩ := Counted.run_bind_inv_explicit run
        obtain ⟨_, _, _, read, _, _⟩ := Counted.run_bind_inv_explicit run
        have native := Counted.run_lift_ok read
        have outside : places.val[nxt.val]? = none := by
          apply List.getElem?_eq_none
          simpa only [Slice.len_val, Slice.length] using Nat.le_of_not_lt inRows
        unfold Slice.index_usize at native
        simp [outside] at native
    · bound_done

theorem close_up_configured_work (table : Array U32 4#usize) (at_ limit : Usize) :
    Bounded (close_up table.to_slice at_ limit) 5 := by
  unfold close_up
  apply (Bounded.bind_tick (K := 4))
  apply (close_up_loop_storage_rounds_le limit at_ table.to_slice).mono
  simp only [Slice.len_val, Slice.length, Array.val_to_slice, table.property]
  scalar_tac

theorem Link.install4_configured_work (self : ArrayLink) (address : U32) :
    Bounded (Link.address4 Mem self (fictionet_interface_packets.Address4Request.Install address))
      (8 + (1 + (Link.neighbours_len.cost + 8 * (2 + pending.cost + spaced_from.cost + Link.ready_at.cost)))) := by
  let D := 1 + (Link.neighbours_len.cost + 8 * (2 + pending.cost + spaced_from.cost + Link.ready_at.cost))
  have most : 5 ≤ D := by dsimp only [D]; omega
  change Bounded (Link.address4 Mem self (.Install address)) (1 + (6 + (1 + D)))
  unfold Link.address4
  apply Bounded.bind_tick
  apply (Bounded.bind (K₂ := 1 + D) (Link.place4_configured_work self address))
  intro at_
  apply Bounded.bind_storage
  intro pair read
  rcases pair with ⟨places, back⟩
  change Array.Insts.CoreConvertAsMutSlice.as_mut self.addresses = ok (places, back) at read
  rw [array_as_mut_eq] at read
  have eq := (Library.ok_pair_inj read).1
  subst places
  dsimp only
  bound_ite
  · refine Bounded.mono ?_ most
    apply (Bounded.bind (K₂ := 0) (close_up_configured_work self.addresses at_ self.addresses_len))
    intro shifted
    apply Bounded.bind_lift
    intro last _
    apply Bounded.bind_lift
    intro places _
    exact Bounded.pure_le _ _
  · bound_ite
    · apply Bounded.bind_lift
      intro places _
      apply Bounded.bind_lift
      intro len _
      apply (Bounded.bind (K₂ := 0) (Link.next_arp_configured_work
        { self with addresses := back places, addresses_len := len }))
      intro deadline
      exact Bounded.pure_le _ _
    · exact Bounded.pure_le _ _

end fictionet_layer_link.Counted
