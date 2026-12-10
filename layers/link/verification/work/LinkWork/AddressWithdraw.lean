import LinkWork.AddressCalls

/-! # Work and length preservation for configured address withdrawal -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

private theorem update_length (places : Slice U32) (at_ : Usize) (value : U32)
    (out : Slice U32) (run : Slice.update places at_ value = ok out) :
    out.length = places.length := by
  unfold Slice.update at run
  split at run <;> simp_all [Slice.length]
  subst out
  simp only [Slice.from_val, List.length_set]

theorem Link.withdraw4_loop_storage_rounds_le (limit at_ : Usize) (places : Slice U32) :
    Bounded (Link.withdraw4_loop limit at_ places) ((Slice.len places).val - at_.val) := by
  generalize hk : (Slice.len places).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ places with
  | _ k ih =>
    subst hk
    rw [Link.withdraw4_loop]
    apply Bounded.bind_lift
    intro nxt hnxt
    have nv := Counted.uscalar_add_ok hnxt
    bound_ite
    · by_cases inRows : nxt.val < (Slice.len places).val
      · have IH : ∀ out, out.length = places.length →
            Bounded (Link.withdraw4_loop limit nxt out) ((Slice.len places).val - nxt.val) := by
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

theorem Link.withdraw4_configured_work (self : ArrayLink) (address : U32) :
    Bounded (Link.address4 Mem self (.Withdraw address))
      (13 + (1 + (Link.neighbours_len.cost + 8 * (2 + spaced_from.cost + Link.ready_at.cost)))) := by
  let D := 1 + (Link.neighbours_len.cost + 8 * (2 + spaced_from.cost + Link.ready_at.cost))
  change Bounded (Link.address4 Mem self (.Withdraw address)) (1 + (1 + (6 + (1 + (4 + D)))))
  unfold Link.address4
  apply Bounded.bind_tick
  unfold Link.withdraw4
  apply Bounded.bind_tick
  apply (Bounded.bind (K₂ := 1 + (4 + D)) (Link.place4_configured_work self address))
  intro at_
  bound_ite
  · exact Bounded.pure_le _ _
  · apply Bounded.bind_storage
    intro pair read
    rcases pair with ⟨places, back⟩
    change Array.Insts.CoreConvertAsMutSlice.as_mut self.addresses = ok (places, back) at read
    rw [array_as_mut_eq] at read
    have eq := (Library.ok_pair_inj read).1
    subst places
    dsimp only
    have shiftCost : Bounded (Link.withdraw4_loop self.addresses_len at_ self.addresses.to_slice) 4 := by
      apply (Link.withdraw4_loop_storage_rounds_le self.addresses_len at_ self.addresses.to_slice).mono
      simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.addresses.property]
      scalar_tac
    apply (Bounded.bind (K₂ := D) shiftCost)
    intro shifted
    apply Bounded.bind_lift
    intro len _
    apply Bounded.bind_lift
    intro places' _
    apply (Bounded.bind (K₂ := 0) (Link.next_arp_configured_work
      { self with addresses := back places', addresses_len := len }))
    intro deadline
    exact Bounded.pure_le _ _

theorem Link.withdraw_first_address_decreases (self : ArrayLink) (address : U32)
    (next : ArrayLink) (cost : Nat) (nonempty : self.addresses_len.val > 0)
    (held : Array.index_usize self.addresses 0#usize = ok address)
    (run : (Link.address4 Mem self (.Withdraw address)).run = ok (next, cost)) :
    next.addresses_len.val < self.addresses_len.val := by
  have sliceRead : Slice.index_usize self.addresses.to_slice 0#usize = ok address := by
    obtain ⟨a, ha, av⟩ := Library.ok_of_spec
      (Array.index_usize_spec self.addresses 0#usize (by scalar_tac))
    obtain ⟨b, hb, bv⟩ := Library.ok_of_spec
      (Slice.index_usize_spec self.addresses.to_slice 0#usize (by
        simp [Slice.length, Array.val_to_slice, self.addresses.property]))
    have ab : a = b := by
      rw [av, bv]
      simp only [Array.val_to_slice]
    rw [ha] at held
    rw [hb, ← ab, Library.ok_inj held]
  have first : fictionet_layer_link.Link.place4 Mem self address = ok 0#usize := by
    unfold fictionet_layer_link.Link.place4
    rw [mem_addrs_ref, bind_ok]
    rw [fictionet_layer_link.Link.place4_loop]
    have positive : 0#usize < self.addresses_len := by scalar_tac
    rw [ite_eq_left positive, sliceRead, bind_ok, ite_eq_left rfl]
  have down := Link.address4.down Mem self (.Withdraw address)
  unfold Counted.Down at down
  have native := down next cost run
  change fictionet_layer_link.Link.withdraw4 Mem self address = ok next at native
  unfold fictionet_layer_link.Link.withdraw4 at native
  rw [first, bind_ok] at native
  have notEnd : 0#usize ≠ self.addresses_len := by scalar_tac
  rw [ite_eq_right notEnd] at native
  obtain ⟨⟨_, _⟩, _, native⟩ := Library.bind_ok_inv native
  obtain ⟨_, _, native⟩ := Library.bind_ok_inv native
  obtain ⟨len, countRun, native⟩ := Library.bind_ok_inv native
  have value := Counted.uscalar_sub_ok countRun
  iterate 2 obtain ⟨_, _, native⟩ := Library.bind_ok_inv native
  have eq := Library.ok_inj native
  subst next
  dsimp only
  scalar_tac

end fictionet_layer_link.Counted
