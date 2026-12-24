import LinkWork.AddressCalls
import LinkWork.Loops.DropOwedArp
import LinkLayer.Top.Address4

/-! # Work and length preservation for configured address withdrawal -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.drop_owed_arp_configured_work (self : ArrayLink) (address : U32)
    (N : Nat) (held : self.owed_len.val ≤ N) :
    Bounded (Link.drop_owed_arp Mem self address) (2 + N * (9 + 3 * N)) := by
  unfold Link.drop_owed_arp
  rw [show 2 + N * (9 + 3 * N) = 1 + (1 + N * (9 + 3 * N)) by omega]
  apply Bounded.bind_tick
  apply Bounded.bind_storage
  intro rows _
  have loop := (Link.drop_owed_arp_loop_rounds_le Mem self address (Slice.len rows)
    0#usize held).mono (show (self.owed_len.val - (0#usize).val) * (9 + 3 * N) ≤ N * (9 + 3 * N) by
      exact Nat.mul_le_mul_right _ (by omega))
  apply Bounded.bind (K₂ := 0) loop
  intro result
  exact Bounded.pure_le _ _

/-- The work of withdrawing an IPv4 address with at most `N` frames owed: the frames are looked at for the replies
that claim it, the addresses behind it move up, and the ARP timer is found again. -/
noncomputable def Link.withdraw4Work (N : Nat) : Nat :=
  1 + (1 + ((2 + N * (9 + 3 * N)) + (6 + (1 + (5 +
    (1 + (Link.neighbours_len.cost + 8 * (2 + pending.cost + spaced_from.cost + Link.ready_at.cost))))))))

theorem Link.withdraw4_configured_work (self : ArrayLink) (address : U32) (N : Nat) (held : self.owed_len.val ≤ N) :
    Bounded (Link.address4 Mem self (.Withdraw address)) (Link.withdraw4Work N) := by
  unfold Link.withdraw4Work Link.address4
  apply Bounded.bind_tick
  unfold Link.withdraw4
  apply Bounded.bind_tick
  apply (Bounded.bind (Link.drop_owed_arp_configured_work self address N held))
  intro left
  apply (Bounded.bind (Link.place4_configured_work left address))
  intro at_
  bound_ite
  · exact Bounded.pure_le _ _
  · apply Bounded.bind_storage
    intro pair read
    rcases pair with ⟨places, back⟩
    change Array.Insts.CoreConvertAsMutSlice.as_mut left.addresses = ok (places, back) at read
    rw [array_as_mut_eq] at read
    have eq := (Library.ok_pair_inj read).1
    subst places
    dsimp only
    apply (Bounded.bind (close_up_configured_work left.addresses at_ left.addresses_len))
    intro shifted
    apply Bounded.bind_lift
    intro len _
    apply Bounded.bind_lift
    intro places _
    apply (Bounded.bind (K₂ := 0) (Link.next_arp_configured_work
      { left with addresses := back places, addresses_len := len }))
    intro deadline
    exact Bounded.pure_le _ _

/-- Withdrawing a held address leaves the link one address fewer, and no more frames owed. -/
theorem Link.withdraw_address_decreases (self : ArrayLink) (at_ : Usize) (address : U32)
    (next : ArrayLink) (cost : Nat) (active : at_.val < self.addresses_len.val)
    (held : Array.index_usize self.addresses at_ = ok address)
    (run : (Link.address4 Mem self (.Withdraw address)).run = ok (next, cost)) :
    next.addresses_len.val < self.addresses_len.val ∧ next.owed_len.val ≤ self.owed_len.val := by
  refine LinkAddress4.withdraw_shortens (List.mem_iff_getElem?.mpr ⟨at_.val, ?_⟩)
    ((Link.address4.erase Mem self (.Withdraw address) next).mpr ⟨cost, run⟩)
  rw [List.getElem?_take_of_lt active]
  unfold Array.index_usize at held
  split at held
  · simp at held
  · rename_i read
    exact read.trans (congrArg some (Library.ok_inj held))

end fictionet_layer_link.Counted
