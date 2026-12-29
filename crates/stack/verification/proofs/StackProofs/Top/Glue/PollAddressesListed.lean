import CoreProofs.Lemmas.Loop.For
import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Lemmas.StackStorageSliceVec
import StackProofs.Top.Glue.PollStandardStackCopy

/-! # The addresses the stack reads for UDP are all that IP has

Both have room for four of a family. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {s : stackOn! lm im}

/-- One turn of the loop, for one family. -/
private theorem listed_next {A C : Type} {len at_ : Usize} (address : C → A) {table : Array C 4#usize}
    {list next : Array A 4#usize}
    (run : (if at_ < len then do
      let places ← (Array.Insts.CoreConvertAsRefSlice C 4#usize).as_ref table
      let c ← Slice.index_usize places at_
      Array.update list at_ (address c) else ok list) = ok next)
    (done : ∀ i < at_.val, i < len.val → list.val[i]? = table.val[i]?.map address) :
    ∀ i < at_.val + 1, i < len.val → next.val[i]? = table.val[i]?.map address := by
  intro i upto inside
  split at run
  · simp only [StackEffect.read_held] at run
    obtain ⟨c, read, run⟩ := Library.bind_ok_inv run
    have within : at_.val < 4 := by
      by_contra past
      rw [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_none (by simp; omega)] at read
      simp at read
    obtain ⟨_, again, rfl⟩ := Library.ok_of_spec (Array.index_usize_spec table at_ (by simpa using within))
    obtain rfl := Library.ok_inj (read.symm.trans again)
    obtain ⟨_, wrote, rfl⟩ := Library.ok_of_spec (Array.update_spec list at_ (address _) (by simpa using within))
    obtain rfl := Library.ok_inj (run.symm.trans wrote)
    by_cases here : i = at_.val
    · subst here; simp [within]
    · rw [Std.Array.set_val_eq, List.getElem?_set_ne (Ne.symm here)]
      exact done i (by omega) inside
  · rename_i past
    cases Library.ok_inj run
    exact done i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ upto) (by rintro rfl; exact past inside)) inside

private theorem all_addresses_loop_lists {v4 : Array U32 4#usize} {v6 : Array U128 4#usize} {at_ : Usize}
    {lists : Array U32 4#usize × Array U128 4#usize}
    (run : Stack.all_addresses_loop lm.mem im.mem s.ip.host v4 v6 at_ = ok lists)
    (done4 : ∀ i < at_.val, i < s.ip.host.v4_len.val → v4.val[i]? = s.ip.host.v4.val[i]?.map (·.address))
    (done6 : ∀ i < at_.val, i < s.ip.host.v6_len.val → v6.val[i]? = s.ip.host.v6.val[i]?.map (·.address)) :
    (∀ i < 4, i < s.ip.host.v4_len.val → lists.1.val[i]? = s.ip.host.v4.val[i]?.map (·.address)) ∧
      ∀ i < 4, i < s.ip.host.v6_len.val → lists.2.val[i]? = s.ip.host.v6.val[i]?.map (·.address) := by
  generalize left : 4 - at_.val = n
  induction n using Nat.strong_induction_on generalizing v4 v6 at_ with
  | _ n ih =>
  subst left
  have room : fictionet_layer_udp.memory.ADDRESSES.val = 4 := by unfold fictionet_layer_udp.memory.ADDRESSES; rfl
  rw [Stack.all_addresses_loop.eq_def] at run
  split at run
  · rename_i more
    have inside : at_.val < 4 := room ▸ (show at_.val < fictionet_layer_udp.memory.ADDRESSES.val from more)
    obtain ⟨_, four, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, six, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, added, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, again, value⟩ := Loop.loopIndex_next at_ 4#usize inside
    obtain rfl := Library.ok_inj (added.symm.trans again)
    refine ih _ (by omega) run ?_ ?_ rfl <;> rw [value]
    · exact listed_next (fun c : fictionet_layer_ip.Cidr4 => c.address) four done4
    · exact listed_next (fun c : fictionet_layer_ip.Cidr6 => c.address) six done6
  · rename_i past
    have : 4 ≤ at_.val := room ▸ Nat.le_of_not_lt past
    cases Library.ok_inj run
    exact ⟨fun i four => done4 i (by omega), fun i four => done6 i (by omega)⟩

private theorem listed_mem {A C : Type} {len : Nat} {address : C → A} {table : Array C 4#usize} {list : Array A 4#usize}
    (listed : ∀ i < 4, i < len → list.val[i]? = table.val[i]?.map address) {c : C} (among : c ∈ table.val.take len) :
    address c ∈ list.val := by
  obtain ⟨i, within, rfl⟩ := List.mem_take_iff_getElem.mp among
  obtain ⟨inside, four⟩ := Nat.lt_min.mp within
  exact List.mem_of_getElem? ((listed i (by simpa using four) inside).trans (by rw [List.getElem?_eq_getElem four]; rfl))

theorem all_addresses_lists {addresses : StackEffect.StorageSliceVec.UdpAddresses}
    (run : Stack.all_addresses lm.mem im.mem s = ok addresses) :
    (∀ c ∈ s.ip.host.v4.val.take s.ip.host.v4_len.val, c.address ∈ addresses.v4.val) ∧
      ∀ c ∈ s.ip.host.v6.val.take s.ip.host.v6_len.val, c.address ∈ addresses.v6.val := by
  unfold Stack.all_addresses at run
  obtain ⟨_, loop, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨four, six⟩ := all_addresses_loop_lists loop (by simp) (by simp)
  exact ⟨fun _ among => listed_mem four among, fun _ among => listed_mem six among⟩

#print axioms all_addresses_lists

end StackGlue.Poll
