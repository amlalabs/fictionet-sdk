import CoreProofs.Lemmas.Loop.For
import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Lemmas.StackStorageSliceVec
import StackProofs.Top.Glue.PollStandardStackCopy

/-! # The addresses the stack reads for UDP are those that IP has

Both have room for four of a family. The places left are zero. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {s : stackOn! lm im}

/-- The first `at_` places of a list, once read: the addresses of the first `len` rows of the table, and zero. -/
private def Listed {A C : Type} (zero : A) (address : C → A) (table : Array C 4#usize) (len at_ : Nat) (list : Array A 4#usize) :
    Prop := ∀ i < 4, list.val[i]? = if i < at_ ∧ i < len then table.val[i]?.map address else some zero

/-- One turn of the loop, for one family. -/
private theorem listed_next {A C : Type} {zero : A} {len at_ : Usize} (address : C → A) {table : Array C 4#usize}
    {list next : Array A 4#usize}
    (run : (if at_ < len then do
      let places ← (Array.Insts.CoreConvertAsRefSlice C 4#usize).as_ref table
      let c ← Slice.index_usize places at_
      Array.update list at_ (address c) else ok list) = ok next) (within : at_.val < 4)
    (done : Listed zero address table len.val at_.val list) :
    Listed zero address table len.val (at_.val + 1) next := by
  intro i four
  have done := done i four
  split at run
  · rename_i inside
    replace inside : at_.val < len.val := inside
    simp only [StackEffect.read_held] at run
    obtain ⟨c, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, again, rfl⟩ := Library.ok_of_spec (Array.index_usize_spec table at_ (by simpa using within))
    obtain rfl := Library.ok_inj (read.symm.trans again)
    obtain ⟨_, wrote, rfl⟩ := Library.ok_of_spec (Array.update_spec list at_ (address _) (by simpa using within))
    obtain rfl := Library.ok_inj (run.symm.trans wrote)
    by_cases here : i = at_.val
    · subst here; simp [within, inside]
    · rw [Std.Array.set_val_eq, List.getElem?_set_ne (Ne.symm here), done]
      exact if_congr (by omega) rfl rfl
  · rename_i past
    replace past : ¬ at_.val < len.val := past
    cases Library.ok_inj run
    exact done.trans (if_congr (by omega) rfl rfl)

private theorem all_addresses_loop_lists {v4 : Array U32 4#usize} {v6 : Array U128 4#usize} {at_ : Usize}
    {lists : Array U32 4#usize × Array U128 4#usize}
    (run : Stack.all_addresses_loop lm.mem im.mem s.ip.host v4 v6 at_ = ok lists)
    (done4 : Listed 0#u32 (·.address) s.ip.host.v4 s.ip.host.v4_len.val at_.val v4)
    (done6 : Listed 0#u128 (·.address) s.ip.host.v6 s.ip.host.v6_len.val at_.val v6) :
    ∃ last ≥ 4, Listed 0#u32 (·.address) s.ip.host.v4 s.ip.host.v4_len.val last lists.1 ∧
      Listed 0#u128 (·.address) s.ip.host.v6 s.ip.host.v6_len.val last lists.2 := by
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
    · exact listed_next (fun c : fictionet_layer_ip.Cidr4 => c.address) four inside done4
    · exact listed_next (fun c : fictionet_layer_ip.Cidr6 => c.address) six inside done6
  · rename_i past
    cases Library.ok_inj run
    exact ⟨_, room ▸ Nat.le_of_not_lt past, done4, done6⟩

private theorem Listed.mem_iff {A C : Type} {zero : A} {address : C → A} {table : Array C 4#usize} {len last : Nat}
    {list : Array A 4#usize} (listed : Listed zero address table len last list) (all : 4 ≤ last) {a : A} (nonzero : a ≠ zero) :
    a ∈ list.val ↔ ∃ c ∈ table.val.take len, address c = a := by
  have length : table.val.length = 4 := table.property
  constructor
  · intro among
    obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp among
    have four : i < 4 := (List.getElem?_eq_some_iff.mp here).1.trans_eq list.property
    rw [listed i four] at here
    split at here
    · rename_i inside
      obtain ⟨c, there, is⟩ := Option.map_eq_some_iff.mp here
      exact ⟨c, List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_take_of_lt inside.2, there]⟩, is⟩
    · exact absurd (Option.some.inj here).symm nonzero
  · rintro ⟨c, among, rfl⟩
    obtain ⟨i, within, rfl⟩ := List.mem_take_iff_getElem.mp among
    obtain ⟨inside, four⟩ := Nat.lt_min.mp within
    rw [length] at four
    refine List.mem_of_getElem? ((listed i four).trans ?_)
    rw [ite_eq_left ⟨by omega, inside⟩, List.getElem?_eq_getElem (four.trans_eq length.symm)]
    rfl

/-- **The addresses read for UDP**, but for zero, are those of IP's tables, and UDP takes others when IP does. -/
theorem all_addresses_lists {addresses : StackEffect.StorageSliceVec.UdpAddresses}
    (run : Stack.all_addresses lm.mem im.mem s = ok addresses) :
    (∀ a ≠ 0#u32, a ∈ addresses.v4.val ↔ ∃ c ∈ s.ip.host.v4.val.take s.ip.host.v4_len.val, c.address = a) ∧
      (∀ a ≠ 0#u128, a ∈ addresses.v6.val ↔ ∃ c ∈ s.ip.host.v6.val.take s.ip.host.v6_len.val, c.address = a) ∧
      addresses.any_ip = s.ip.host.config.any_ip := by
  unfold Stack.all_addresses at run
  obtain ⟨_, loop, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, setting, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj setting
  cases Library.ok_inj run
  have zeros {A : Type} (zero : A) (i : Nat) (four : i < 4) : (Array.repeat 4#usize zero).val[i]? = some zero := by
    rw [Array.repeat_val]; exact List.getElem?_replicate_of_lt four
  obtain ⟨_, all, four, six⟩ := all_addresses_loop_lists loop (fun i four => by simpa using zeros _ i four)
    (fun i four => by simpa using zeros _ i four)
  exact ⟨fun _ => four.mem_iff all, fun _ => six.mem_iff all, rfl⟩

/-- **The sources read for UDP**, but for zero, are addresses of IP's tables. -/
theorem first_addresses_held {sources : U32 × U128} (run : Stack.first_addresses lm.mem im.mem s = ok sources) :
    (sources.1 ≠ 0#u32 → ∃ c ∈ s.ip.host.v4.val.take s.ip.host.v4_len.val, c.address = sources.1) ∧
      (sources.2 ≠ 0#u128 → ∃ c ∈ s.ip.host.v6.val.take s.ip.host.v6_len.val, c.address = sources.2) := by
  have first {C : Type} {table : Array C 4#usize} {len : Usize} {c : C} (some_ : 0#usize < len)
      (read : Array.index_usize table 0#usize = ok c) : c ∈ table.val.take len.val := by
    obtain ⟨_, again, rfl⟩ := Library.ok_of_spec (Array.index_usize_spec table 0#usize (by simp))
    obtain rfl := Library.ok_inj (read.symm.trans again)
    exact List.mem_iff_getElem?.mpr ⟨0, (List.getElem?_take_of_lt (show 0 < len.val from some_)).trans (by simp)⟩
  unfold Stack.first_addresses at run
  simp only [StackEffect.read_held] at run
  obtain ⟨four, read4, run⟩ := Library.bind_ok_inv run
  have held4 : four ≠ 0#u32 → ∃ c ∈ s.ip.host.v4.val.take s.ip.host.v4_len.val, c.address = four := by
    split at read4
    · rename_i some_
      obtain ⟨c, read, is⟩ := Library.bind_ok_inv read4
      exact fun _ => ⟨c, first some_ read, Library.ok_inj is⟩
    · exact fun nonzero => absurd (Library.ok_inj read4).symm nonzero
  split at run
  · rename_i some_
    obtain ⟨c, read, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨held4, fun _ => ⟨c, first some_ read, rfl⟩⟩
  · cases Library.ok_inj run
    exact ⟨held4, fun nonzero => absurd rfl nonzero⟩

#print axioms all_addresses_lists
#print axioms first_addresses_held

end StackGlue.Poll
