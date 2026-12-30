import StackProofs.Acceptance.OnMemory
import IpLayer.Top.HostAddresses
import StackProofs.Effect.AddressCount
import StackProofs.Top.Glue.PollEntryNativeConfigureStages

/-! # Why `Stack::configure` refuses

`native_configure_refused`: `Stack::configure` answers no only when one of the addresses it was given,
the first `n4` and `n6` of the two lists, is one no host may hold (`NotForHosts4`, `NotForHosts6`). -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The addresses `Stack::configure` reads of a list are its first `n`. -/
private theorem configure_front {α : Type} {addrs : Array α 8#usize} {n len : Usize} {asked : Slice α}
    (count : address_count n = ok len)
    (front : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) addrs { «end» := len } = ok asked) :
    asked.val = addrs.val.take n.val := by
  have size : addrs.val.length = 8 := addrs.property
  have count := StackEffect.address_count_val count
  obtain ⟨sl, run, value, _⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := len } (Array.to_slice addrs)
      (by simp [Array.to_slice, Slice.length]; omega))
  have same : sl = asked := Library.ok_inj (run.symm.trans front)
  have taken : asked.val = addrs.val.take len.val := by
    rw [← same]
    simpa [List.slice, Array.val_to_slice] using value
  rw [taken]
  by_cases less : n.val ≤ 8
  · rw [count, Nat.min_eq_left less]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

/-- When `Stack::configure` answers no, IP's test of the addresses given answers no. -/
theorem native_configure_tested {before out : stackOn! lm im} {addrs4 : Array Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (ran : Stack.configure lm.mem im.mem before addrs4 n4 addrs6 n6 routing = ok (false, out)) :
    ∃ asked4 asked6, asked4.val = addrs4.val.take n4.val ∧ asked6.val = addrs6.val.take n6.val ∧
      Ip.addrs_valid (StackEffect.Tx.ipMem im) asked4 asked6 = ok false := by
  obtain ⟨_, _, asked4, asked6, count4, count6, front4, front6, refused⟩ := stack_configure_refused_addresses ran
  exact ⟨asked4, asked6, configure_front count4 front4, configure_front count6 front6, refused⟩

/-- `Stack::configure` answers no only when an address given is one no host may hold. -/
theorem native_configure_refused {before out : stackOn! lm im} {addrs4 : Array Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (ran : Stack.configure lm.mem im.mem before addrs4 n4 addrs6 n6 routing = ok (false, out)) :
    (∃ c ∈ addrs4.val.take n4.val, IpLayerTop.NotForHosts4 (addrs4.val.take n4.val) c) ∨
      ∃ c ∈ addrs6.val.take n6.val, IpLayerTop.NotForHosts6 c := by
  obtain ⟨asked4, asked6, same4, same6, refused⟩ := native_configure_tested ran
  obtain ⟨answer, valid, why⟩ := IpLayerTop.addrs_valid_answers (StackEffect.Tx.ipMem im) asked4 asked6
  obtain rfl := Library.ok_inj (valid.symm.trans refused)
  rw [same4, same6] at why
  exact why.mp rfl

#print axioms native_configure_tested
#print axioms native_configure_refused

end StackGlue.Poll
