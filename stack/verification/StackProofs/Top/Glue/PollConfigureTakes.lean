import IpLayer.Top.HostAddresses
import StackProofs.Effect.ArrayPrefix
import StackProofs.Effect.AddressCount
import StackProofs.Top.Glue.PollEntryNativeConfigureStages

/-! # Which addresses a configuration takes

`Stack.configure` refuses the addresses that no host may hold, and nothing else. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- `Stack.configure` reads the first places of a list, at most all eight. -/
private theorem front_val {α : Type} {values : Array α 8#usize} {n len : Usize} {front : Slice α} (count : address_count n = ok len)
    (read : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice α)) values
      { «end» := len } = ok front) : front.val = values.val.take n.val := by
  have size : values.val.length = 8 := values.property
  rw [StackEffect.prefix_val read, StackEffect.address_count_val count, ← List.take_take, List.take_of_length_le (i := 8) (by simp [size])]

theorem native_configure_takes {R MB : Usize} {before out : Stack R MB} {v4 : Array Cidr4 8#usize} {n4 : Usize}
    {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : given.Routing} {answer : Bool}
    (ran : Stack.configure before v4 n4 v6 n6 routing = ok (answer, out)) :
    answer = true ↔ (∀ c ∈ v4.val.take n4.val, ¬ IpLayerTop.NotForHosts4 (v4.val.take n4.val) c) ∧
      ∀ c ∈ v6.val.take n6.val, ¬ IpLayerTop.NotForHosts6 c := by
  have ⟨_, _, _, _, count4, count6, read4, read6, valid⟩ : ∃ len4 len6 front4 front6, address_count n4 = ok len4 ∧
      address_count n6 = ok len6 ∧
      core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Cidr4)) v4
        { «end» := len4 } = ok front4 ∧
      core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Cidr6)) v6
        { «end» := len6 } = ok front6 ∧
      Ip.addrs_valid (ipMem R MB) front4 front6 = ok answer := by
    cases answer with
    | false => exact stack_configure_refused_addresses ran
    | true =>
      obtain ⟨stages⟩ := Stack_configure_native_stages ran
      exact ⟨_, _, _, _, stages.length4, stages.length6, stages.prefix4, stages.prefix6, stages.valid⟩
  obtain ⟨_, answered, refuses⟩ := IpLayerTop.addrs_valid_answers (ipMem R MB) _ _
  obtain rfl := Library.ok_inj (valid.symm.trans answered)
  rw [← front_val count4 read4, ← front_val count6 read6, ← Bool.not_eq_false, refuses]
  push Not
  rfl

#print axioms native_configure_takes

end StackGlue.Poll
