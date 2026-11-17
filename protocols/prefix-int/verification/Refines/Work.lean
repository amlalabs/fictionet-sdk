module

public import Refines.Reader

@[expose] public section

set_option autoImplicit false

/-! Work of the concrete prefix-integer decoder. Charges count scalar
operations, record field writes, and branches in the translated helpers.
All arithmetic is on U8/U32/U64/Usize, with checked shifts and addition.
There is no search or allocation inside a byte transition. The only loop
walks the caller's slice once. These are source-operation costs, not a rustc
instruction count or a claim about an arbitrary `Interface.Reader`.
-/

open Aeneas Aeneas.Std Result
open fictionet_proto_prefix_int
open CodecInputProofs

namespace PrefixIntRefines.Work

def added (state : prefix_int.Integer) (digit : U64) : Nat :=
  1 + if digit = 0#u64 then 1 else
    1 + if state.shift >= 64#u32 then 1 else
      2 + if digit.val > (2 ^ 64 - 1) / 2 ^ state.shift.val then 1 else 3

theorem added_bound (state : prefix_int.Integer) (digit : U64) : added state digit ≤ 8 := by
  unfold added
  split
  · omega
  · split
    · omega
    · split <;> omega

/-- Prefix-size clamping and mask construction take at most seven scalar
operations; the charge includes all paths in `prefix_size` and `mask`. -/
noncomputable def first (state : prefix_int.Integer) (byte : U8) : Nat :=
  7 + 5 + match (prefix_int.mask state.prefix).match with
    | .ok mask =>
        if (byte &&& mask).val > state.max_value.val then 3 else
          1 + if byte &&& mask < mask then 3 else
            1 + if state.max_octets < 2#usize then 3 else 3
    | _ => 1

theorem first_bound (state : prefix_int.Integer) (byte : U8) : first state byte ≤ 20 := by
  unfold first
  split
  · split
    · norm_num
    · split
      · norm_num
      · split <;> norm_num
  · norm_num

noncomputable def group (state : prefix_int.Integer) (byte : U8) : Nat :=
  6 + added state (core.convert.num.FromU64U8.from (byte &&& 127#u8)) +
    match (prefix_int.Integer.added state
        (core.convert.num.FromU64U8.from (byte &&& 127#u8))).match with
    | .ok (some value) =>
        if value > state.max_value then 3 else
          2 + if byte &&& 128#u8 = 0#u8 then 3 else
            2 + if (core.num.Usize.saturating_add state.octets 1#usize) >= state.max_octets then 3 else
              1 + if state.shift < 64#u32 then 3 else 1
    | _ => 3

theorem group_bound (state : prefix_int.Integer) (byte : U8) : group state byte ≤ 24 := by
  have helper := added_bound state (core.convert.num.FromU64U8.from (byte &&& 127#u8))
  unfold group
  split
  · split
    · norm_num at *; omega
    · split
      · norm_num at *; omega
      · split
        · norm_num at *; omega
        · split <;> norm_num at * <;> omega
  · norm_num at *; omega

noncomputable def byte (state : prefix_int.Integer) (input : U8) : Nat :=
  1 + match state.phase with
    | .Prefix => first state input
    | .Rest => group state input
    | .Done => 1

theorem byte_bound (state : prefix_int.Integer) (input : U8) : byte state input ≤ 25 := by
  have prefixCost := first_bound state input
  have restCost := group_bound state input
  cases phase : state.phase <;> simp only [byte, phase] <;> omega

/-- The charged byte transition is the actual translated Rust function. -/
theorem byte_with_work (state : prefix_int.Integer) (input : U8) :
    prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte state input = ok (byteF state input) ∧
      byte state input ≤ 25 :=
  ⟨byte_eq' state input, byte_bound state input⟩

noncomputable def run (state : prefix_int.Integer) : List U8 → Nat
  | [] => 2
  | input :: rest =>
      if fullF state then 3 else byte state input + 6 + run (byteF state input) rest

theorem run_bound (state : prefix_int.Integer) (input : List U8) :
    run state input ≤ 31 * input.length + 3 := by
  induction input generalizing state with
  | nil => simp [run]
  | cons input rest ih =>
      have head := byte_bound state input
      have tail := ih (byteF state input)
      simp only [run, List.length_cons]
      split <;> omega

/-- The actual translated slice loop terminates, processes a prefix of the
slice, and its source-operation work is linear even in an arbitrary state.
No decoder-correctness premise is used as a cost assumption. -/
theorem slice_with_work (state : prefix_int.Integer) (input : Slice U8) :
    (∃ used after, prefix_int.Integer.Insts.Fictionet_codecParseBytewise.run state input =
      ok (used, after) ∧ used.val ≤ input.val.length ∧
      feed fullF byteF state (input.val.take used.val) = (after, [])) ∧
    run state input.val ≤ 31 * input.val.length + 3 := by
  obtain ⟨used, after, executes, _, bounded, meaning⟩ :=
    run_loop_feed input input.val.length state 0#usize (by simp) (by simp)
  refine ⟨⟨used, after, executes, bounded, ?_⟩, run_bound state input.val⟩
  simpa using meaning

#print axioms byte_with_work
#print axioms slice_with_work

end PrefixIntRefines.Work
