import FictionetCoreCounted.siphash_key_word
import CoreWork.EndpointsPutAddress
import CoreWork.SiphashSiphash24
import FictionetCoreCounted.endpoints_endpoint_4tuple_hash
import FictionetCoreCounted.siphash_fold_key

/-! # The work of `endpoints.endpoint_4tuple_hash`

The key folded, then two IPv4 ends hashed in two blocks, two IPv6 ends in
five, and mixed ends written out (two addresses, two ports, at most 40
octets) and hashed: the same bound for every input. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace CoreWork

/-- A prefix of an array is no longer than the array. -/
theorem len_array_index_range_to {T : Type} {N : Usize} (a : Array T N)
    (r : core.ops.range.RangeTo Usize) (x : Slice T)
    (h : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice T)) a r = ok x) : x.length ≤ N.val := by
  have h' := (Counted.len_index_range_to (s := a.to_slice) h).2
  have hl := (Counted.len_index_range_to (s := a.to_slice) h).1
  have : a.to_slice.length = N.val := by simp [Array.to_slice, Slice.length]
  omega

end CoreWork

namespace fictionet_core.Counted

/-- The hash of two ends: at most a 40-octet message hashed. -/
theorem endpoints.endpoint_4tuple_hash.work (key : Array U8 32#usize) (domain : U8)
    («local» : addresses.Address) (local_port : U16) (remote : addresses.Address)
    (remote_port : U16) :
    Bounded (endpoints.endpoint_4tuple_hash key domain «local» local_port remote remote_port)
      (1 + siphash.fold_key.cost + siphash.siphash24_2blocks.cost +
        siphash.siphash24_5blocks.cost +
        2 * (1 + 5 * endpoints.put_address_loop0.body.cost +
          17 * endpoints.put_address_loop1.body.cost) + 2 * endpoints.put_port.cost +
        (1 + siphash.init.cost + 41 * (siphash.siphash24_loop0.body.cost +
          siphash.siphash24_loop1.body.cost) + siphash.compress.cost + siphash.finalize.cost)) := by
  have hL : ∀ (a : Array U8 40#usize) (r : core.ops.range.RangeTo Usize) (x : Slice U8),
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a r = ok x → x.length ≤ 40 :=
    fun a r x h => by have := CoreWork.len_array_index_range_to a r x h; simpa using this
  unfold endpoints.endpoint_4tuple_hash
  bound_walk
  bound_prep
  all_goals scalar_tac

end fictionet_core.Counted
