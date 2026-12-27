import FictionetProtoIpCounted.ipv6_at_least
import FictionetProtoIpCounted.ipv6_fragment_offset
import Ipv6Walk
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetProtoIpCounted.ipv6_chain_complete_loop
import FictionetProtoIpCounted.ipv6_fragment
import FictionetProtoIpCounted.ipv6_upper_size
import FictionetProtoIpCounted.ipv6_upper
import FictionetProtoIpCounted.ipv6_upper_skipping_ah
import FictionetProtoIpCounted.ipv6_walk_to_upper_loop

/-! # Work of chained list scans

The existing size specification supplies strict index progress. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace Counted

theorem slice_index_lt {T : Type _} (p : Slice T) (i : Usize) (x : T)
    (h : p.index_usize i = ok x) : i.val < (Slice.len p).val := by
  have hget : p.val[i.val]? = some x := by
    simp only [Slice.index_usize] at h
    split at h <;> simp_all
  rw [Slice.len_val]
  exact (List.getElem?_eq_some_iff.mp hget).1

end Counted

namespace fictionet_proto_ip.Counted

private theorem extension_advance (n l : U8) (size : Usize) (c : Nat)
    (h : (ipv6.extension_size n l).run = ok (size, c)) : 0 < size.val := by
  have he := (ipv6.extension_size.erase n l size).2 ⟨c, h⟩
  have hs := Ipv6Walk.extsize_spec n l
  rw [he, WP.spec_ok] at hs
  rw [hs]
  exact FictionetSpec.Ip.extSize_pos _ _

theorem ipv6.chain_complete_loop_rounds_le {R : Type _} (inst : ipv6.Recognizes R)
    (p : Slice U8) (stop : Usize) (next : U8) (j : Usize) :
    Bounded (ipv6.chain_complete_loop inst p stop next j) ((stop.val - j.val) * 20 + 20) := by
  generalize hk : stop.val - j.val = k
  induction k using Nat.strong_induction_on generalizing next j with
  | _ k ih =>
    subst hk
    rw [ipv6.chain_complete_loop]
    have hsize := extension_advance
    have IH : ∀ n nxt, j.val < stop.val → j.val < nxt.val →
        Bounded (ipv6.chain_complete_loop inst p stop n nxt)
          ((stop.val - nxt.val) * 20 + 20) :=
      fun n nxt hstop hnext => ih _ (by scalar_tac) n nxt rfl
    clear ih
    bound_done_split

theorem ipv6.walk_to_upper_loop_rounds_le (p : Slice U8) (odd : ipv6.OddAh) (next : U8) (j : Usize) :
    Bounded (ipv6.walk_to_upper_loop p odd next j) (((Slice.len p).val - j.val) * 20 + 20) := by
  generalize hk : (Slice.len p).val - j.val = k
  induction k using Nat.strong_induction_on generalizing next j with
  | _ k ih =>
    subst hk
    rw [ipv6.walk_to_upper_loop.eq_def]
    have hindex := slice_index_lt p
    have hsize := extension_advance
    have IH : ∀ n nxt, j.val < (Slice.len p).val → j.val < nxt.val →
        Bounded (ipv6.walk_to_upper_loop p odd n nxt) (((Slice.len p).val - nxt.val) * 20 + 20) :=
      fun n nxt hstop hnext => ih _ (by scalar_tac) n nxt rfl
    clear ih
    bound_done_split

end fictionet_proto_ip.Counted
