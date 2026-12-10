import FictionetLayerIpCounted.v6_has_fragment_header_loop
import IpWork.Loops.ChainScans
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Bound for a variable-width list scan -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

private theorem usize_mul_ok {a b c : Usize} (h : a * b = ok c) :
    c.val = a.val * b.val := by
  have hs := UScalar.mul_equiv a b
  change UScalar.mul a b = ok c at h
  rw [h] at hs
  exact hs.2.1

theorem v6.has_fragment_header_loop_rounds_le (payload : Slice U8) (next : U8) (j : Usize) :
    Bounded (v6.has_fragment_header_loop payload next j)
      (((Slice.len payload).val - j.val) * 2 + 2) := by
  generalize hk : (Slice.len payload).val - j.val = k
  induction k using Nat.strong_induction_on generalizing next j with
  | _ k ih =>
    subst hk
    rw [v6.has_fragment_header_loop]
    have hindex := slice_index_lt payload
    have hmul := @usize_mul_ok
    have IH : ∀ n nxt, j.val < (Slice.len payload).val → j.val < nxt.val →
        Bounded (v6.has_fragment_header_loop payload n nxt)
          (((Slice.len payload).val - nxt.val) * 2 + 2) :=
      fun n nxt hlen hn => ih _ (by scalar_tac) n nxt rfl
    clear ih
    bound_done_split

end fictionet_layer_ip.Counted
