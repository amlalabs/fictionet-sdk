import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerIpCounted.reasm_shift_loop

/-! # Work of moving octets within the reassembly memory -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem reasm.shift_loop_rounds_le (octets : Slice U8) (from_ to_ len moved : Usize) :
    Bounded (reasm.shift_loop octets from_ to_ len moved) (len.val - moved.val) := by
  generalize hk : len.val - moved.val = k
  induction k using Nat.strong_induction_on generalizing octets moved with
  | _ k ih =>
    subst hk
    rw [reasm.shift_loop]
    have IH : ∀ octets nxt, moved + 1#usize = ok nxt → moved < len →
        Bounded (reasm.shift_loop octets from_ to_ len nxt) (len.val - nxt.val) := by
      intro octets nxt hnxt hlt
      have hv := Counted.uscalar_add_ok hnxt
      exact ih _ (by scalar_tac) octets nxt rfl
    clear ih
    bound_done_split

theorem reasm.shift.work (octets : Slice U8) (from_ to_ len : Usize) :
    Bounded (reasm.shift octets from_ to_ len) (1 + len.val) := by
  have rounds := reasm.shift_loop_rounds_le octets from_ to_ len 0#usize
  unfold reasm.shift
  bound_done

end fictionet_layer_ip.Counted
