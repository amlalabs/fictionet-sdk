import FictionetLayerIpCounted.v4_source_routed_loop
import FictionetLayerIpCounted.v6_packet_payload_len_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of scans whose index increment is computed at each round

The measure is remaining input length. The terminal flag makes its
corresponding call constant, even without changing the index. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem v4.source_routed_loop_rounds_le (options : Slice U8) (j : Usize) :
    Bounded (v4.source_routed_loop options j) ((Slice.len options).val - j.val) := by
  generalize hk : (Slice.len options).val - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [v4.source_routed_loop]
    bound_ite
    · rename_i h
      have IH : ∀ nxt, j.val < nxt.val →
          Bounded (v4.source_routed_loop options nxt) ((Slice.len options).val - nxt.val) :=
        fun nxt hn => ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done_split
    · bound_done

theorem v6.packet_payload_len_loop_rounds_le (p : Slice U8) (j stop result : Usize)
    (finished : Bool) :
    Bounded (v6.packet_payload_len_loop p j stop result finished) (stop.val - j.val) := by
  generalize hk : stop.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j result finished with
  | _ k ih =>
    subst hk
    rw [v6.packet_payload_len_loop]
    bound_ite
    · rename_i h
      have hDone : ∀ r, Bounded (v6.packet_payload_len_loop p j stop r true) 0 := by
        intro r
        rw [v6.packet_payload_len_loop]
        bound_done
      have IH : ∀ nxt r f, j.val < nxt.val →
          Bounded (v6.packet_payload_len_loop p nxt stop r f) (stop.val - nxt.val) :=
        fun nxt r f hn => ih _ (by scalar_tac) nxt r f rfl
      clear ih
      bound_done_split
    · bound_done

end fictionet_layer_ip.Counted
