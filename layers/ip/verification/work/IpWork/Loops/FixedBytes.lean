import FictionetProtoIpCounted.ipv6_be128_loop
import FictionetProtoIpCounted.ipv6_bounded
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetProtoIpCounted.ipv6_jumbo_value_loop

/-! # Bounds of fixed-width byte folds -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_ip.Counted

theorem ipv6.be128_loop_rounds_le (b : Slice U8) (start : Usize) (value : U128) (i : Usize) :
    Bounded (ipv6.be128_loop b start value i) (16 - i.val) := by
  generalize hk : 16 - i.val = k
  induction k using Nat.strong_induction_on generalizing value i with
  | _ k ih =>
    subst hk
    rw [ipv6.be128_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next i 16#usize (by scalar_tac)
      have IH : ∀ v, Bounded (ipv6.be128_loop b start v nxt) (16 - nxt.val) :=
        fun v => ih _ (by scalar_tac) v nxt rfl
      clear ih
      bound_done
    · bound_done

theorem ipv6.jumbo_value_loop_rounds_le (p : Slice U8) (start stop : Usize)
    (value : U32) (i : Usize) :
    Bounded (ipv6.jumbo_value_loop p start stop value i) ((4 - i.val) * 2) := by
  generalize hk : 4 - i.val = k
  induction k using Nat.strong_induction_on generalizing value i with
  | _ k ih =>
    subst hk
    rw [ipv6.jumbo_value_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next i 4#usize (by scalar_tac)
      have IH : ∀ v, Bounded (ipv6.jumbo_value_loop p start stop v nxt) ((4 - nxt.val) * 2) :=
        fun v => ih _ (by scalar_tac) v nxt rfl
      clear ih
      bound_done
    · bound_done

end fictionet_proto_ip.Counted
