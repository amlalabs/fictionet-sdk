import FictionetLayerTcpCounted.arrive_Conn_record_sack_recent_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `arrive.Conn.record_sack_recent_loop`

One index a round below the `4` places of the recent SACK starts: one step a
round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.record_sack_recent_loop_rounds_le (a : Array Std.U64 4#usize)
    (start : Std.U64) («end» : Std.U64) (next : Array Std.U64 4#usize) (out : Std.Usize)
    (i : Std.Usize) (len : Std.Usize) :
    Bounded (arrive.Conn.record_sack_recent_loop a start «end» next out i len)
      ((4 - i.val) * 1) := by
  generalize hk : 4 - i.val = k
  induction k using Nat.strong_induction_on generalizing next out i with
  | _ k ih =>
  subst hk
  rw [arrive.Conn.record_sack_recent_loop]
  bound_ite
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, h4⟩, -⟩ := h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next i 4#usize (by scalar_tac)
    have IH : ∀ next out, Bounded (arrive.Conn.record_sack_recent_loop a start «end» next out nxt
        len) ((4 - nxt.val) * 1) :=
      fun next out => ih _ (by scalar_tac) next out nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
