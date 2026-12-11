import FictionetProtoTcpCounted.segment_put_header_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `segment.put_header_loop`

One octet of `extra` a round: at most `1` step a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

theorem segment.put_header_loop_rounds_le (bytes : Slice Std.U8) (extra : Slice Std.U8)
    («end» : Std.Usize) («at» : Std.Usize) :
    Bounded (segment.put_header_loop bytes extra «end» «at») (((Slice.len extra).val - «at».val) *
        1) := by
  generalize hk : (Slice.len extra).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing bytes «at» with
  | _ k ih =>
  subst hk
  rw [segment.put_header_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (Slice.len extra) (by scalar_tac)
    have IH : ∀ bytes, Bounded (segment.put_header_loop bytes extra «end» nxt)
        (((Slice.len extra).val - nxt.val) * 1) :=
      fun bytes => ih _ (by scalar_tac) bytes nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_proto_tcp.Counted
