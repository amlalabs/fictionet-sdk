import FictionetProtoTcpCounted.segment_put_options_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import ProtoTcpWork.Put32

/-! # Rounds of `segment.put_options_loop`

One SACK block a round below `count`: the round and two `put32`s (`6`
each), at most `13` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

theorem segment.put_options_loop_rounds_le (bytes : Slice Std.U8) (a : Array segment.SackBlock
    4#usize) («at» : Std.Usize) (count : Std.Usize) (block : Std.Usize) :
    Bounded (segment.put_options_loop bytes a «at» count block) (((count).val - block.val) *
        13) := by
  generalize hk : (count).val - block.val = k
  induction k using Nat.strong_induction_on generalizing bytes a «at» block with
  | _ k ih =>
  subst hk
  rw [segment.put_options_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next block (count) (by scalar_tac)
    have IH : ∀ bytes a «at», Bounded (segment.put_options_loop bytes a «at» count nxt)
        (((count).val - nxt.val) * 13) :=
      fun bytes a «at» => ih _ (by scalar_tac) bytes a «at» nxt rfl
    have put := segment.put32_work
    clear ih
    bound_done
  · bound_done

end fictionet_proto_tcp.Counted
