import FictionetProtoTcpCounted.segment_be64_in
import CoreProofs.Lemmas.CountedBound
import FictionetProtoTcpCounted.segment_sack_blocks_loop

/-! # Rounds of `segment.sack_blocks_loop`

One eight-octet block a round while `at + 8 ≤ end`, so `(end - at) / 8`
rounds; a round reads the block (`be64_in`) while fewer than four are kept. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

theorem segment.sack_blocks_loop_rounds_le (summary : segment.Summary) (area : Slice Std.U8)
    («end» : Std.Usize) («at» : Std.Usize) :
    Bounded (segment.sack_blocks_loop summary area «end» «at»)
      (((«end».val - «at».val) / 8) * (1 + segment.be64_in.cost)) := by
  generalize hk : «end».val - «at».val = k
  induction k using Nat.strong_induction_on generalizing summary «at» with
  | _ k ih =>
  subst hk
  have IH : ∀ s (j : Std.Usize), «at».val < j.val → j.val ≤ «end».val →
      Bounded (segment.sack_blocks_loop s area «end» j)
        (((«end».val - j.val) / 8) * (1 + segment.be64_in.cost)) :=
    fun s j hj hje => ih _ (by scalar_tac) s j rfl
  clear ih
  rw [segment.sack_blocks_loop]
  bound_done

end fictionet_proto_tcp.Counted
