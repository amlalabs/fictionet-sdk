import FictionetProtoTcpCounted.segment_options_received_general_loop
import CoreProofs.Lemmas.CountedBound
import ProtoTcpWork.Record

/-! # Rounds of `segment.options_received_general_loop`

A round moves past one option: a NOP's one octet, or an option of
`length ≥ 2` octets whose record reads at most `(length - 2) / 8` SACK
blocks. Each octet of the area is charged
`4 + wrong_length.cost + be16_in.cost + 2 * be64_in.cost` steps, which covers a round's
work over the octets it moves past. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

theorem segment.options_received_general_loop_rounds_le (area : Slice Std.U8)
    (summary : segment.Summary) («at» : Std.Usize) :
    Bounded (segment.options_received_general_loop area summary «at»)
      (((Slice.len area).val - «at».val) * (4 + segment.wrong_length.cost + segment.be16_in.cost +
          2 * segment.be64_in.cost)) := by
  generalize hk : (Slice.len area).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing summary «at» with
  | _ k ih =>
  subst hk
  have IH : ∀ s (j : Std.Usize), «at».val < j.val → j.val ≤ (Slice.len area).val →
      Bounded (segment.options_received_general_loop area s j)
        (((Slice.len area).val - j.val) * (4 + segment.wrong_length.cost + segment.be16_in.cost + 2
            * segment.be64_in.cost)) :=
    fun s j hj hje => ih _ (by scalar_tac) s j rfl
  have record := segment.record_work_of
  clear ih
  rw [segment.options_received_general_loop]
  bound_done

end fictionet_proto_tcp.Counted
