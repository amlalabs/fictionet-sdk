import FictionetEngineDnsCounted.responder_read_Turn
import ProtoDnsWork.Run

/-! # The work to read a query

The query is read once, and each turn reads up to the next question or record. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem responder.read.read_loop.short (q : Slice U8) (reader : fictionet_proto_dns.dns_message.ReadMessage) (query : responder.read.Query)
    (pos events : Usize) (ended : responder.read.Turn) (turns turn : Usize) :
    Bounded (responder.read.read_loop q reader query pos events ended turns turn) (340 * (turns.val - turn.val) + 463 * (q.len.val - pos.val)) := by
  generalize left : turns.val - turn.val = n
  induction n using Nat.strongRecOn generalizing reader query pos events ended turn with
  | ind n ih =>
  have reads (reader) (rest : Slice U8) :=
    fictionet_proto_dns.Counted.dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run.takes reader rest
  have left_over {rest c} (run : (if pos ≤ Slice.len q then
      (liftM (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) q { start := pos }) : C (Slice U8))
      else liftM (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) q { start := Slice.len q })).run = ok (rest, c)) :
      rest.len.val = q.len.val - pos.val := by
    split at run
    all_goals have := len_index_range_from (run_lift_ok run)
    all_goals scalar_tac
  rw [responder.read.read_loop.eq_def]
  bound_walk_by first | (refine Takes.within (reads _ _) ?_ (fun _ _ _ => ?_)) | bound_step
  all_goals try have := left_over (by assumption)
  all_goals try have := saturating_add_ok (by assumption)
  all_goals bound_prep
  all_goals scalar_tac

theorem responder.read.read_short (q : Slice U8) : Bounded (responder.read.read q) (803 * q.len.val + 700) := by
  unfold responder.read.read
  have loop reader query turns := responder.read.read_loop.short q reader query 0#usize 0#usize .More turns 0#usize
  bound_done

end fictionet_engine_dns.Counted
