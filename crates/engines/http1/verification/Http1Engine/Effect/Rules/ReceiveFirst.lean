module
public import Http1Engine.Effect.Core.QueueFirst
public import Http1Engine.Effect.Rules.New
public import Http1Engine.Effect.Rules.ReceiveRequest
@[expose] public section

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (usize_zero_add)

namespace Http1EngineRules

/-- The first successful request on fresh rules is numbered zero. -/
theorem receive_first (r : connection.Rules 1#usize) (info : connection.Info)
    (created : connection.Rules.new 1#usize false = ok r) (clean : info.error = none) :
    ∃ next, connection.Rules.receive_request r info = ok (some 0#u64, next) ∧
      next.pending = 1#usize := by
  have initial := rules_new_post created
  have room : ¬ r.pending ≥ 1#usize := by rw [initial.pending]; decide
  have slot : connection.Rules.slot r r.pending = ok 0#usize :=
    (slot_iff r r.pending 0#usize).mpr
      (.inRange 0#usize (by rw [initial.start, initial.pending]; exact usize_zero_add _)
        (by decide) rfl)
  have inside : 0 < r.rows.val.length := by simp
  let old := r.rows.val[0]'inside
  have read : r.rows.val[(0#usize).val]? = some old := List.getElem?_eq_getElem inside
  let repeats : Usize := if info.traits.idempotent then 0#usize else 1#usize
  have updateRepeats :
      (if info.traits.idempotent then ok r.unrepeatable else r.unrepeatable + 1#usize) =
        ok repeats := by
    rw [initial.unrepeatable, usize_zero_add]
    split <;> rename_i selected <;> simp only [repeats, selected, ↓reduceIte]
    simp only [Bool.false_eq_true, ↓reduceIte]
  let inserted : connection.Rules 1#usize := { r with
    rows := r.rows.set 0#usize info
    pending := 1#usize
    next_number := core.num.U64.wrapping_add r.next_number 1#u64
    unrepeatable := repeats }
  have insertion : connection.Rules.insert r info = ok (some 0#u64, inserted) :=
    (insert_iff r info _ inserted).mpr
      (.noError room 0#usize slot (by decide) old read 1#usize
        (by rw [initial.pending]; exact usize_zero_add _) repeats updateRepeats
        (by rw [clean]; rfl) (by rw [initial.next_number]) rfl)
  cases closes : info.close with
  | false =>
    exact ⟨inserted, (receive_request_iff r info _ inserted).mpr
      (.open_ initial.stop_requests 0#u64 inserted insertion closes rfl rfl), rfl⟩
  | true =>
    refine ⟨{ inserted with process_limit := some 0#u64, stop_requests := true }, ?_, rfl⟩
    exact (receive_request_iff r info _ _).mpr
      (.closeNoErr initial.stop_requests 0#u64 inserted insertion closes clean rfl rfl)

end Http1EngineRules
