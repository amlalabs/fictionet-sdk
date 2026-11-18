import Http3EngineSpec.HistoryStutter

namespace Http3Engine.Refinement

theorem row_reception_observation (before after : Stream)
    (kind : after.kind = before.kind) (live : after.receivingOpen = before.receivingOpen)
    (message : after.receiving = before.receiving) :
    (rowReception after).map Http3Spec.receptionObservation =
      (rowReception before).map Http3Spec.receptionObservation := by
  unfold rowReception
  rw [live, kind]
  split
  · cases before.kind <;> try rfl
    rename_i push
    exact congrArg some (receiving_observation_same before after push false false false message)
  · rfl

theorem ledger_history_observation {state : Connection} {id : Nat} {row : Stream}
    (found : state.streams id = some row) (listed : id ∈ state.streamIds) (next : Stream)
    (same : (rowReception next).map Http3Spec.receptionObservation =
      (rowReception row).map Http3Spec.receptionObservation) (ledger : List SavedReception) :
    (ledgerReceptions (Http3Engine.putStream state id next) ledger).map Http3Spec.receptionObservation =
      (ledgerReceptions state ledger).map Http3Spec.receptionObservation := by
  simp only [ledgerReceptions, List.map_append, active_completed_put_stream]
  congr 1
  rw [live_receptions_updated state id next listed]
  unfold liveReceptions
  simp only [List.map_filterMap]
  apply filter_map_agree
  intro other _
  by_cases equal : other = id
  · subst other
    simpa only [↓reduceIte, live_reception_of_row, found, Option.bind_some] using same
  · simp only [equal, ↓reduceIte]

/-- Attaching the promised request may refresh method and length caches.
The saved raw response, content count, and ended status remain identical. -/
theorem ledger_history_prepared {state : Connection} {id : Nat} {row : Stream}
    (found : state.streams id = some row) (listed : id ∈ state.streamIds)
    (fields : List FieldLine) (ledger : List SavedReception) :
    Http3Spec.ReceptionHistoryEquivalent
      (ledgerReceptions (Http3Engine.putStream state id { row with requestFields := fields }) ledger)
      (ledgerReceptions state ledger) := by
  apply List.Perm.of_eq
  exact ledger_history_observation found listed { row with requestFields := fields }
    (row_reception_observation row { row with requestFields := fields } rfl rfl rfl) ledger

#print axioms row_reception_observation
#print axioms ledger_history_observation
#print axioms ledger_history_prepared

end Http3Engine.Refinement
