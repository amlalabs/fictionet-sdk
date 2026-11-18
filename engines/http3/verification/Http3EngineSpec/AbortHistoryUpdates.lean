import Http3EngineSpec.HistoryUpdates

namespace Http3Engine.Refinement

theorem live_history_keep_row {state : Connection} {id : Nat} {row : Stream}
    (found : state.streams id = some row) (listed : id ∈ state.streamIds) (next : Stream)
    (same : rowReception next = rowReception row) :
    liveReceptions (Http3Engine.putStream state id next) = liveReceptions state := by
  rw [live_receptions_updated state id next listed]
  unfold liveReceptions
  apply filter_map_agree
  intro other _
  by_cases equal : other = id
  · subst other
    simp only [↓reduceIte, live_reception_of_row, found, Option.bind_some, same]
  · simp only [equal, ↓reduceIte]

theorem active_completed_abandon (c : Config) (state : Connection) (ledger : List SavedReception) (id : Nat) :
    activeCompleted (Http3Engine.abandon c state id) ledger = activeCompleted state ledger := by
  unfold Http3Engine.abandon
  split
  · rfl
  · split <;> rfl

theorem ledger_history_abandon (c : Config) (state : Connection) (ledger : List SavedReception) (id : Nat)
    (listed : state.streams id ≠ none → id ∈ state.streamIds) :
    ledgerReceptions (Http3Engine.abandon c state id) ledger = ledgerReceptions state ledger := by
  unfold ledgerReceptions
  rw [active_completed_abandon]
  congr 1
  unfold Http3Engine.abandon
  split
  · rfl
  · rename_i row found
    split
    · rfl
    · exact live_history_keep_row found (listed (by simp [found])) { row with decodingAbandoned := true } rfl

theorem ledger_history_put_push (state : Connection) (ledger : List SavedReception) (push : Nat) (next : Push)
    (same : next.delivered = ((state.pushes push).getD {}).delivered) :
    ledgerReceptions (Http3Engine.putPush state push next) ledger = ledgerReceptions state ledger := by
  unfold ledgerReceptions
  rw [active_completed_put_push state ledger push next same]
  rfl

theorem ledger_history_emit (state : Connection) (ledger : List SavedReception)
    (lower : List Lower) (upper : List Upper) :
    ledgerReceptions (Http3Engine.emit state lower upper) ledger = ledgerReceptions state ledger := rfl

theorem cancel_stream_history {c : Config} {state : Connection} {id : Nat} {row : Stream}
    (found : state.streams id = some row) (listed : id ∈ state.streamIds)
    (ledger : List SavedReception) (error : Error) (known : Bool) :
    ledgerReceptions (Http3Engine.cancelStream c state id error known) ledger =
      ledgerReceptions (Http3Engine.putStream state id
        { row with receivingOpen := false, sendingOpen := false, pending := [], cancellationNotified := true, peerAskedRejected := row.peerAskedRejected || (c.role == .server && (if c.role = .client ∧ error = .requestRejected ∧ row.peerAskedRejected = false then Error.requestCancelled else error) == .requestRejected) }) ledger := by
  classical
  let wire := if c.role = .client ∧ error = .requestRejected ∧ row.peerAskedRejected = false then .requestCancelled else error
  let closed : Stream := { row with receivingOpen := false, sendingOpen := false, pending := [], cancellationNotified := true, peerAskedRejected := row.peerAskedRejected || (c.role == .server && wire == .requestRejected) }
  let updated := Http3Engine.putStream state id closed
  have abandoned : ledgerReceptions (Http3Engine.abandon c updated id) ledger = ledgerReceptions updated ledger :=
    ledger_history_abandon c updated ledger id (by
      intro _
      simp [updated, Http3Engine.putStream, listed])
  unfold Http3Engine.cancelStream
  rw [found]
  dsimp only
  rw [ledger_history_emit]
  change ledgerReceptions
      (match row.kind with
       | .push push => match (Http3Engine.abandon c updated id).pushes push with
         | none => Http3Engine.abandon c updated id
         | some promise => Http3Engine.putPush (Http3Engine.abandon c updated id) push { promise with cancelled := true }
       | _ => Http3Engine.abandon c updated id) ledger = ledgerReceptions updated ledger
  cases row.kind <;> try exact abandoned
  rename_i push
  cases present : (Http3Engine.abandon c updated id).pushes push with
  | none => simpa only [present] using abandoned
  | some promise =>
    simpa only [present] using
      (ledger_history_put_push _ ledger push { promise with cancelled := true } (by simp [present])).trans abandoned

theorem CompletionLedgerTrace.cancel_live {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (kind : row.kind = .push push) (error : Error) (known : Bool) :
    (ledgerReceptions (Http3Engine.cancelStream c state id error known) ledger).Perm
      ((ledgerReceptions state ledger).filter (fun reception => reception.id != push)) := by
  have listed := (((initial_encoding_state c negotiated).run configuration trace.execution).streamCatalog id).mpr ⟨row, found⟩
  rw [cancel_stream_history found listed]
  exact trace.close_live configuration found live kind _ rfl

theorem cancel_closed_history {c : Config} {state : Connection} {id : Nat} {row : Stream}
    (found : state.streams id = some row) (listed : id ∈ state.streamIds) (closed : row.receivingOpen = false)
    (ledger : List SavedReception) (error : Error) (known : Bool) :
    ledgerReceptions (Http3Engine.cancelStream c state id error known) ledger = ledgerReceptions state ledger := by
  rw [cancel_stream_history found listed]
  unfold ledgerReceptions
  rw [active_completed_put_stream]
  congr 1
  apply live_history_keep_row found listed
  simp [rowReception, closed]

#print axioms ledger_history_abandon
#print axioms cancel_stream_history
#print axioms CompletionLedgerTrace.cancel_live
#print axioms cancel_closed_history

end Http3Engine.Refinement
