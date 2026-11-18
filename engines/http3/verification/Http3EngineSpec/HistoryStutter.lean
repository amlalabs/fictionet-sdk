import Http3EngineSpec.AbortHistoryUpdates

namespace Http3Engine.Refinement

theorem ledger_history_keep_row {state : Connection} {id : Nat} {row : Stream}
    (found : state.streams id = some row) (listed : id ∈ state.streamIds) (next : Stream)
    (same : rowReception next = rowReception row) (ledger : List SavedReception) :
    ledgerReceptions (Http3Engine.putStream state id next) ledger = ledgerReceptions state ledger := by
  unfold ledgerReceptions
  rw [active_completed_put_stream, live_history_keep_row found listed next same]

theorem ledger_history_pending {state : Connection} {id : Nat} {row : Stream}
    (found : state.streams id = some row) (listed : id ∈ state.streamIds)
    (pending : List Pending) (ledger : List SavedReception) :
    ledgerReceptions (Http3Engine.putStream state id { row with pending := pending }) ledger =
      ledgerReceptions state ledger := ledger_history_keep_row found listed { row with pending := pending } rfl ledger

theorem ledger_history_sending {state : Connection} {id : Nat} {row : Stream}
    (found : state.streams id = some row) (listed : id ∈ state.streamIds)
    (message : Message) (sender : Http3Spec.MessageStream.Sender) (sending : Bool) (ledger : List SavedReception) :
    ledgerReceptions (Http3Engine.putStream state id
      { row with sending := message, sender := sender, sendingOpen := sending }) ledger =
      ledgerReceptions state ledger := ledger_history_keep_row found listed
        { row with sending := message, sender := sender, sendingOpen := sending } rfl ledger

theorem ledger_history_connection_error (state : Connection) (ledger : List SavedReception) (error : Error) :
    ledgerReceptions (Http3Engine.connectionError state error) ledger = ledgerReceptions state ledger := rfl

theorem ledger_history_notifications (c : Config) (before after : Connection) (ledger : List SavedReception) :
    ledgerReceptions (Http3Engine.closeNotifications c before after) ledger = ledgerReceptions after ledger := by
  classical
  unfold Http3Engine.closeNotifications
  split
  · rename_i closing
    clear closing
    generalize after.streamIds = ids
    induction ids generalizing after with
    | nil => rfl
    | cons id rest ih =>
      simp only [List.foldl_cons]
      rw [ih]
      split <;> rfl
  · rfl

theorem ledger_history_wire {before result chosen : Connection}
    (choice : WireChoices before result chosen) (ledger : List SavedReception) :
    ledgerReceptions chosen ledger = ledgerReceptions result ledger := by
  rcases choice with rfl | ⟨_, _, _, _, _, rfl⟩ <;> rfl

theorem CompletionLedgerTrace.progress_live {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (kind : row.kind = .push push)
    (next : Stream) (nextLive : next.receivingOpen = true) (nextKind : next.kind = .push push) :
    (ledgerReceptions (Http3Engine.putStream state id next) ledger).Perm
      (⟨push, receivingMeaning next false, false⟩ ::
        (ledgerReceptions state ledger).filter (fun reception => reception.id != push)) := by
  simpa only [rowReception, nextLive, ↓reduceIte, nextKind, Option.toList_some, List.singleton_append]
    using trace.replace_live configuration found live kind next

#print axioms ledger_history_keep_row
#print axioms ledger_history_pending
#print axioms ledger_history_sending
#print axioms ledger_history_notifications
#print axioms ledger_history_wire
#print axioms CompletionLedgerTrace.progress_live

end Http3Engine.Refinement
