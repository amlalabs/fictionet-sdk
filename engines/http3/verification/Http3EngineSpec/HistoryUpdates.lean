import Http3EngineSpec.CompletionLedgerStability
import Http3EngineSpec.LiveObservation

namespace Http3Engine.Refinement

theorem retained_completion_default (state : Connection) (push : Nat) :
    RetainedCompletion state push ↔
      ((state.pushes push).getD {}).delivered = true ∧ ¬ DiscardedPush state push := by
  cases found : state.pushes push <;> simp [RetainedCompletion, found]

theorem retained_completion_put_push (state : Connection) (push : Nat) (next : Push)
    (same : next.delivered = ((state.pushes push).getD {}).delivered) (other : Nat) :
    RetainedCompletion (Http3Engine.putPush state push next) other ↔ RetainedCompletion state other := by
  by_cases equal : other = push <;>
    simp [retained_completion_default, Http3Engine.putPush, DiscardedPush, grantedPushes, equal, same]

theorem active_completed_same {before after : Connection} (ledger : List SavedReception)
    (epoch : after.epoch = before.epoch)
    (same : ∀ push, RetainedCompletion after push ↔ RetainedCompletion before push) :
    activeCompleted after ledger = activeCompleted before ledger := by
  unfold activeCompleted
  apply filter_map_agree
  intro saved _
  have eligible : (saved.epoch = after.epoch ∧ RetainedCompletion after saved.reception.id) ↔
      (saved.epoch = before.epoch ∧ RetainedCompletion before saved.reception.id) :=
    and_congr (by rw [epoch]) (same saved.reception.id)
  by_cases accepted : saved.epoch = before.epoch ∧ RetainedCompletion before saved.reception.id
  · rw [ite_eq_left (eligible.mpr accepted), ite_eq_left accepted]
  · rw [ite_eq_right (fun h => accepted (eligible.mp h)), ite_eq_right accepted]

theorem active_completed_put_stream (state : Connection) (ledger : List SavedReception)
    (id : Nat) (row : Stream) :
    activeCompleted (Http3Engine.putStream state id row) ledger = activeCompleted state ledger := rfl

theorem active_completed_emit (state : Connection) (ledger : List SavedReception)
    (lower : List Lower) (upper : List Upper) :
    activeCompleted (Http3Engine.emit state lower upper) ledger = activeCompleted state ledger := rfl

theorem active_completed_put_push (state : Connection) (ledger : List SavedReception)
    (push : Nat) (next : Push) (same : next.delivered = ((state.pushes push).getD {}).delivered) :
    activeCompleted (Http3Engine.putPush state push next) ledger = activeCompleted state ledger :=
  active_completed_same ledger rfl (retained_completion_put_push state push next same)

theorem active_completed_cons (state : Connection) (ledger : List SavedReception) (saved : SavedReception)
    (epoch : saved.epoch = state.epoch) (retained : RetainedCompletion state saved.reception.id) :
    activeCompleted state (saved :: ledger) = saved.reception :: activeCompleted state ledger := by
  classical
  simp only [activeCompleted, List.filterMap_cons, epoch, retained, and_self, ↓reduceIte]

theorem CompletionLedgerTrace.active_no_live_push {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (kind : row.kind = .push push) :
    (activeCompleted state ledger).filter (fun reception => reception.id != push) = activeCompleted state ledger := by
  apply List.filter_eq_self.mpr
  intro reception member
  have historical := (trace.active_source member).2
  have different : reception.id ≠ push := by
    intro same
    have hit : (ledgerReceptions state ledger).any (fun reception => reception.id == push && reception.ended) = true :=
      List.any_eq_true.mpr ⟨reception, List.mem_append_right _ member, by simp [same, historical.identity.2]⟩
    rw [trace.live_not_ended found live kind] at hit
    cases hit
  simpa using different

/-- A real update of a live push replaces exactly that progress entry.
Saved completed responses remain present, including retired stream rows. -/
theorem CompletionLedgerTrace.replace_live {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (kind : row.kind = .push push) (next : Stream) :
    (ledgerReceptions (Http3Engine.putStream state id next) ledger).Perm
      ((rowReception next).toList ++
        (ledgerReceptions state ledger).filter (fun reception => reception.id != push)) := by
  have replaced := live_history_replace
    ((initial_encoding_state c negotiated).run configuration trace.execution)
    (run_push_context trace.execution) found live kind next
  have whole := replaced.append_right (activeCompleted state ledger)
  simpa only [ledgerReceptions, active_completed_put_stream, List.filter_append,
    trace.active_no_live_push found live kind, List.append_assoc] using whole

theorem CompletionLedgerTrace.close_live {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (kind : row.kind = .push push) (next : Stream)
    (closed : next.receivingOpen = false) :
    (ledgerReceptions (Http3Engine.putStream state id next) ledger).Perm
      ((ledgerReceptions state ledger).filter (fun reception => reception.id != push)) := by
  simpa only [rowReception, closed, Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.nil_append]
    using trace.replace_live configuration found live kind next

#print axioms active_completed_put_push
#print axioms CompletionLedgerTrace.replace_live
#print axioms CompletionLedgerTrace.close_live

end Http3Engine.Refinement
