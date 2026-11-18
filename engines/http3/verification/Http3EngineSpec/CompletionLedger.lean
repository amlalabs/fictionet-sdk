import Http3EngineSpec.CompletePushHistory

namespace Http3Engine.Refinement

structure SavedReception where
  epoch : Nat
  reception : Http3Spec.PushReception

def LedgerKnown (ledger : List SavedReception) (epoch push : Nat) : Prop :=
  ∃ saved ∈ ledger, saved.epoch = epoch ∧ saved.reception.id = push

/-- The archive only grows at an actual FIN/resume completion. Previously
saved messages remain the same values when the execution is extended.
The active completed history follows retained push metadata separately. -/
inductive RecordCompletion (state : Connection) (event : Event) :
    List SavedReception → List SavedReception → Prop where
  | idle (ledger) (none : ∀ push, ¬ PushFinishEvent state event push) :
      RecordCompletion state event ledger ledger
  | finished (ledger) (push id : Nat) (row : Stream)
      (finished : PushFinishEvent state event push)
      (found : state.streams id = some row) (valid : FinishablePush row push) :
      RecordCompletion state event ledger
        (⟨state.epoch, ⟨push, receivingMeaning row false, true⟩⟩ :: ledger)

theorem push_finish_event_unique {state : Connection} {event : Event} {first second : Nat}
    (left : PushFinishEvent state event first) (right : PushFinishEvent state event second) :
    first = second := by
  cases event <;> try contradiction
  case finish id =>
    obtain ⟨row, found, _, finishable⟩ := left
    obtain ⟨other, present, _, complete⟩ := right
    rw [found] at present
    cases present
    exact Kind.push.inj (finishable.1.symm.trans complete.1)
  case resume id duplicates excess repair =>
    obtain ⟨row, rest, found, _, _, _, finishable⟩ := left
    obtain ⟨other, later, present, _, _, _, complete⟩ := right
    rw [found] at present
    cases present
    exact Kind.push.inj (finishable.1.symm.trans complete.1)

theorem record_completion_exists (state : Connection) (event : Event) (ledger : List SavedReception) :
    ∃ next, RecordCompletion state event ledger next := by
  classical
  by_cases someCompletion : ∃ push, PushFinishEvent state event push
  · obtain ⟨push, finished⟩ := someCompletion
    obtain ⟨id, row, found, valid⟩ := push_finish_event_row finished
    exact ⟨_, .finished ledger push id row finished found valid⟩
  · exact ⟨ledger, .idle ledger (by simpa only [not_exists] using someCompletion)⟩

theorem RecordCompletion.keeps {state : Connection} {event : Event} {before after : List SavedReception}
    (recorded : RecordCompletion state event before after) :
    ∀ saved ∈ before, saved ∈ after := by
  cases recorded with
  | idle => exact fun _ member => member
  | finished => exact fun _ member => List.mem_cons_of_mem _ member

theorem RecordCompletion.covers {state : Connection} {event : Event} {before after : List SavedReception}
    (recorded : RecordCompletion state event before after) {push : Nat}
    (finished : PushFinishEvent state event push) : LedgerKnown after state.epoch push := by
  cases recorded with
  | idle absent => exact False.elim (absent push finished)
  | finished previous id row completed found valid =>
    have same := push_finish_event_unique completed finished
    exact ⟨_, List.mem_cons_self, rfl, same⟩

theorem RecordCompletion.delivered {c : Config} {state next : Connection} {event : Event}
    {before after : List SavedReception} (recorded : RecordCompletion state event before after)
    (valid : DeliveredBy (LedgerKnown before) state) (client : c.role = .client)
    (direction : PushDirection c state) (transition : Step c state event next) :
    DeliveredBy (LedgerKnown after) next := by
  have extended : DeliveredBy (LedgerKnown after) state := valid.mono (by
    intro epoch push known
    obtain ⟨saved, member, time, id⟩ := known
    exact ⟨saved, recorded.keeps saved member, time, id⟩)
  exact extended.step client direction (fun _ source => recorded.covers source) transition

inductive CompletionLedgerTrace (c : Config) (origin : Connection) :
    List Event → Connection → List SavedReception → Prop where
  | nil : CompletionLedgerTrace c origin [] origin []
  | append {events before event after ledger next}
      (earlier : CompletionLedgerTrace c origin events before ledger)
      (transition : Step c before event after)
      (recorded : RecordCompletion before event ledger next) :
      CompletionLedgerTrace c origin (events ++ [event]) after next

theorem execution_append {c : Config} {first middle last : Connection} {earlierEvents suffix : List Event}
    (before : Run c first earlierEvents middle) (after : Run c middle suffix last) :
    Run c first (earlierEvents ++ suffix) last := by
  induction before with
  | nil => exact after
  | cons first next middle event rest transition tail ih =>
    exact .cons _ _ _ _ _ transition (ih after)

theorem CompletionLedgerTrace.execution {c : Config} {origin state : Connection}
    {events : List Event} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c origin events state ledger) : Run c origin events state := by
  induction trace with
  | nil => exact .nil _
  | append earlier transition recorded ih =>
    exact execution_append ih (.cons _ _ _ _ _ transition (.nil _))

theorem run_completion_ledger {c : Config} {origin state : Connection} {events : List Event}
    (execution : Run c origin events state) :
    ∃ ledger, CompletionLedgerTrace c origin events state ledger := by
  have extend : ∀ {before after : Connection} {suffix : List Event}, Run c before suffix after →
      ∀ {earlierEvents : List Event} {ledger : List SavedReception},
        CompletionLedgerTrace c origin earlierEvents before ledger →
        ∃ next, CompletionLedgerTrace c origin (earlierEvents ++ suffix) after next := by
    intro before after suffix run
    induction run with
    | nil => intro earlierEvents ledger trace; simpa using ⟨ledger, trace⟩
    | cons before next after event rest transition tail ih =>
      intro earlierEvents ledger trace
      obtain ⟨recorded, proof⟩ := record_completion_exists before event ledger
      obtain ⟨last, result⟩ := ih (.append trace transition proof)
      exact ⟨last, by simpa only [List.append_assoc, List.singleton_append] using result⟩
  simpa using extend execution CompletionLedgerTrace.nil

theorem CompletionLedgerTrace.delivered {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger)
    (client : c.role = .client) : DeliveredBy (LedgerKnown ledger) state := by
  induction trace with
  | nil => exact initial_delivered_by c negotiated (LedgerKnown [])
  | append earlier transition recorded ih =>
    exact recorded.delivered ih client (run_push_direction earlier.execution) transition

def ArchivedReception (c : Config) (negotiated : Negotiated) (events : List Event)
    (state : Connection) (saved : SavedReception) : Prop :=
  ∃ earlier source event next suffix id row,
    events = earlier ++ event :: suffix ∧ Run c (initial c negotiated) earlier source ∧
    Step c source event next ∧ Run c next suffix state ∧ PushFinishEvent source event saved.reception.id ∧
    source.epoch = saved.epoch ∧ source.streams id = some row ∧
    FinishablePush row saved.reception.id ∧
    saved.reception = ⟨saved.reception.id, receivingMeaning row false, true⟩

theorem ArchivedReception.extend {c : Config} {negotiated : Negotiated}
    {events : List Event} {state next : Connection} {saved : SavedReception}
    (archived : ArchivedReception c negotiated events state saved)
    {event : Event} (transition : Step c state event next) :
    ArchivedReception c negotiated (events ++ [event]) next saved := by
  obtain ⟨earlier, source, completion, following, suffix, id, row, trace, run, step, tail,
    finished, epoch, found, finishable, same⟩ := archived
  refine ⟨earlier, source, completion, following, suffix ++ [event], id, row, ?_, run, step,
    execution_append tail (.cons _ _ _ _ _ transition (.nil _)), finished,
    epoch, found, finishable, same⟩
  simp only [trace, List.append_assoc, List.cons_append]

theorem ArchivedReception.current {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} {saved : SavedReception}
    (archived : ArchivedReception c negotiated events state saved) (epoch : saved.epoch = state.epoch) :
    HistoricalReception c negotiated events state saved.reception.id saved.reception := by
  obtain ⟨earlier, source, event, next, suffix, id, row, trace, run, step, tail,
    finished, originalEpoch, found, finishable, same⟩ := archived
  exact ⟨earlier, source, event, next, suffix, id, row, trace, run, step, tail,
    finished, originalEpoch.trans epoch, found, finishable, same⟩

theorem CompletionLedgerTrace.archived {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} {ledger : List SavedReception}
    (trace : CompletionLedgerTrace c (initial c negotiated) events state ledger) :
    ∀ saved ∈ ledger, ArchivedReception c negotiated events state saved := by
  induction trace with
  | nil => simp
  | @append events before event after ledger next earlier transition recorded ih =>
    intro saved member
    cases recorded with
    | idle => exact (ih saved member).extend transition
    | finished push id row finished found valid =>
      rcases List.mem_cons.mp member with equal | previous
      · subst saved
        exact ⟨events, before, event, after, [], id, row, rfl, earlier.execution,
          transition, .nil _, finished, rfl, found, valid, rfl⟩
      · exact (ih saved previous).extend transition

theorem HistoricalReception.extend {c : Config} {negotiated : Negotiated}
    {events : List Event} {state next : Connection} {push : Nat} {reception : Http3Spec.PushReception}
    (historical : HistoricalReception c negotiated events state push reception)
    {event : Event} (transition : Step c state event next) (epoch : state.epoch = next.epoch) :
    HistoricalReception c negotiated (events ++ [event]) next push reception := by
  obtain ⟨earlier, source, completion, following, suffix, id, row, trace, run, step, tail,
    finished, sameEpoch, found, finishable, same⟩ := historical
  refine ⟨earlier, source, completion, following, suffix ++ [event], id, row, ?_, run, step,
    execution_append tail (.cons _ _ _ _ _ transition (.nil _)), finished,
    sameEpoch.trans epoch, found, finishable, same⟩
  simp only [trace, List.append_assoc, List.cons_append]

#print axioms push_finish_event_unique
#print axioms RecordCompletion.delivered
#print axioms run_completion_ledger
#print axioms CompletionLedgerTrace.delivered
#print axioms CompletionLedgerTrace.archived
#print axioms HistoricalReception.extend

end Http3Engine.Refinement
