import Http3EngineSpec.PushCompletionRun

namespace Http3Engine.Refinement

theorem CompletedDuring.source {c : Config} {origin final : Connection}
    {events : List Event} {epoch push : Nat}
    (history : CompletedDuring c origin events final epoch push) :
    ∃ before next prior event rest,
      events = prior ++ event :: rest ∧ Run c origin prior before ∧
      Step c before event next ∧ Run c next rest final ∧
      epoch = before.epoch ∧ PushFinishEvent before event push := by
  induction history with
  | here transition tail finished =>
    exact ⟨_, _, [], _, _, rfl, .nil _, transition, tail, rfl, finished⟩
  | @later before next after event rest epoch push transition history ih =>
    obtain ⟨source, target, prior, finalEvent, suffix, events, prefixRun, lastStep, tailRun,
      sameEpoch, finished⟩ := ih
    exact ⟨source, target, event :: prior, finalEvent, suffix,
      by simp [events], .cons _ _ _ _ _ transition prefixRun, lastStep, tailRun, sameEpoch, finished⟩

theorem PushFinishEvent.source {state : Connection} {event : Event} {push : Nat}
    (finished : PushFinishEvent state event push) :
    ∃ id row, state.streams id = some row ∧ FinishablePush row push := by
  cases event <;> simp only [PushFinishEvent] at finished
  case finish id =>
    obtain ⟨row, found, _, completion⟩ := finished
    exact ⟨id, row, found, completion⟩
  case resume id duplicates excess repair =>
    obtain ⟨row, rest, found, _, _, _, completion⟩ := finished
    exact ⟨id, row, found, completion⟩

/-- The stored success condition has the protocol's clean push-FIN verdict
under the actual received declaration, including tunnel and trailer phases. -/
theorem FinishablePush.protocol {row : Stream} {push : Nat}
    (finished : FinishablePush row push) (declaration : ReceivedDeclaration row)
    (c : Config) (state : Connection) (id : Nat) (interim : Bool) (connection : Http3Spec.ConnState) :
    processFinish c state id row = finishMessageOutput state id row ∧
      (Http3Spec.streamStep connection (.push push (receivingMeaning row interim)) (.finish [])).must = [] ∧
      (Http3Spec.streamStep connection (.push push (receivingMeaning row interim)) (.finish [])).may = [] := by
  classical
  obtain ⟨kind, opened, started, complete⟩ := finished
  change processFinish c state id row = finishMessageOutput state id row ∧
    (Http3Spec.messageFinish connection .push (receivingMeaning row interim) false (.push push) []).must = [] ∧
    (Http3Spec.messageFinish connection .push (receivingMeaning row interim) false (.push push) []).may = []
  by_cases tunnel : row.tunnel = true
  · exact processFinish_tunnel c state id row interim .push connection false (.push push)
      (Or.inr ⟨push, kind⟩) opened started tunnel
  · have notTunnel : row.tunnel = false := Bool.eq_false_iff.mpr tunnel
    by_cases body : row.receiving.phase = .body
    · have completeBody := complete body
      refine ⟨processFinish_complete c state id row (Or.inr ⟨push, kind⟩) opened started completeBody, ?_⟩
      have ending := (length_complete_meaning row interim declaration notTunnel).mp completeBody
      have errors := finish_body_errors row interim .push connection false (.push push) body notTunnel
      rw [ending] at errors
      exact ⟨congrArg Prod.fst errors, congrArg Prod.snd errors⟩
    · exact processFinish_ended c state id row interim .push connection false (.push push)
        (Or.inr ⟨push, kind⟩) opened started body

/-- The protocol itself records the received FIN before permitting discard.
This is the lifetime effect; its HTTP error verdict is checked separately. -/
theorem protocol_push_finish_discard (connection : Http3Spec.ConnState)
    (client : connection.role = .client) (push : Nat) (message : Http3Spec.MsgState) :
    Http3Spec.CanDiscardPush
      (Http3Spec.step connection (.push push message) (.finish [])).next.1 push := by
  cases method : Http3Spec.promisedMethod connection.promised push <;>
    cases fields : message.finalFields <;>
    simp [Http3Spec.step, method, fields, Http3Spec.streamStep, Http3Spec.messageFinish,
      Http3Spec.CanDiscardPush, client]

/-- Any discarded client identity has an earlier concrete peer FIN in the
same epoch, with a clean stream-level protocol completion. Connection-level
deferred promise checks remain part of the surrounding protocol relation. -/
theorem run_discarded_protocol_completion {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state)
    (client : c.role = .client) {push : Nat} (discarded : DiscardedPush state push) :
    ∃ before next prior event rest id row,
      events = prior ++ event :: rest ∧ Run c (initial c negotiated) prior before ∧
      Step c before event next ∧ Run c next rest state ∧ before.epoch = state.epoch ∧
      PushFinishEvent before event push ∧ before.streams id = some row ∧
      FinishablePush row push ∧
      ∀ interim connection,
        processFinish c before id row = finishMessageOutput before id row ∧
        (Http3Spec.streamStep connection (.push push (receivingMeaning row interim)) (.finish [])).must = [] ∧
        (Http3Spec.streamStep connection (.push push (receivingMeaning row interim)) (.finish [])).may = [] := by
  obtain ⟨before, next, prior, event, rest, eventsEq, prefixRun, transition, tail, epoch, finished⟩ :=
    (run_discarded_completion execution client discarded).source
  obtain ⟨id, row, found, finishable⟩ := finished.source
  refine ⟨before, next, prior, event, rest, id, row, eventsEq, prefixRun, transition, tail,
    epoch.symm, finished, found, finishable, ?_⟩
  intro interim connection
  exact finishable.protocol (run_received_declaration prefixRun id row found) c before id interim connection

#print axioms CompletedDuring.source
#print axioms FinishablePush.protocol
#print axioms protocol_push_finish_discard
#print axioms run_discarded_protocol_completion

end Http3Engine.Refinement
