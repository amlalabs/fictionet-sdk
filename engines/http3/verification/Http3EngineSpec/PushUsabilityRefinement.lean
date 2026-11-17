import Http3EngineSpec.ReceiveWindowRun
import Http3EngineSpec.PushPreparation
import Http3EngineSpec.PromiseSnapshot

namespace Http3Engine.Refinement

theorem run_usable_push_request {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection} (execution : Run c (initial c negotiated) events state)
    (client : c.role = .client) {push : Nat} {promise : Push}
    (present : state.pushes push = some promise) (known : promise.fields ≠ none)
    (usable : promise.usable = true) : PushRequest c (preparedPromise promise) :=
  (run_push_declarations execution client push promise present known).2.2 usable

theorem run_live_push_usable {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (kind : row.kind = .push push) (opened : row.receivingOpen = true)
    {promise : Push} (present : state.pushes push = some promise) (known : promise.fields ≠ none) :
    promise.usable = true := by
  have client := run_receiving_push_client execution found kind opened
  have active := (((run_receive_window configuration execution) id row found opened).2 client push kind).2 promise present
  have cancelled := (run_push_declarations execution client push promise present known).2.1
  cases usable : promise.usable
  · have contradiction := cancelled usable
    simp [active] at contradiction
  · rfl

/-- Shared protocol eligibility is computed on the actual prepared fields
and configured owner callbacks, including extension methods. -/
theorem run_live_push_policy {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (kind : row.kind = .push push) (opened : row.receivingOpen = true)
    (known : ∃ promise, state.pushes push = some promise ∧ promise.fields ≠ none) :
    Http3Spec.pushFieldsUsable (pushRules c) row.requestFields = true := by
  have client := run_receiving_push_client execution found kind opened
  obtain ⟨promise, present, linked, prepared⟩ := run_push_preparation execution client found kind
  obtain ⟨other, otherFound, declared⟩ := known
  have equal : other = promise := Option.some.inj (otherFound.symm.trans present)
  subst other
  have grammar := (run_push_declarations execution client push promise present declared).1
  have usable := run_live_push_usable configuration execution found kind opened present declared
  have eligible := run_usable_push_request execution client present declared usable
  rw [prepared]
  exact (push_usable_shared c (preparedPromise promise) grammar).2 eligible

theorem push_unusable_choice (promises : List (Nat × Http3Spec.FieldList))
    (choices : List (Nat × Bool)) (push : Nat)
    (lookup : (choices.find? (fun entry => entry.1 == push)).map Prod.snd = some true) :
    Http3Spec.pushUnusable promises push choices = false := by
  unfold Http3Spec.pushUnusable
  cases found : choices.find? (fun entry => entry.1 == push) with
  | none => simp [found] at lookup
  | some choice =>
    have usable : choice.2 = true := by simpa [found] using lookup
    simp [usable]

theorem run_live_push_not_unusable {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (kind : row.kind = .push push) (opened : row.receivingOpen = true) :
    Http3Spec.pushUnusable (promiseSnapshot c state).promised push
      (promiseSnapshot c state).pushUsability = false := by
  have client := run_receiving_push_client execution found kind opened
  obtain ⟨promise, present, linked, prepared⟩ := run_push_preparation execution client found kind
  have encoding := (initial_encoding_state c negotiated).run configuration execution
  have choices := live_push_choices_lookup (c := c) encoding push
  change Http3Spec.pushUnusable (livePromises state) push (livePushChoices c state) = false
  cases raw : promise.fields with
  | none =>
    have declarations := live_promises_lookup encoding push
    simp only [livePushUsability, present, Option.bind_some, raw, Option.map_none] at choices
    simp only [present, Option.getD_some, raw, Option.map_none] at declarations
    have selected : (livePushChoices c state).find? (fun entry => entry.1 == push) = none :=
      Option.map_eq_none_iff.mp choices
    have declared : (livePromises state).find? (fun entry => entry.1 == push) = none :=
      Option.map_eq_none_iff.mp declarations
    rw [Http3Spec.pushUnusable, selected, declared]
  | some fields =>
    have policy := run_live_push_policy configuration execution found kind opened
      ⟨promise, present, by simp [raw]⟩
    have semantic : Http3Spec.pushFieldsUsable (pushRules c)
        (Http3Spec.Fields.prepare fields promise.repaired) = true := by
      simpa only [prepared, preparedPromise, raw, Option.getD_some, prepare_fields_shared] using policy
    apply push_unusable_choice
    simpa only [livePushUsability, present, Option.bind_some, raw,
      Option.map_some, semantic] using choices

#print axioms run_usable_push_request
#print axioms run_live_push_usable
#print axioms run_live_push_policy
#print axioms run_live_push_not_unusable

end Http3Engine.Refinement
