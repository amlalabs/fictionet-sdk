import Http3EngineSpec.ProtocolStepLifting
import Http3EngineSpec.PeerPushRefinement
import Http3EngineSpec.PushBoundRun
import Http3EngineSpec.InputRefinement
import Http3EngineSpec.PushIdProtocolRules

namespace Http3Engine.Refinement

open Classical

/-- The finite ghost history includes both retained and retired consumed
push IDs. It is not an extra engine allocation. -/
noncomputable def pushIdSnapshot (c : Config) (state : Connection) : Http3Spec.ConnState :=
  { promiseSnapshot c state with pushStreamIds := pushHistoryList state }

theorem uncancelled_push_not_unusable {c : Config} {state : Connection}
    (encoding : EncodingState state) (declarations : PushDeclarations c state)
    (client : c.role = .client) (push : Nat)
    (active : ((state.pushes push).getD { firstSeen := state.now }).cancelled = false) :
    Http3Spec.pushUnusable (promiseSnapshot c state).promised push
      (promiseSnapshot c state).pushUsability = false := by
  have choices := live_push_choices_lookup (c := c) encoding push
  have promises := live_promises_lookup encoding push
  change Http3Spec.pushUnusable (livePromises state) push (livePushChoices c state) = false
  cases found : state.pushes push with
  | none =>
    simp only [livePushUsability, found, Option.bind_none] at choices
    simp only [found, Option.getD_none, Option.map_none] at promises
    rw [Http3Spec.pushUnusable, Option.map_eq_none_iff.mp choices,
      Option.map_eq_none_iff.mp promises]
  | some promise =>
    simp only [found, Option.getD_some] at active promises
    cases fields : promise.fields with
    | none =>
      simp only [livePushUsability, found, Option.bind_some, fields, Option.map_none] at choices
      simp only [fields, Option.map_none] at promises
      rw [Http3Spec.pushUnusable, Option.map_eq_none_iff.mp choices,
        Option.map_eq_none_iff.mp promises]
    | some raw =>
      have facts := declarations client push promise found (by simp [fields])
      have usable : promise.usable = true := by
        cases value : promise.usable
        · have cancelled := facts.2.1 value
          simp [active] at cancelled
        · rfl
      have policy := (push_usable_shared c (preparedPromise promise) facts.1).2 (facts.2.2 usable)
      have exactFields : Http3Spec.pushFieldsUsable (pushRules c)
          (Http3Spec.Fields.prepare raw promise.repaired) = true := by
        simpa only [preparedPromise, fields, Option.getD_some, prepare_fields_shared] using policy
      apply push_unusable_choice
      simpa only [livePushUsability, found, Option.bind_some, fields, Option.map_some, exactFields] using choices

noncomputable def pushIdVerdict (c : Config) (state : Connection) (push : Nat) : Http3Spec.Verdict :=
  Http3Spec.step (pushIdSnapshot c state) .awaitingPushId (.pushId push)

inductive PushIdProtocolRefines (c : Config) (state : Connection) (id push : Nat) : Connection → Prop where
  | invalid (allowed : Http3Spec.Allowed (pushIdVerdict c state push) (.connError .idError)) :
      PushIdProtocolRefines c state id push (connectionError state .id)
  | attached (row : Stream) (found : state.streams id = some row)
      (allowed : Http3Spec.Allowed (pushIdVerdict c state push) .ok) :
      PushIdProtocolRefines c state id push (attachedPush state id push row)
  | cancelled (row : Stream) (found : state.streams id = some row)
      (allowed : Http3Spec.Allowed (pushIdVerdict c state push) (.reject (some Error.requestCancelled.code))) :
      PushIdProtocolRefines c state id push
        (cancelStream c (attachedPush state id push row) id .requestCancelled)

theorem run_push_id_protocol_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (id push : Nat)
    (wire : VarInt push) (source : ParserSource state id .pushPrefix) :
    PushIdProtocolRefines c state id push (peerPushId c state id push) := by
  obtain ⟨row, found, _, prefixKind⟩ := source
  have client := ((run_push_context execution).row found).2.2.2 prefixKind
  have history : PushStreamHistory state (pushIdSnapshot c state) := run_push_history execution client
  have expansion : pushIdVerdict c state push = Http3Spec.checkedStreamStep
      (pushIdSnapshot c state) .awaitingPushId (.pushId push) :=
    Http3Spec.step_checked_stream _ _ _ trivial
  by_cases granted : ∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum
  · by_cases used : PushStreamUsed state push
    · obtain ⟨effect, required⟩ := peerPushId_duplicate c state id push row (pushIdSnapshot c state)
        found prefixKind client history used
      rw [effect]
      apply PushIdProtocolRefines.invalid
      rw [expansion]
      apply Http3Spec.checked_stream_connection
      exact Or.inl (List.mem_append_left _ required)
    · obtain ⟨effect, clean, next⟩ := peerPushId_fresh c state id push row (pushIdSnapshot c state)
        found prefixKind client wire rfl granted history used
      have unused : push ∉ (pushIdSnapshot c state).pushStreamIds := fun present => used ((history push).1 present)
      have within : Http3Spec.beyondMaxPushId state.sentMaximumPush push = false := by
        cases value : Http3Spec.beyondMaxPushId state.sentMaximumPush push
        · rfl
        · exact False.elim (((push_beyond_max _ _).1 value) granted)
      rw [effect]
      split
      · apply PushIdProtocolRefines.cancelled row found
        exact Http3Spec.push_id_cancel_allowed (pushIdSnapshot c state) push within unused
      · rename_i accepting
        have active : ((state.pushes push).getD { firstSeen := state.now }).cancelled = false := by
          cases value : ((state.pushes push).getD { firstSeen := state.now }).cancelled <;> simp_all
        have goaway : Http3Spec.goawayCovers state.sentGoaway push = false := by
          cases bound : state.sentGoaway <;> simp_all [Http3Spec.goawayCovers]
        have policy := uncancelled_push_not_unusable
          ((initial_encoding_state c negotiated).run configuration execution)
          (run_push_declarations execution) client push active
        apply PushIdProtocolRefines.attached row found
        apply Http3Spec.push_id_allowed (pushIdSnapshot c state) push within unused
        change (Http3Spec.goawayCovers state.sentGoaway push ||
          Http3Spec.pushUnusable (promiseSnapshot c state).promised push
            (promiseSnapshot c state).pushUsability) = false
        rw [goaway, policy]
        rfl
  · obtain ⟨effect, required⟩ := peerPushId_ungranted c state id push row (pushIdSnapshot c state)
      found prefixKind client rfl granted
    rw [effect]
    apply PushIdProtocolRefines.invalid
    rw [expansion]
    apply Http3Spec.checked_stream_connection
    exact Or.inl (List.mem_append_left _ required)

#print axioms uncancelled_push_not_unusable
#print axioms run_push_id_protocol_refines

end Http3Engine.Refinement
