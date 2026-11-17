import Http3EngineSpec.PromiseRefinement
import Http3EngineSpec.QueueInvariant

namespace Http3Engine.Refinement

/-- A finite ghost projection of live raw declarations. It is never an
engine allocation or computation; the queue invariant bounds every live ID. -/
def livePromiseFields (state : Connection) (push : Nat) : Option Http3Spec.FieldList :=
  ((state.pushes push).bind fun previous => previous.fields).map protocolFields

@[irreducible] def pushIdDomain : List Nat := List.range (Http3Spec.varintMax + 1)

theorem push_id_domain (push : Nat) : push ∈ pushIdDomain ↔ VarInt push := by
  unfold pushIdDomain VarInt
  exact List.mem_range.trans Nat.lt_add_one_iff

@[irreducible] def livePromises (state : Connection) : List (Nat × Http3Spec.FieldList) :=
  pushIdDomain.filterMap fun push =>
    (livePromiseFields state push).map fun fields => (push, fields)

noncomputable def discardedPromises (state : Connection) : List Nat := by
  classical
  exact (List.range (grantedPushes state)).filter fun push => decide (DiscardedPush state push)

/-- Re-evaluate the actual owner's policy on the retained, concretely
prepared declaration. Projecting only raw name/value pairs would silently
replace configured extension-method knowledge with the base-method policy. -/
noncomputable def livePushUsability (c : Config) (state : Connection) (push : Nat) : Option Bool :=
  (state.pushes push).bind fun promise => promise.fields.map fun fields =>
    Http3Spec.pushFieldsUsable (pushRules c) (Http3Spec.Fields.prepare fields promise.repaired)

@[irreducible] noncomputable def livePushChoices (c : Config) (state : Connection) : List (Nat × Bool) :=
  pushIdDomain.filterMap fun push => (livePushUsability c state push).map fun usable => (push, usable)

noncomputable def promiseSnapshot (c : Config) (state : Connection) : Http3Spec.ConnState := by
  classical
  exact {
    role := c.role
    schemes := { label := "configured", mandatoryAuthority := fun scheme => decide (c.http.mandatoryAuthority scheme) }
    pushRules := pushRules c
    maxPushId := state.sentMaximumPush
    receiveFieldLimit := (settingsValues c.localSettings).fields
    sentGoaway := state.sentGoaway
    promised := livePromises state
    pushUsability := livePushChoices c state
    discardedPushIds := discardedPromises state }

theorem find_mapped_ids {α : Type} (fields : Nat → Option α) (ids : List Nat) (push : Nat)
    (included : ∀ value, fields push = some value → push ∈ ids) :
    ((ids.filterMap fun id => (fields id).map fun value => (id, value)).find?
      (fun entry => entry.1 == push)).map Prod.snd = fields push := by
  induction ids with
  | nil =>
    cases found : fields push with
    | none => simp
    | some value => exact False.elim (List.not_mem_nil (included value found))
  | cons id rest ih =>
    by_cases equal : id = push
    · subst id
      cases found : fields push with
      | none =>
        have next : ∀ value, fields push = some value → push ∈ rest := by simp [found]
        simpa [found] using ih next
      | some value => simp [found]
    · have next : ∀ value, fields push = some value → push ∈ rest := by
        intro value found
        have member := included value found
        simpa [Ne.symm equal] using member
      cases found : fields id <;> simpa [found, equal] using ih next

theorem live_push_choices_lookup {c : Config} {state : Connection}
    (valid : EncodingState state) (push : Nat) :
    ((livePushChoices c state).find? (fun entry => entry.1 == push)).map Prod.snd =
      livePushUsability c state push := by
  rw [livePushChoices]
  apply find_mapped_ids
  intro usable present
  cases found : state.pushes push with
  | none => simp [livePushUsability, found] at present
  | some promise => exact (push_id_domain push).mpr (valid.pushes push promise found).1

theorem live_promises_lookup {state : Connection} (valid : EncodingState state) (push : Nat) :
    ((livePromises state).find? (fun entry => entry.1 == push)).map Prod.snd =
      (((state.pushes push).getD { firstSeen := state.now }).fields).map protocolFields := by
  have included : ∀ fields, livePromiseFields state push = some fields →
      push ∈ pushIdDomain := by
    intro fields present
    cases found : state.pushes push with
    | none => simp [livePromiseFields, found] at present
    | some previous =>
      have bound := (valid.pushes push previous found).1
      exact (push_id_domain push).mpr bound
  have lookup := find_mapped_ids (livePromiseFields state) pushIdDomain push included
  cases found : state.pushes push <;>
    simpa [livePromises, livePromiseFields, found] using lookup

theorem live_promises_member {state : Connection} {push : Nat} {fields : Http3Spec.FieldList}
    (member : (push, fields) ∈ livePromises state) :
    ∃ previous raw, state.pushes push = some previous ∧ previous.fields = some raw ∧
      protocolFields raw = fields := by
  rw [livePromises] at member
  obtain ⟨id, _, present⟩ := List.mem_filterMap.mp member
  obtain ⟨value, found, equal⟩ := Option.map_eq_some_iff.mp present
  have identifier : id = push := congrArg Prod.fst equal
  subst id
  have projected : value = fields := congrArg Prod.snd equal
  subst value
  unfold livePromiseFields at found
  obtain ⟨raw, retained, pairs⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨previous, previousFound, rawFound⟩ := Option.bind_eq_some_iff.mp retained
  exact ⟨previous, raw, previousFound, rawFound, pairs⟩

theorem discarded_promises_lookup (state : Connection) (push : Nat) :
    push ∈ discardedPromises state ↔ DiscardedPush state push := by
  simp only [discardedPromises, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨And.right, fun discarded => ⟨discarded.1, discarded⟩⟩

theorem promise_snapshot_view {c : Config} {state : Connection} (valid : EncodingState state)
    (push : Nat) : PromiseView c state push (promiseSnapshot c state) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, discarded_promises_lookup state push, ?_⟩
  intro _
  exact live_promises_lookup valid push

/-- This projection supplies the receiving verdict at every reached state.
It does not assert that discarded response progress has a temporal protocol
history; that separate lifecycle relation must retain completed pushes. -/
theorem run_promiseFields_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (parent push : Nat) (message : Http3Spec.MsgState) (block : Bytes)
    (raw : List FieldLine) (recover : Bool) (client : c.role = .client)
    (bounded : VarInt push) (granted : ∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum)
    (notTunnel : message.tunnel = false) :
    PromiseRefines c state parent push (promiseSnapshot c state) message block raw recover
      (promiseFields c state parent push raw recover) :=
  promiseFields_refines c state parent push (promiseSnapshot c state) message block raw recover
    (promise_snapshot_view ((initial_encoding_state c negotiated).run configuration execution) push)
    client bounded granted notTunnel

#print axioms find_mapped_ids
#print axioms push_id_domain
#print axioms live_promises_lookup
#print axioms live_push_choices_lookup
#print axioms live_promises_member
#print axioms discarded_promises_lookup
#print axioms promise_snapshot_view
#print axioms run_promiseFields_refines

end Http3Engine.Refinement
