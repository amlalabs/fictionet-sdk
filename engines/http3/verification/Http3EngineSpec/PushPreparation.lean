import Http3EngineSpec.FieldPreparation
import Http3EngineSpec.MessageReceiving
import Http3EngineSpec.PeerPushRefinement

namespace Http3Engine.Refinement

theorem repair_fields_shared (fields : List FieldLine) :
    repairFields fields = Http3Spec.Fields.repair fields := by
  have authority : ascii ":authority" = Qpack.ascii ":authority" := by decide +kernel
  simp only [repairFields, Http3Spec.Fields.repair, PseudoOrder, values,
    Http3Spec.Fields.fieldValues, authority]
  split
  · rfl
  · split <;> rename_i equation <;> simp only [equation]
    split <;> simp_all

theorem prepare_fields_shared (fields : List FieldLine) (recover : Bool) :
    (if recover then repairFields (normalize fields) else normalize fields) =
      Http3Spec.Fields.prepare fields recover := by
  simp only [Http3Spec.Fields.prepare, repair_fields_shared, normalize]

/-- Supply the actual configured HTTP owner, on the actual decoded fields;
the projection makes no claim that compression metadata is invisible to it. -/
noncomputable def pushRules (c : Config) : Http3Spec.PushRules := by
  classical
  exact {
    label := "configured"
    knownSafe := fun fields => decide (c.http.safe fields)
    cacheable := fun fields => decide (c.http.cacheableRequest fields)
    authoritative := fun fields => decide (c.http.authoritative fields) }

theorem push_usable_shared (c : Config) (fields : List FieldLine)
    (grammar : ReceivingRequestFields fields c.http.mandatoryAuthority) :
    Http3Spec.pushFieldsUsable (pushRules c) fields = true ↔ PushRequest c fields := by
  classical
  have pairs : Http3Spec.semanticsFields (Http3Spec.Fields.pairs fields) =
      Http3Spec.Fields.projectFields fields := protocolFields_semantics fields
  have authority : Qpack.ascii ":authority" = ascii ":authority" := by decide +kernel
  have common : HttpSemantics.sectionFields .http3 .request (fun _ => false)
      (Http3Spec.Fields.projectFields fields) = true := grammar.1.1
  have strict : RequestFields fields c.http.mandatoryAuthority ↔
      HttpSemantics.contentLength .http3 (Http3Spec.Fields.projectFields fields) = .absent ∨
      ∃ amount, HttpSemantics.contentLength .http3 (Http3Spec.Fields.projectFields fields) = .value amount := by
    simp [RequestFields, Fields, common, grammar.1.2, grammar.2.1]
  cases length : HttpSemantics.contentLength .http3 (Http3Spec.Fields.projectFields fields) with
  | absent =>
    simp [Http3Spec.pushFieldsUsable, pushRules, Http3Spec.Fields.fieldValues,
      PushRequest, strict, values, Http3Spec.contentLengthOf, pairs, length,
      contentLength, Bool.and_eq_true, authority]
    tauto
  | invalid | repeated =>
    simp [Http3Spec.pushFieldsUsable, pushRules, Http3Spec.Fields.fieldValues,
      PushRequest, strict, values, Http3Spec.contentLengthOf, pairs, length,
      contentLength, authority]
  | value amount =>
    cases amount <;>
      simp [Http3Spec.pushFieldsUsable, pushRules, Http3Spec.Fields.fieldValues,
        PushRequest, strict, values, Http3Spec.contentLengthOf, pairs, length,
        contentLength, Bool.and_eq_true, authority]; tauto

/-- A promise arriving before its stream retains the same receiver choice
that a stream already present would receive from promiseFields. -/
theorem attached_prepared_fields (state : Connection) (id push : Nat) (row : Stream) :
    ((attachedPush state id push row).streams id).map Stream.requestFields =
      some (Http3Spec.Fields.prepare
        (((state.pushes push).getD { firstSeen := state.now }).fields.getD [])
        ((state.pushes push).getD { firstSeen := state.now }).repaired) := by
  simp [attachedPush, putStream, Http3Spec.Fields.prepare, ← repair_fields_shared, normalize]

theorem prepared_method_shared (fields : List FieldLine) (recover : Bool) :
    values (Http3Spec.Fields.prepare fields recover) ":method" = values fields ":method" := by
  rw [← prepare_fields_shared]
  exact method_preparation fields recover

#print axioms repair_fields_shared
#print axioms prepare_fields_shared
#print axioms push_usable_shared
#print axioms attached_prepared_fields
#print axioms prepared_method_shared

end Http3Engine.Refinement
