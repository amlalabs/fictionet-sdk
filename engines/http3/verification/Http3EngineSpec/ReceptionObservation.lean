import Http3EngineSpec.CompletedHistoryStability

namespace Http3Spec

/-- Exactly the saved-reception data inspected by late promise checks,
ended-history lookup, and local discard permission. Cached method/length
values are recomputed from the actual promise and final field list. -/
structure ReceptionObservation where
  id : Nat
  fields : Option FieldList
  content : Nat
  ended : Bool
  contentEnded : Bool
  deriving DecidableEq, Repr

def receptionObservation (reception : PushReception) : ReceptionObservation :=
  ⟨reception.id, reception.message.finalFields, reception.message.dataLen,
    reception.ended, reception.ended || reception.message.phase == .trailers⟩

def observedDeferredCheck (promised : List (Nat × FieldList)) (saved : ReceptionObservation) :
    List Err × List Err :=
  match promisedMethod promised saved.id, saved.fields with
  | some method, some fields =>
    let (bad, length, strict) := contentLengthRule
      (definedWithContent .push (some method) (statusOf fields)) (contentLengthOf fields)
    let (must, may) := if saved.contentEnded then
      endOfMessage { contentLength := length, clStrict := strict, dataLen := saved.content }
      else ([], match length with | some n => errIf (decide (n < saved.content)) msgErr | none => [])
    (errIf bad.must msgErr ++ must, errIf bad.may msgErr ++ may)
  | _, _ => ([], [])

theorem deferred_observation (promised : List (Nat × FieldList)) (reception : PushReception) :
    deferredPushCheck promised reception = observedDeferredCheck promised (receptionObservation reception) := by
  rfl

theorem deferred_observation_equal (promised : List (Nat × FieldList)) (first next : PushReception)
    (same : receptionObservation first = receptionObservation next) :
    deferredPushCheck promised first = deferredPushCheck promised next := by
  rw [deferred_observation, deferred_observation, same]

def ReceptionHistoryEquivalent (first next : List PushReception) : Prop :=
  (first.map receptionObservation).Perm (next.map receptionObservation)

theorem history_ended_equal {first next : List PushReception}
    (same : ReceptionHistoryEquivalent first next) (push : Nat) :
    first.any (fun reception => reception.id == push && reception.ended) =
      next.any (fun reception => reception.id == push && reception.ended) := by
  have mapped : (first.map receptionObservation).any (fun saved => saved.id == push && saved.ended) =
      (next.map receptionObservation).any (fun saved => saved.id == push && saved.ended) := same.any_eq
  simpa only [List.any_map, receptionObservation, Function.comp_def] using mapped

theorem history_discard_equal (first next : ConnState)
    (role : first.role = next.role) (same : ReceptionHistoryEquivalent first.receivedPushes next.receivedPushes)
    (push : Nat) : CanDiscardPush first push ↔ CanDiscardPush next push := by
  constructor
  · rintro ⟨client, reception, present, id, ended⟩
    have observed : receptionObservation reception ∈ next.receivedPushes.map receptionObservation :=
      same.mem_iff.mp (List.mem_map.mpr ⟨reception, present, rfl⟩)
    obtain ⟨other, found, equal⟩ := List.mem_map.mp observed
    exact ⟨role ▸ client, other, found,
      (congrArg ReceptionObservation.id equal).trans id,
      (congrArg ReceptionObservation.ended equal).trans ended⟩
  · rintro ⟨client, reception, present, id, ended⟩
    have observed : receptionObservation reception ∈ first.receivedPushes.map receptionObservation :=
      same.mem_iff.mpr (List.mem_map.mpr ⟨reception, present, rfl⟩)
    obtain ⟨other, found, equal⟩ := List.mem_map.mp observed
    exact ⟨role.symm ▸ client, other, found,
      (congrArg ReceptionObservation.id equal).trans id,
      (congrArg ReceptionObservation.ended equal).trans ended⟩

#print axioms deferred_observation_equal
#print axioms history_ended_equal
#print axioms history_discard_equal

end Http3Spec
