import Http3EngineSpec.LedgerPushHistory

namespace Http3Engine.Refinement

theorem receiving_observation_same (old next : Stream) (push : Nat) (firstInterim nextInterim ended : Bool)
    (receiving : next.receiving = old.receiving) :
    Http3Spec.receptionObservation ⟨push, receivingMeaning next nextInterim, ended⟩ =
      Http3Spec.receptionObservation ⟨push, receivingMeaning old firstInterim, ended⟩ := by
  cases phase : old.receiving.phase <;>
    simp [Http3Spec.receptionObservation, receivingMeaning, receiving, phase]
  cases firstInterim <;> cases nextInterim <;> rfl

theorem prepared_request_observation (row : Stream) (fields : List FieldLine)
    (push : Nat) (interim ended : Bool) :
    Http3Spec.receptionObservation ⟨push, receivingMeaning { row with requestFields := fields } interim, ended⟩ =
      Http3Spec.receptionObservation ⟨push, receivingMeaning row interim, ended⟩ :=
  receiving_observation_same row _ push interim interim ended rfl

theorem completed_cache_observation (row : Stream) (push : Nat) (interim : Bool) :
    Http3Spec.receptionObservation
        ⟨push, receivingMeaning { row with receiving := { row.receiving with phase := .finished, complete := true } } interim, true⟩ =
      Http3Spec.receptionObservation ⟨push, receivingMeaning row interim, true⟩ := by
  simp [Http3Spec.receptionObservation, receivingMeaning]

theorem filter_map_agree {α β : Type} (items : List α) (first next : α → Option β)
    (same : ∀ item ∈ items, first item = next item) : items.filterMap first = items.filterMap next := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.filterMap_cons, same item List.mem_cons_self,
      ih (fun other member => same other (List.mem_cons_of_mem item member))]

theorem filter_map_replace {α : Type} (ids : List Nat) (id : Nat)
    (f : Nat → Option α) (next : Option α) (distinct : ids.Nodup) (present : id ∈ ids) :
    (ids.filterMap (fun sid => if sid = id then next else f sid)).Perm
      (next.toList ++ ids.filterMap (fun sid => if sid = id then none else f sid)) := by
  induction ids with
  | nil => simp at present
  | cons sid rest ih =>
    have nodup := List.nodup_cons.mp distinct
    by_cases same : sid = id
    · subst sid
      have noChange : ∀ item ∈ rest, item ≠ id := by
        intro item member equal
        exact nodup.1 (equal ▸ member)
      have original : rest.filterMap (fun sid => if sid = id then next else f sid) = rest.filterMap f := by
        apply filter_map_agree
        intro item member
        simp [noChange item member]
      have removed : rest.filterMap (fun sid => if sid = id then none else f sid) = rest.filterMap f := by
        apply filter_map_agree
        intro item member
        simp [noChange item member]
      cases next <;> simp [original, removed]
    · have member : id ∈ rest := (List.mem_cons.mp present).resolve_left (Ne.symm same)
      have tail := ih nodup.2 member
      cases found : f sid with
      | none => simpa only [List.filterMap_cons, same, ↓reduceIte, found] using tail
      | some value =>
        cases next with
        | none => simpa only [List.filterMap_cons, same, ↓reduceIte, found, Option.toList_none, List.nil_append] using tail.cons value
        | some replacement =>
          have moved := (tail.cons value).trans (List.Perm.swap replacement value _)
          simpa only [List.filterMap_cons, same, ↓reduceIte, found, Option.toList_some,
            List.singleton_append, List.append] using moved

def rowReception (row : Stream) : Option Http3Spec.PushReception :=
  if row.receivingOpen then match row.kind with
    | .push push => some ⟨push, receivingMeaning row false, false⟩
    | _ => none
  else none

theorem live_reception_of_row (state : Connection) (id : Nat) :
    liveReception state id = (state.streams id).bind rowReception := by
  unfold liveReception
  cases state.streams id <;> rfl

theorem live_reception_updated (state : Connection) (id : Nat) (row : Stream) (other : Nat) :
    liveReception (Http3Engine.putStream state id row) other =
      if other = id then rowReception row else liveReception state other := by
  by_cases same : other = id <;>
    simp only [live_reception_of_row, Http3Engine.putStream, same, ↓reduceIte, Option.bind_some]

theorem live_receptions_updated (state : Connection) (id : Nat) (row : Stream)
    (present : id ∈ state.streamIds) :
    liveReceptions (Http3Engine.putStream state id row) =
      state.streamIds.filterMap (fun other => if other = id then rowReception row else liveReception state other) := by
  have catalog : (Http3Engine.putStream state id row).streamIds = state.streamIds := by
    simp [Http3Engine.putStream, present]
  unfold liveReceptions
  rw [catalog]
  exact filter_map_agree _ _ _ (fun other _ => live_reception_updated state id row other)

theorem live_history_remove_row {c : Config} {state : Connection} (context : PushContext c state)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (kind : row.kind = .push push) :
    state.streamIds.filterMap (fun other => if other = id then none else liveReception state other) =
      (liveReceptions state).filter (fun reception => reception.id != push) := by
  rw [liveReceptions, List.filter_filterMap]
  apply filter_map_agree
  intro other _
  by_cases same : other = id
  · subst other
    simp [live_reception_reads found live kind, Option.filter]
  · cases read : liveReception state other with
    | none => simp [same]
    | some reception =>
      have different : reception.id ≠ push := by
        intro equal
        exact same (live_reception_id_injective context read (live_reception_reads found live kind) equal)
      simp [same, different, Option.filter]

/-- Updating an existing live push row performs the protocol's replacement
of that push's progress, modulo the irrelevant stream-catalog order. -/
theorem live_history_replace {c : Config} {state : Connection}
    (encoding : EncodingState state) (context : PushContext c state)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (kind : row.kind = .push push) (next : Stream) :
    (liveReceptions (Http3Engine.putStream state id next)).Perm
      ((rowReception next).toList ++ (liveReceptions state).filter (fun reception => reception.id != push)) := by
  have present := (encoding.streamCatalog id).mpr ⟨row, found⟩
  rw [live_receptions_updated state id next present, ← live_history_remove_row context found live kind]
  exact filter_map_replace state.streamIds id (liveReception state) (rowReception next) encoding.streamDistinct present

#print axioms receiving_observation_same
#print axioms prepared_request_observation
#print axioms completed_cache_observation
#print axioms filter_map_replace
#print axioms live_history_replace

end Http3Engine.Refinement
