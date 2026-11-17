import Http3EngineSpec.PromiseLiveRefinement

namespace Http3Engine.Refinement

/-- A live pushed response contributes its actual retained receive state.
Closed/reset rows are handled by terminal transitions, not invented as live
history entries. This is a finite ghost projection of the existing catalog. -/
noncomputable def liveReception (state : Connection) (id : Nat) : Option Http3Spec.PushReception :=
  match state.streams id with
  | none => none
  | some row =>
    if row.receivingOpen then
      match row.kind with
      | .push push => some ⟨push, receivingMeaning row false, false⟩
      | _ => none
    else none

noncomputable def liveReceptions (state : Connection) : List Http3Spec.PushReception :=
  state.streamIds.filterMap (liveReception state)

noncomputable def livePromiseSnapshot (c : Config) (state : Connection) : Http3Spec.ConnState :=
  { promiseSnapshot c state with receivedPushes := liveReceptions state }

theorem live_reception_source {state : Connection} {id : Nat} {reception : Http3Spec.PushReception}
    (read : liveReception state id = some reception) :
    ∃ row, state.streams id = some row ∧ row.receivingOpen = true ∧
      row.kind = .push reception.id ∧ reception.message = receivingMeaning row false ∧ reception.ended = false := by
  unfold liveReception at read
  cases present : state.streams id with
  | none => simp [present] at read
  | some row =>
    simp only [present] at read
    split at read
    · rename_i live
      cases kind : row.kind <;> simp only [kind] at read <;> try cases read
      exact ⟨row, rfl, live, kind, rfl, rfl⟩
    · cases read

theorem live_reception_reads {state : Connection} {id push : Nat} {row : Stream}
    (found : state.streams id = some row) (live : row.receivingOpen = true) (kind : row.kind = .push push) :
    liveReception state id = some ⟨push, receivingMeaning row false, false⟩ := by
  simp [liveReception, found, live, kind]

theorem live_receptions_source {state : Connection} {reception : Http3Spec.PushReception}
    (member : reception ∈ liveReceptions state) :
    ∃ id row, id ∈ state.streamIds ∧ state.streams id = some row ∧ row.receivingOpen = true ∧
      row.kind = .push reception.id ∧ reception.message = receivingMeaning row false ∧ reception.ended = false := by
  obtain ⟨id, present, read⟩ := List.mem_filterMap.mp member
  obtain ⟨row, found, live, kind, meaning, ended⟩ := live_reception_source read
  exact ⟨id, row, present, found, live, kind, meaning, ended⟩

/-- Catalog completeness is Run-derived; no live pushed response can be
omitted from the connection history used for late declaration checks. -/
theorem live_receptions_complete {state : Connection} (encoding : EncodingState state)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (kind : row.kind = .push push) :
    (⟨push, receivingMeaning row false, false⟩ : Http3Spec.PushReception) ∈ liveReceptions state := by
  apply List.mem_filterMap.mpr
  exact ⟨id, (encoding.streamCatalog id).mpr ⟨row, found⟩, live_reception_reads found live kind⟩

theorem live_reception_id_injective {c : Config} {state : Connection} (context : PushContext c state)
    {first second : Nat} {left right : Http3Spec.PushReception}
    (firstRead : liveReception state first = some left) (secondRead : liveReception state second = some right)
    (same : left.id = right.id) : first = second := by
  obtain ⟨firstRow, firstFound, firstLive, firstKind, _, _⟩ := live_reception_source firstRead
  obtain ⟨secondRow, secondFound, _, secondKind, _, _⟩ := live_reception_source secondRead
  have client := (context.row firstFound).1 left.id firstKind firstLive
  obtain ⟨firstPromise, firstPromiseFound, firstLink, _⟩ := (context.row firstFound).2.1 client left.id firstKind
  obtain ⟨secondPromise, secondPromiseFound, secondLink, _⟩ := (context.row secondFound).2.1 client right.id secondKind
  rw [← same, firstPromiseFound] at secondPromiseFound
  cases secondPromiseFound
  exact Option.some.inj (firstLink.symm.trans secondLink)

theorem live_receptions_ids_distinct {c : Config} {state : Connection}
    (encoding : EncodingState state) (context : PushContext c state) :
    ((liveReceptions state).map Http3Spec.PushReception.id).Nodup := by
  rw [liveReceptions, List.map_filterMap]
  refine List.Nodup.filterMap ?_ encoding.streamDistinct
  intro first second push firstMember secondMember
  cases firstRead : liveReception state first with
  | none => simp [firstRead] at firstMember
  | some left =>
    cases secondRead : liveReception state second with
    | none => simp [secondRead] at secondMember
    | some right =>
      apply live_reception_id_injective context firstRead secondRead
      simp_all

theorem live_receptions_not_ended (state : Connection) :
    ∀ reception ∈ liveReceptions state, reception.ended = false := by
  intro reception member
  obtain ⟨_, _, _, _, _, _, _, ended⟩ := live_receptions_source member
  exact ended

theorem live_receptions_ended_any (state : Connection) (push : Nat) :
    (liveReceptions state).any (fun reception => reception.id == push && reception.ended) = false := by
  apply Bool.eq_false_iff.mpr
  intro positive
  obtain ⟨reception, member, selected⟩ := List.any_eq_true.mp positive
  simp [live_receptions_not_ended state reception member] at selected

theorem run_live_history_clean {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) :
    ∀ reception ∈ (livePromiseSnapshot c state).receivedPushes,
      (Http3Spec.deferredPushCheck (livePromiseSnapshot c state).promised reception).1 = [] := by
  intro reception member
  obtain ⟨id, row, _, found, live, kind, meaning, ended⟩ := live_receptions_source member
  have clear := run_live_push_deferred configuration execution
    (run_receiving_push_client execution found kind live) found kind live false
  have same : reception = ⟨reception.id, receivingMeaning row false, false⟩ := by
    cases reception
    simp_all
  rw [same]
  exact clear

theorem run_live_history_complete {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (kind : row.kind = .push push) :
    (⟨push, receivingMeaning row false, false⟩ : Http3Spec.PushReception) ∈
      (livePromiseSnapshot c state).receivedPushes :=
  live_receptions_complete ((initial_encoding_state c negotiated).run configuration execution) found live kind

#print axioms live_receptions_source
#print axioms live_receptions_complete
#print axioms live_receptions_ids_distinct
#print axioms live_receptions_ended_any
#print axioms run_live_history_clean
#print axioms run_live_history_complete

end Http3Engine.Refinement
