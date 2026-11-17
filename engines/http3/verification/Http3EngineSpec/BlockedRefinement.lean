import Http3EngineSpec.QueueInvariant

namespace Http3Engine.Refinement

/-- The dependency count of a retained complete or partly read section.
FIN and non-section frames add no QPACK dependency. -/
def pendingRequired : Pending → Nat
  | .frame frame => (frame.sec.map Section.required).getD 0
  | .started head => head.required
  | .required head => head.required
  | .finish => 0

/-- A statistics projection for `blockedStreamIds`, not a claim that the
unread Base or representation octets have already arrived. The protocol's
blocked-stream count depends only on stream identity and Required Insert
Count (RFC 9204 sections 2.1.2 and 2.2.1). -/
def dependencyCounts (state : Connection) : List Qpack.BlockedSection :=
  state.streamIds.flatMap fun id =>
    match state.streams id with
    | none => []
    | some row => row.pending.map fun pending => ⟨id, pendingRequired pending, 0, []⟩

theorem pending_dependencies (state : Connection) (row : Stream) :
    DependenciesPresent state row ∧ PrefixDependenciesPresent state row ↔
      ∀ pending ∈ row.pending, pendingRequired pending ≤ state.qpack.decoding.insertCount := by
  constructor
  · rintro ⟨complete, started⟩ pending member
    cases pending with
    | finish => exact Nat.zero_le _
    | required head => exact started _ member
    | started head => exact started _ member
    | frame frame =>
      cases sec : frame.sec with
      | none => simp [pendingRequired, sec]
      | some secValue =>
        simpa [pendingRequired, sec] using complete _ member frame secValue rfl sec
  · intro bounded
    constructor
    · rintro pending member frame secValue rfl sec
      simpa [pendingRequired, sec] using bounded _ member
    · intro pending member
      cases pending <;> first | trivial | exact bounded _ member

theorem blocked_dependency (state : Connection) (id : Nat) :
    Blocked state id ↔ ∃ row, state.streams id = some row ∧
      ∃ pending ∈ row.pending, state.qpack.decoding.insertCount < pendingRequired pending := by
  classical
  unfold Blocked
  simp only [← not_and_or, pending_dependencies, not_forall, not_le, exists_prop]

theorem dependency_count_member {state : Connection} (valid : EncodingState state) (id : Nat) :
    id ∈ Qpack.blockedStreamIds (dependencyCounts state) state.qpack.decoding.insertCount ↔
      Blocked state id := by
  classical
  rw [blocked_dependency]
  simp only [Qpack.blockedStreamIds, Qpack.streamIds, List.mem_eraseDups,
    List.mem_map, List.mem_filter, decide_eq_true_eq, dependencyCounts, List.mem_flatMap]
  constructor
  · rintro ⟨entry, ⟨⟨sid, member, held⟩, waiting⟩, rfl⟩
    cases found : state.streams sid with
    | none => simp [found] at held
    | some row =>
      simp only [found, List.mem_map] at held
      obtain ⟨pending, member, rfl⟩ := held
      exact ⟨row, found, pending, member, waiting⟩
  · rintro ⟨row, found, pending, member, waiting⟩
    refine ⟨⟨id, pendingRequired pending, 0, []⟩, ⟨?_, waiting⟩, rfl⟩
    refine ⟨id, (valid.streamCatalog id).2 ⟨row, found⟩, ?_⟩
    simp only [found, List.mem_map]
    exact ⟨pending, member, rfl⟩

private theorem erased_distinct (ids : List Nat) : ids.eraseDups.Nodup := by
  cases ids with
  | nil => simp
  | cons id ids =>
    rw [List.eraseDups_cons, List.nodup_cons]
    constructor
    · simp
    · exact erased_distinct (ids.filter fun other => !other == id)
termination_by ids.length
decreasing_by
  have bound := List.length_filter_le (fun other => !other == id) ids
  simp only [List.length_cons]
  omega

/-- The engine's finite-witness predicate counts exactly the distinct
blocked stream identities counted by the protocol, including partial RICs. -/
theorem blocked_limit_protocol {state : Connection} (valid : EncodingState state) (maximum : Nat) :
    BlockedLimitExceeded maximum (Blocked state) ↔
      maximum < (Qpack.blockedStreamIds (dependencyCounts state)
        state.qpack.decoding.insertCount).length := by
  classical
  constructor
  · rintro ⟨ids, distinct, large, blocked⟩
    have subset : ids ⊆ Qpack.blockedStreamIds (dependencyCounts state) state.qpack.decoding.insertCount := by
      intro id member
      exact (dependency_count_member valid id).2 (blocked id member)
    have length := distinct.length_le_of_subset subset
    omega
  · intro large
    refine ⟨_, ?_, large, ?_⟩
    · exact erased_distinct _
    · intro id member
      exact (dependency_count_member valid id).1 member

theorem run_stream_catalog {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) :
    state.streamIds.Nodup ∧ ∀ id, id ∈ state.streamIds ↔ ∃ row, state.streams id = some row := by
  have valid := (initial_encoding_state c negotiated).run configuration execution
  exact ⟨valid.streamDistinct, valid.streamCatalog⟩

theorem run_blocked_limit_protocol {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (maximum : Nat) :
    BlockedLimitExceeded maximum (Blocked state) ↔
      maximum < (Qpack.blockedStreamIds (dependencyCounts state)
        state.qpack.decoding.insertCount).length :=
  blocked_limit_protocol ((initial_encoding_state c negotiated).run configuration execution) maximum

#print axioms pending_dependencies
#print axioms dependency_count_member
#print axioms blocked_limit_protocol
#print axioms run_stream_catalog
#print axioms run_blocked_limit_protocol

end Http3Engine.Refinement
