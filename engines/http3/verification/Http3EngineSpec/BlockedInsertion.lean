import Http3EngineSpec.BlockedRefinement

namespace Http3Engine.Refinement

theorem blocked_present {state : Connection} {id : Nat} {row : Stream}
    (found : state.streams id = some row) :
    Blocked state id ↔ ∃ pending ∈ row.pending,
      state.qpack.decoding.insertCount < pendingRequired pending := by
  rw [blocked_dependency]
  constructor
  · rintro ⟨other, located, pending, member, waiting⟩
    rw [found] at located
    cases located
    exact ⟨pending, member, waiting⟩
  · rintro ⟨pending, member, waiting⟩
    exact ⟨row, found, pending, member, waiting⟩

/-- Starting the one new section adds its dependency and changes no other
stream's blockage. `SectionReady` supplies the empty preceding queue. -/
theorem blocked_insert {state : Connection} {id : Nat} {row : Stream}
    (found : state.streams id = some row) (empty : row.pending = [])
    (pending : Pending) (other : Nat) :
    Blocked (putStream state id { row with pending := [pending] }) other ↔
      Blocked state other ∨
        (other = id ∧ state.qpack.decoding.insertCount < pendingRequired pending) := by
  by_cases same : other = id
  · subst other
    rw [blocked_present (show (putStream state id { row with pending := [pending] }).streams id =
      some { row with pending := [pending] } by simp [putStream]), blocked_present found]
    simp [empty, putStream]
  · simp only [blocked_dependency]
    simp [putStream, same]

/-- The protocol's count after considering an incoming section, before
retaining that section. -/
def protocolBlockedInsert (state : Connection) (id required : Nat) : List Nat :=
  let ids := Qpack.blockedStreamIds (dependencyCounts state) state.qpack.decoding.insertCount
  if required > state.qpack.decoding.insertCount ∧ id ∉ ids then id :: ids else ids

theorem protocol_insert_distinct (state : Connection) (id required : Nat) :
    (protocolBlockedInsert state id required).Nodup := by
  unfold protocolBlockedInsert
  dsimp only
  split
  · rename_i fresh
    exact List.nodup_cons.mpr ⟨fresh.2, erased_distinct _⟩
  · exact erased_distinct _

theorem protocol_insert_member {state : Connection} (valid : EncodingState state)
    (id required other : Nat) :
    other ∈ protocolBlockedInsert state id required ↔
      Blocked state other ∨ (other = id ∧ state.qpack.decoding.insertCount < required) := by
  classical
  unfold protocolBlockedInsert
  dsimp only
  split
  · rename_i added
    simp only [List.mem_cons, dependency_count_member valid]
    tauto
  · rename_i added
    rw [dependency_count_member valid]
    constructor
    · exact Or.inl
    · rintro (old | ⟨rfl, waiting⟩)
      · exact old
      · by_contra unblocked
        exact added ⟨waiting, fun member => unblocked ((dependency_count_member valid _).1 member)⟩

/-- The engine checks after retaining the section; the protocol checks
before retaining it. Their distinct-stream counts are equal. -/
theorem inserted_count_protocol {state : Connection} (valid : EncodingState state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (empty : row.pending = []) (pending : Pending) :
    (Qpack.blockedStreamIds (dependencyCounts (putStream state id { row with pending := [pending] }))
      state.qpack.decoding.insertCount).length =
      (protocolBlockedInsert state id (pendingRequired pending)).length := by
  have next := valid.putStream id { row with pending := [pending] } (valid.streams id row found)
  have same (other : Nat) :
      other ∈ Qpack.blockedStreamIds (dependencyCounts (putStream state id { row with pending := [pending] }))
          state.qpack.decoding.insertCount ↔
        other ∈ protocolBlockedInsert state id (pendingRequired pending) := by
    exact (dependency_count_member next other).trans
      ((blocked_insert found empty pending other).trans
        (protocol_insert_member valid id (pendingRequired pending) other).symm)
  apply Nat.le_antisymm
  · exact (erased_distinct _).length_le_of_subset (fun other member => (same other).1 member)
  · exact (protocol_insert_distinct state id _).length_le_of_subset (fun other member => (same other).2 member)

theorem inserted_limit_protocol {state : Connection} (valid : EncodingState state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (empty : row.pending = []) (pending : Pending) (maximum : Nat) :
    BlockedLimitExceeded maximum (Blocked (putStream state id { row with pending := [pending] })) ↔
      maximum < (protocolBlockedInsert state id (pendingRequired pending)).length := by
  rw [blocked_limit_protocol (valid.putStream id _ (valid.streams id row found))]
  exact (congrArg (maximum < ·) (inserted_count_protocol valid found empty pending)).to_iff

#print axioms blocked_insert
#print axioms protocol_insert_member
#print axioms inserted_count_protocol
#print axioms inserted_limit_protocol

end Http3Engine.Refinement
