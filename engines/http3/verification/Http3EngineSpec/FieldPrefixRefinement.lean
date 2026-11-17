import Http3EngineSpec.FieldBodyRefinement

namespace Http3Engine.Refinement

/-- The protocol's stateful section decoder consumes precisely the prefix
and suffix returned by the shared syntactic reader. Invalid RIC/Base,
blocking, and the unblocked body remain distinct outcomes. -/
theorem parsed_prefix_protocol {limits : Qpack.Limits} {bytes rest : Bytes}
    {pfx : Qpack.Interface.Prefix}
    (parsed : Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest))
    (policy : Qpack.DecoderPolicy) (state : Qpack.DecoderState) (id : Nat) :
    Qpack.decodeSection limits policy state id bytes =
      match Qpack.decodeRequiredInsertCount state.maxTableCapacity state.table.insertCount pfx.encodedRequired with
      | none => .error Qpack.dfConnection
      | some required => match Qpack.decodeBase required pfx.sign pfx.delta with
        | none => .error Qpack.dfEither
        | some base =>
          if required > state.table.insertCount ∨ id ∈ Qpack.streamIds state.blocked then
            let ids := Qpack.blockedStreamIds state.blocked state.table.insertCount
            let ids := if required > state.table.insertCount ∧ id ∉ ids then id :: ids else ids
            if ids.length > state.blockedStreams then .error Qpack.dfConnection
            else .blocked ⟨id, required, base, rest⟩
          else Qpack.decodeBody limits policy state.table required base rest (Qpack.isRequestStream id) := by
  cases bytes with
  | nil => cases parsed
  | cons first tail =>
    simp only [Qpack.Interface.readPrefix] at parsed
    cases count : Qpack.readInt limits .requiredInsertCount 8 first tail with
    | error fault => simp [count] at parsed
    | ok pair =>
      rcases pair with ⟨encoded, suffix⟩
      cases suffix with
      | nil => simp [count] at parsed
      | cons second remaining =>
        simp only [count] at parsed
        cases delta : Qpack.readInt limits .deltaBase 7 second remaining with
        | error fault => simp [delta] at parsed
        | ok pair =>
          rcases pair with ⟨value, body⟩
          simp only [delta, Except.ok.injEq, Prod.mk.injEq] at parsed
          obtain ⟨rfl, rfl⟩ := parsed
          simp only [Qpack.decodeSection, count]
          cases Qpack.decodeRequiredInsertCount state.maxTableCapacity state.table.insertCount encoded with
          | none => rfl
          | some required =>
            simp only [delta]
            cases Qpack.decodeBase required (second.toNat ≥ 128) value <;> rfl

theorem parsed_section_parts {limits : Qpack.Limits} {bytes : Bytes}
    {pfx : Qpack.Interface.Prefix} {lines : List Rep}
    (parsed : Qpack.Interface.readSection limits bytes = .ok (pfx, lines)) :
    ∃ rest, Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest) ∧
      Qpack.Interface.readReps limits rest = .ok lines := by
  unfold Qpack.Interface.readSection at parsed
  cases head : Qpack.Interface.readPrefix limits bytes with
  | error fault => simp [head] at parsed
  | ok pair =>
    rcases pair with ⟨header, rest⟩
    cases body : Qpack.Interface.readReps limits rest with
    | error fault => simp [head, body] at parsed
    | ok reps =>
      simp only [head, body, Except.ok.injEq, Prod.mk.injEq] at parsed
      obtain ⟨rfl, rfl⟩ := parsed
      exact ⟨rest, rfl, body⟩

/-- The engine's invalid reconstructed prefix is the protocol decoder's
error on those same octets, with the scope the engine selects permitted. -/
theorem arrived_prefix_failure {limits : Qpack.Limits} {bytes rest : Bytes}
    {pfx : Qpack.Interface.Prefix}
    (parsed : Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest))
    (policy : Qpack.DecoderPolicy) (state : Qpack.DecoderState) (id : Nat)
    (lines : List Rep)
    (invalid : ¬ PrefixValid state.maxTableCapacity state.table.insertCount
      ((StartedSection.arrive state.maxTableCapacity state.table.insertCount none pfx).section lines)) :
    Qpack.SectionOutcomeAllowed limits policy state id bytes (.error Qpack.dfConnection) := by
  apply Or.inl
  have decoded := parsed_prefix_protocol parsed policy state id
  cases count : Qpack.decodeRequiredInsertCount state.maxTableCapacity state.table.insertCount pfx.encodedRequired with
  | none =>
    refine ⟨Qpack.dfConnection, ?_, ?_⟩
    · simpa [count] using decoded
    · simp [Qpack.QpackError.allows, Qpack.dfConnection]
  | some required =>
    cases base : Qpack.decodeBase required pfx.sign pfx.delta with
    | none =>
      refine ⟨Qpack.dfEither, ?_, ?_⟩
      · simpa [count, base] using decoded
      · simp [Qpack.QpackError.allows, Qpack.dfEither, Qpack.dfConnection]
    | some value =>
      exact False.elim (invalid (by simp [PrefixValid, StartedSection.arrive,
        StartedSection.section, reconstructRequired, prefixBase, count, base]))

/-- On an unblocked stream, a valid arrived prefix exposes exactly the
body suffix to the protocol decoder. The bounded body join can therefore
use the same octets, rather than an unrelated field-section witness. -/
theorem arrived_prefix_body {limits : Qpack.Limits} {bytes rest : Bytes}
    {pfx : Qpack.Interface.Prefix}
    (parsed : Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest))
    (policy : Qpack.DecoderPolicy) (state : Qpack.DecoderState) (id : Nat)
    (lines : List Rep)
    (valid : PrefixValid state.maxTableCapacity state.table.insertCount
      ((StartedSection.arrive state.maxTableCapacity state.table.insertCount none pfx).section lines))
    (covered : ((StartedSection.arrive state.maxTableCapacity state.table.insertCount none pfx).section lines).required ≤
      state.table.insertCount)
    (first : id ∉ Qpack.streamIds state.blocked) :
    Qpack.decodeSection limits policy state id bytes =
      Qpack.decodeBody limits policy state.table
        ((StartedSection.arrive state.maxTableCapacity state.table.insertCount none pfx).section lines).required
        ((StartedSection.arrive state.maxTableCapacity state.table.insertCount none pfx).section lines).base
        rest (Qpack.isRequestStream id) := by
  have decoded := parsed_prefix_protocol parsed policy state id
  change Qpack.decodeRequiredInsertCount state.maxTableCapacity state.table.insertCount pfx.encodedRequired =
      some ((StartedSection.arrive state.maxTableCapacity state.table.insertCount none pfx).section lines).required ∧
    Qpack.decodeBase ((StartedSection.arrive state.maxTableCapacity state.table.insertCount none pfx).section lines).required
      pfx.sign pfx.delta =
      some ((StartedSection.arrive state.maxTableCapacity state.table.insertCount none pfx).section lines).base at valid
  rw [valid.1] at decoded
  simp only at decoded
  rw [valid.2] at decoded
  simpa only [show ¬ ((StartedSection.arrive state.maxTableCapacity state.table.insertCount none pfx).section lines).required >
      state.table.insertCount from Nat.not_lt.mpr covered,
    first, or_self, ite_false] using decoded

#print axioms parsed_prefix_protocol
#print axioms parsed_section_parts
#print axioms arrived_prefix_failure
#print axioms arrived_prefix_body

end Http3Engine.Refinement
