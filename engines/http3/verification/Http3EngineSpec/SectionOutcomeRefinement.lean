import Http3EngineSpec.FieldPrefixRefinement
import Http3EngineSpec.BlockedInsertion

namespace Http3Engine.Refinement

open Classical

theorem parsed_prefix_faults {limits : Qpack.Limits} {bytes rest : Bytes}
    {pfx : Qpack.Interface.Prefix}
    (parsed : Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest))
    (state : Qpack.DecoderState) (id required base : Nat)
    (countValid : Qpack.decodeRequiredInsertCount state.maxTableCapacity state.table.insertCount
      pfx.encodedRequired = some required)
    (baseValid : Qpack.decodeBase required pfx.sign pfx.delta = some base) :
    Qpack.sectionFaults limits state id bytes =
      Qpack.representationFaults limits state.table (some (required, base)) (Qpack.isRequestStream id) rest := by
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
          simp [Qpack.sectionFaults, count, countValid, delta, baseValid]

/-- Every protocol-permitted body outcome lifts to the same complete
section octets once its actual prefix is valid and unblocked. This includes
independent representation faults and their allowed error scopes. -/
theorem body_outcome_lifts {limits : Qpack.Limits} {bytes rest : Bytes}
    {pfx : Qpack.Interface.Prefix}
    (parsed : Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest))
    (policy : Qpack.DecoderPolicy) (state : Qpack.DecoderState) (id required base : Nat)
    (countValid : Qpack.decodeRequiredInsertCount state.maxTableCapacity state.table.insertCount
      pfx.encodedRequired = some required)
    (baseValid : Qpack.decodeBase required pfx.sign pfx.delta = some base)
    (covered : required ≤ state.table.insertCount) (first : id ∉ Qpack.streamIds state.blocked)
    (outcome : Qpack.SectionOutcome)
    (body : Qpack.BodyOutcomeAllowed limits policy state.table required base rest
      (Qpack.isRequestStream id) outcome) :
    Qpack.SectionOutcomeAllowed limits policy state id bytes outcome := by
  have actual := parsed_prefix_protocol parsed policy state id
  rw [countValid] at actual
  simp only at actual
  rw [baseValid] at actual
  have unblocked : ¬ (required > state.table.insertCount ∨ id ∈ Qpack.streamIds state.blocked) :=
    not_or.mpr ⟨Nat.not_lt.mpr covered, first⟩
  simp only [unblocked, ite_false] at actual
  cases outcome with
  | error error =>
    rcases body with ⟨expected, failed, allows⟩ | ⟨expected, member, allows⟩
    · exact Or.inl ⟨expected, actual.trans failed, allows⟩
    · refine Or.inr ⟨expected, ?_, allows⟩
      rw [parsed_prefix_faults parsed state id required base countValid baseValid]
      exact member
  | blocked held => exact actual.trans body
  | decoded count fields => exact actual.trans body

/-- A stream whose pending list is empty contributes no held section to
the protocol's dependency snapshot, including FIN-only dependency entries. -/
theorem empty_not_held {state : Connection} {id : Nat} {row : Stream}
    (found : state.streams id = some row) (empty : row.pending = []) :
    id ∉ Qpack.streamIds (dependencyCounts state) := by
  intro member
  simp only [Qpack.streamIds, List.mem_eraseDups, List.mem_map, dependencyCounts, List.mem_flatMap] at member
  obtain ⟨entry, ⟨other, _, held⟩, same⟩ := member
  cases located : state.streams other with
  | none => simp [located] at held
  | some present =>
    simp only [located, List.mem_map] at held
    obtain ⟨pending, member, rfl⟩ := held
    dsimp only at same
    subst other
    rw [found] at located
    cases located
    simp [empty] at member

/-- Only dependency identities and counts are consulted on arrival of a
new section. Unread bodies in other streams are deliberately not modeled as
already decoded fields by this context. -/
def sectionContext (c : Config) (state : Connection) : Qpack.DecoderState :=
  { maxTableCapacity := (settingsValues c.localSettings).table
    blockedStreams := (settingsValues c.localSettings).blocked
    table := tableView state.qpack.decoding
    blocked := dependencyCounts state }

/-- On a blocked arrival, the reference decoder and the engine's queue
check select the same overflow error or the same saved RIC/Base/body. -/
theorem blocked_section_outcome {c : Config} {state : Connection} (valid : EncodingState state)
    {id : Nat} {row : Stream} (found : state.streams id = some row) (empty : row.pending = [])
    {limits : Qpack.Limits} {bytes rest : Bytes} {pfx : Qpack.Interface.Prefix}
    (parsed : Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest))
    {frame : Frame} {sec : Section} (hasSection : frame.sec = some sec)
    (countValid : Qpack.decodeRequiredInsertCount (settingsValues c.localSettings).table
      state.qpack.decoding.insertCount pfx.encodedRequired = some sec.required)
    (baseValid : Qpack.decodeBase sec.required pfx.sign pfx.delta = some sec.base)
    (waiting : state.qpack.decoding.insertCount < sec.required) (policy : Qpack.DecoderPolicy) :
    Qpack.decodeSection limits policy (sectionContext c state) id bytes =
      if BlockedLimitExceeded (settingsValues c.localSettings).blocked
          (Blocked (putStream state id { row with pending := [.frame frame] })) then
        .error Qpack.dfConnection
      else .blocked ⟨id, sec.required, sec.base, rest⟩ := by
  have actual := parsed_prefix_protocol parsed policy (sectionContext c state) id
  change Qpack.decodeRequiredInsertCount (sectionContext c state).maxTableCapacity
    (sectionContext c state).table.insertCount pfx.encodedRequired = some sec.required at countValid
  rw [countValid] at actual
  simp only at actual
  rw [baseValid] at actual
  simp only [sectionContext, tableView, waiting, true_or, ite_true] at actual
  have count : pendingRequired (.frame frame) = sec.required := by simp [pendingRequired, hasSection]
  have limit := inserted_limit_protocol valid found empty (.frame frame) (settingsValues c.localSettings).blocked
  rw [count] at limit
  simp only [protocolBlockedInsert, waiting, true_and] at limit
  simpa only [sectionContext, tableView, true_and, ← limit] using actual

/-- A bounded decoder either produces a permitted complete-section
outcome on the original octets, or exhibits a successfully resolved prefix
whose field-list size exceeds the configured refusal limit. -/
def BoundedSectionRefines (limits : Qpack.Limits) (policy : Qpack.DecoderPolicy)
    (state : Qpack.DecoderState) (id : Nat) (bytes : Bytes) (sec : Section)
    (maximum : Option Nat) : SectionDecoded → Prop
  | .invalid => Qpack.SectionOutcomeAllowed limits policy state id bytes (.error Qpack.dfConnection)
  | .oversized => ∃ limit front suffix pairs, maximum = some limit ∧
      sec.lines = front ++ suffix ∧
      front.mapM (fun rep => (Qpack.resolveRep state.table sec.required sec.base rep).toOption) = some pairs ∧
      limit < Http3Spec.fieldListSize (protocolFields (pairs.map Prod.fst))
  | .complete fields refs => Qpack.SectionOutcomeAllowed limits policy state id bytes
      (if policy.rejectExcessRequiredInsertCount = true ∧ requiredCount refs < sec.required then .error Qpack.dfConnection
       else .decoded sec.required fields)

theorem bounded_section_refines {limits : Qpack.Limits} {bytes rest : Bytes}
    {pfx : Qpack.Interface.Prefix} {sec : Section}
    (parsed : Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest))
    (body : Qpack.Interface.readReps limits rest = .ok sec.lines)
    (c : Config) (state : Connection) (id : Nat) (maximum : Option Nat) (reject : Bool)
    (countValid : Qpack.decodeRequiredInsertCount (settingsValues c.localSettings).table
      state.qpack.decoding.insertCount pfx.encodedRequired = some sec.required)
    (baseValid : Qpack.decodeBase sec.required pfx.sign pfx.delta = some sec.base)
    (covered : sec.required ≤ state.qpack.decoding.insertCount)
    (first : id ∉ Qpack.streamIds (dependencyCounts state)) :
    BoundedSectionRefines limits ⟨reject⟩ (sectionContext c state) id bytes sec maximum
      (decodeWithMaximum normativeStaticTable state.qpack.decoding sec maximum) := by
  have decoded := decode_body_refines (table := state.qpack.decoding) body maximum reject (Qpack.isRequestStream id)
  cases result : decodeWithMaximum normativeStaticTable state.qpack.decoding sec maximum with
  | invalid =>
    rw [result] at decoded
    exact body_outcome_lifts parsed ⟨reject⟩ (sectionContext c state) id sec.required sec.base
      countValid baseValid covered first (.error Qpack.dfConnection) decoded
  | oversized =>
    rw [result] at decoded
    exact decoded
  | complete fields refs =>
    rw [result] at decoded
    exact body_outcome_lifts parsed ⟨reject⟩ (sectionContext c state) id sec.required sec.base
      countValid baseValid covered first _ decoded.2

#print axioms parsed_prefix_faults
#print axioms body_outcome_lifts
#print axioms empty_not_held
#print axioms blocked_section_outcome
#print axioms bounded_section_refines

end Http3Engine.Refinement
