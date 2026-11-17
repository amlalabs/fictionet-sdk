import Http3EngineSpec.BlockedRefinement
import Http3EngineSpec.InputRefinement
import Http3EngineSpec.SectionPrefix
import Http3EngineSpec.PrefixStateRun

namespace Http3Engine.Refinement

/-- The QPACK rule at the first integer of a field section: reconstruct
against arrival, then count distinct dependencies. This stage deliberately
does not invent a Delta Base or a completed field section. -/
inductive RequiredReceptionRefines (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (push : Option Nat) (encoded : Nat) : Connection → Prop where
  | invalid
      (failed : Qpack.decodeRequiredInsertCount (settingsValues c.localSettings).table
        state.qpack.decoding.insertCount encoded = none) :
      RequiredReceptionRefines c state id row push encoded (connectionError state .decompression)
  | held (required : Nat)
      (decoded : Qpack.decodeRequiredInsertCount (settingsValues c.localSettings).table
        state.qpack.decoding.insertCount encoded = some required)
      (within : (Qpack.blockedStreamIds (dependencyCounts (putStream state id
        { row with pending := [.required ⟨encoded, required, state.qpack.decoding.insertCount, push⟩] }))
          state.qpack.decoding.insertCount).length ≤ (settingsValues c.localSettings).blocked) :
      RequiredReceptionRefines c state id row push encoded (putStream state id
        { row with pending := [.required ⟨encoded, required, state.qpack.decoding.insertCount, push⟩] })
  | excess (required : Nat)
      (decoded : Qpack.decodeRequiredInsertCount (settingsValues c.localSettings).table
        state.qpack.decoding.insertCount encoded = some required)
      (exceeded : (settingsValues c.localSettings).blocked <
        (Qpack.blockedStreamIds (dependencyCounts (putStream state id
          { row with pending := [.required ⟨encoded, required, state.qpack.decoding.insertCount, push⟩] }))
            state.qpack.decoding.insertCount).length) :
      RequiredReceptionRefines c state id row push encoded (connectionError (putStream state id
        { row with pending := [.required ⟨encoded, required, state.qpack.decoding.insertCount, push⟩] }) .decompression)

theorem receive_required_refines {c : Config} {state : Connection} (valid : EncodingState state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (kind : row.kind ≠ .ignored)
    (push : Option Nat) (encoded : Nat)
    (placed : placementError c state row (match push with
      | none => .headers ⟨0, 0, 0, false, 0, []⟩
      | some p => .pushPromise p ⟨0, 0, 0, false, 0, []⟩) = none) :
    RequiredReceptionRefines c state id row push encoded
      (receiveSectionRequired c state id push encoded) := by
  classical
  have active : (!row.receivingOpen || row.kind == .ignored) = false := by simp [live, kind]
  have retained (required : Nat) := valid.putStream id
    { row with pending := [.required ⟨encoded, required, state.qpack.decoding.insertCount, push⟩] }
    (valid.streams id row found)
  cases push
  all_goals
    simp only at placed
    simp only [receiveSectionRequired, found, active, Bool.false_eq_true, ite_false, placed]
    cases decoded : reconstructRequired (settingsValues c.localSettings).table
        state.qpack.decoding.insertCount encoded with
    | none => exact .invalid decoded
    | some required =>
      simp only
      split
      · rename_i exceeded
        exact .excess required decoded ((blocked_limit_protocol (retained required) _).1 exceeded)
      · rename_i within
        exact .held required decoded (Nat.le_of_not_gt (fun large =>
          within ((blocked_limit_protocol (retained required) _).2 large)))

theorem run_receive_required_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (kind : row.kind ≠ .ignored)
    (push : Option Nat) (encoded : Nat)
    (placed : placementError c state row (match push with
      | none => .headers ⟨0, 0, 0, false, 0, []⟩
      | some p => .pushPromise p ⟨0, 0, 0, false, 0, []⟩) = none) :
    RequiredReceptionRefines c state id row push encoded
      (receiveSectionRequired c state id push encoded) :=
  receive_required_refines ((initial_encoding_state c negotiated).run configuration execution)
    found live kind push encoded placed

/-- Delta Base is interpreted using the saved RIC, even if insertions have
arrived since its first integer. A negative Base permits connection-level
QPACK_DECOMPRESSION_FAILED; a valid Base is stored exactly. -/
inductive PrefixReceptionRefines (state : Connection) (id : Nat) (row : Stream)
    (count : RequiredSection) (push : Option Nat) (pfx : Qpack.Interface.Prefix) : Connection → Prop where
  | invalid (failed : Qpack.decodeBase count.required pfx.sign pfx.delta = none)
      (scope : Qpack.dfEither.allows Qpack.dfConnection) :
      PrefixReceptionRefines state id row count push pfx (connectionError state .decompression)
  | accepted (base : Nat) (decoded : Qpack.decodeBase count.required pfx.sign pfx.delta = some base) :
      PrefixReceptionRefines state id row count push pfx (putStream state id
        { row with pending := [.started ⟨pfx, count.required, base, count.arrival, push⟩] })

theorem receive_prefix_refines {c : Config} {state : Connection} {id : Nat}
    {row : Stream} {count : RequiredSection} {push : Option Nat} {pfx : Qpack.Interface.Prefix}
    (found : state.streams id = some row) (pending : row.pending = [.required count])
    (ready : PrefixReady state id push pfx)
    (frozen : Qpack.decodeRequiredInsertCount (settingsValues c.localSettings).table
      count.arrival count.encoded = some count.required) :
    PrefixReceptionRefines state id row count push pfx (receiveSectionPrefix c state id push pfx) := by
  classical
  simp only [receiveSectionPrefix, found, pending, ready, ite_false,
    reconstructRequired, frozen, ne_eq, not_true_eq_false]
  cases decoded : prefixBase count.required pfx.sign pfx.delta with
  | none => exact .invalid decoded (by simp [Qpack.QpackError.allows, Qpack.dfEither, Qpack.dfConnection])
  | some base => exact .accepted base decoded

theorem run_receive_prefix_refines {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id : Nat} {push : Option Nat} {pfx : Qpack.Interface.Prefix}
    (ready : PrefixReady state id push pfx) :
    ∃ row count, state.streams id = some row ∧ row.pending = [.required count] ∧
      Qpack.decodeRequiredInsertCount (settingsValues c.localSettings).table
        count.arrival count.encoded = some count.required ∧
      PrefixReceptionRefines state id row count push pfx (receiveSectionPrefix c state id push pfx) := by
  have supplied := ready
  obtain ⟨row, count, found, live, pending, _⟩ := ready
  have frozen := run_prefix_state execution id row found live (.required count)
    (by simp [pending])
  exact ⟨row, count, found, pending, frozen, receive_prefix_refines found pending supplied frozen⟩

/-- Completion preserves the protocol count/Base pair validated at the
original arrival snapshot. No reconstruction against the newer table is
required or assumed. -/
theorem run_completed_prefix {c : Config} {negotiated : Negotiated}
    {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id : Nat} {sec : Section} (ready : SectionCompleteReady state id sec) :
    ∃ arrival, PrefixValid (settingsValues c.localSettings).table arrival sec := by
  obtain ⟨row, head, found, live, pending, same, _⟩ := ready
  have frozen := run_prefix_state execution id row found live (.started head)
    (by simp [pending])
  refine ⟨head.arrival, ?_⟩
  unfold PrefixValid
  rw [congrArg Section.encodedRequired same, congrArg Section.required same,
    congrArg Section.sign same, congrArg Section.delta same, congrArg Section.base same]
  exact frozen

#print axioms receive_required_refines
#print axioms run_receive_required_refines
#print axioms receive_prefix_refines
#print axioms run_receive_prefix_refines
#print axioms run_completed_prefix

end Http3Engine.Refinement
