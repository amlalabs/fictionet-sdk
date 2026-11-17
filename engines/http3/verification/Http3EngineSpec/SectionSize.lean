import Http3EngineSpec

/-!
Field-size admission before blocked representation retention. RFC 9114
sections 4.2.2 and 10.5.1; RFC 9204 sections 2.2.1, 7.3 and 7.4.
The bound is derived only from SETTINGS_MAX_FIELD_SECTION_SIZE. In particular,
an indexed field costs at least its mandatory thirty-two-byte overhead even
when the referenced field is not yet available.
-/

namespace Http3Engine.SectionSize

theorem resolve_minimum {staticTable : List FieldLine} {table : Table} {sec : Section}
    {rep : Rep} {field : FieldLine} {reference : Option Nat}
    (decoded : resolveLine staticTable table sec rep = some (field, reference)) :
    representationMinimum rep ≤ field.name.length + field.value.length + 32 := by
  cases rep with
  | indexed _ => simp [representationMinimum]
  | literalRef never source value =>
    cases resolved : resolveReference staticTable table sec source with
    | none => simp [resolveLine, resolved] at decoded
    | some pair =>
      simp only [resolveLine, resolved, Option.map_some, Option.some.injEq, Prod.mk.injEq] at decoded
      rcases decoded with ⟨rfl, _⟩
      simp [representationMinimum]
  | literal never nameBytes value =>
    simp only [resolveLine, Option.some.injEq, Prod.mk.injEq] at decoded
    rcases decoded with ⟨rfl, _⟩
    exact Nat.le_refl _

theorem decoded_lines_minimum (staticTable : List FieldLine) (table : Table) (sec : Section)
    (lines : List Rep) (decoded : List (FieldLine × Option Nat))
    (parsed : lines.mapM (resolveLine staticTable table sec) = some decoded) :
    (lines.map representationMinimum).sum ≤ fieldSize (decoded.map Prod.fst) := by
  induction lines generalizing decoded with
  | nil => simp at parsed; subst decoded; exact Nat.le_refl _
  | cons rep rest ih =>
    simp only [List.mapM_cons, bind, Option.bind] at parsed
    cases first : resolveLine staticTable table sec rep with
    | none => simp [first] at parsed
    | some pair =>
      simp only [first] at parsed
      cases tail : rest.mapM (resolveLine staticTable table sec) with
      | none => simp [tail] at parsed
      | some pairs =>
        simp only [tail, pure, Option.some.injEq] at parsed
        subst decoded
        have head := resolve_minimum first
        have remaining := ih pairs tail
        simp only [List.map_cons, List.sum_cons, fieldSize] at remaining ⊢
        omega

theorem decoded_minimum {staticTable : List FieldLine} {table : Table} {sec : Section}
    {fields : List FieldLine} {refs : List Nat}
    (decoded : decodeSection staticTable table sec = some (fields, refs)) :
    sec.minimumSize ≤ fieldSize fields := by
  unfold decodeSection at decoded
  cases parsed : sec.lines.mapM (resolveLine staticTable table sec) with
  | none => simp [parsed] at decoded
  | some pairs =>
    simp only [parsed, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at decoded
    rcases decoded with ⟨rfl, _⟩
    exact decoded_lines_minimum _ _ _ _ _ parsed

/-- A field section within the advertised limit cannot fail this precheck.
This holds for every table in which it eventually decodes, including one
reached after QPACK unblocks. No smaller private receive cap is introduced. -/
theorem entitled_not_refused {staticTable : List FieldLine} {table : Table} {sec : Section}
    {fields : List FieldLine} {refs : List Nat} {maximum : Nat}
    (decoded : decodeSection staticTable table sec = some (fields, refs))
    (within : fieldSize fields ≤ maximum) : ¬ maximum < sec.minimumSize := by
  have lower := decoded_minimum decoded
  omega

theorem representation_floor (rep : Rep) : 32 ≤ representationMinimum rep := by
  cases rep <;> simp [representationMinimum]

theorem rows_bounded (lines : List Rep) :
    32 * lines.length ≤ (lines.map representationMinimum).sum := by
  induction lines with
  | nil => simp
  | cons rep rest ih =>
    have positive := representation_floor rep
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one, List.map_cons, List.sum_cons]
    omega

theorem storage_bounded (lines : List Rep) :
    (lines.map Interface.Output.representation).sum ≤ (lines.map representationMinimum).sum := by
  induction lines with
  | nil => exact Nat.le_refl _
  | cons rep rest ih =>
    have one : Interface.Output.representation rep ≤ representationMinimum rep := by
      cases rep <;> simp [Interface.Output.representation, representationMinimum] <;> omega
    simp only [List.map_cons, List.sum_cons]
    omega

theorem receive_oversized {c : Config} {s : Connection} {id : Nat} {r : Stream} {frame : Frame}
    {sec : Section} {maximum : Nat} {duplicates excess repair : Bool}
    (found : s.streams id = some r) (reading : r.receivingOpen = true) (kind : r.kind ≠ .ignored)
    (placed : placementError c s r frame = none) (section_ : frame.sec = some sec)
    (pfx : PrefixValid (settingsValues c.localSettings).table s.qpack.decoding.insertCount sec)
    (advertised : (settingsValues c.localSettings).fields = some maximum)
    (oversized : maximum < sec.minimumSize) :
    receiveFrame c s id frame duplicates excess repair = oversizedHeaders c s id r := by
  simp [receiveFrame, found, reading, kind, placed, section_, pfx, advertised, oversized]

/-- The retained representation storage and its descriptor count have bounds
derived from the advertised field maximum, even before dynamic references can
be resolved. The header prefix has fixed-size scalar storage in the parser. -/
theorem retained_storage {sec : Section} {maximum : Nat} (fits : sec.minimumSize ≤ maximum) :
    Interface.Output.sectionStorage sec ≤ 1 + maximum ∧ 32 * sec.lines.length ≤ maximum := by
  have bytes := storage_bounded sec.lines
  have rows := rows_bounded sec.lines
  unfold Interface.Output.sectionStorage
  unfold Section.minimumSize at fits
  omega

theorem receive_refused_or_bounded {c : Config} {s : Connection} {id : Nat} {r : Stream}
    {frame : Frame} {sec : Section} {maximum : Nat} {duplicates excess repair : Bool}
    (found : s.streams id = some r) (reading : r.receivingOpen = true) (kind : r.kind ≠ .ignored)
    (placed : placementError c s r frame = none) (section_ : frame.sec = some sec)
    (pfx : PrefixValid (settingsValues c.localSettings).table s.qpack.decoding.insertCount sec)
    (advertised : (settingsValues c.localSettings).fields = some maximum) :
    receiveFrame c s id frame duplicates excess repair = oversizedHeaders c s id r ∨
      (Interface.Output.sectionStorage sec ≤ 1 + maximum ∧ 32 * sec.lines.length ≤ maximum) := by
  by_cases within : sec.minimumSize ≤ maximum
  · exact Or.inr (retained_storage within)
  · exact Or.inl (receive_oversized found reading kind placed section_ pfx advertised (by omega))

/-- One-pass accumulation of representations. A complete oversized section
is never required before refusal: every literal or indexed field advances
the necessary uncompressed-size lower bound. The surrounding byte adapter
must reserve the protocol refusal before committing the completing input. -/
structure Builder where
  reversed : List Rep := []
  minimum : Nat := 0
  deriving DecidableEq, Repr

def Builder.Bounded (maximum : Nat) (builder : Builder) : Prop :=
  builder.minimum = (builder.reversed.map representationMinimum).sum ∧ builder.minimum ≤ maximum

def Builder.offer (maximum : Nat) (builder : Builder) (rep : Rep) : Option Builder :=
  if builder.minimum + representationMinimum rep ≤ maximum then
    some ⟨rep :: builder.reversed, builder.minimum + representationMinimum rep⟩
  else none

def Builder.finish (builder : Builder) (pfx : Section) : Section :=
  { pfx with lines := builder.reversed.reverse }

theorem builder_start (maximum : Nat) : ({} : Builder).Bounded maximum := by
  simp [Builder.Bounded]

theorem offer_bounded {maximum : Nat} {before after : Builder} {rep : Rep}
    (bounded : before.Bounded maximum) (accepted : before.offer maximum rep = some after) :
    after.Bounded maximum := by
  unfold Builder.offer at accepted
  split at accepted
  · cases accepted
    refine ⟨?_, by assumption⟩
    simp [bounded.1, Nat.add_comm]
  · cases accepted

theorem offer_refuses {maximum : Nat} {builder : Builder} {rep : Rep} :
    builder.offer maximum rep = none ↔ maximum < builder.minimum + representationMinimum rep := by
  simp [Builder.offer]

theorem builder_storage {maximum : Nat} {builder : Builder} (bounded : builder.Bounded maximum)
    (pfx : Section) :
    Interface.Output.sectionStorage (builder.finish pfx) ≤ 1 + maximum ∧
      32 * builder.reversed.length ≤ maximum := by
  have same : (builder.finish pfx).minimumSize = builder.minimum := by
    simp [Builder.finish, Section.minimumSize, List.map_reverse, bounded.1]
  have stored := retained_storage (sec := builder.finish pfx) (maximum := maximum)
    (by rw [same]; exact bounded.2)
  simpa [Builder.finish] using stored

/-- Refusal at any prefix is justified by the size of every successful
eventual decoding. Missing dynamic entries cannot turn this into rejection of
an entitled field section when the table later arrives. -/
theorem offer_refusal_justified {maximum : Nat} {builder : Builder} {rep : Rep}
    {sec : Section} {future : List Rep} {staticTable : List FieldLine} {table : Table}
    {fields : List FieldLine} {refs : List Nat}
    (bounded : builder.Bounded maximum) (refused : builder.offer maximum rep = none)
    (lines : sec.lines = builder.reversed.reverse ++ rep :: future)
    (decoded : decodeSection staticTable table sec = some (fields, refs)) :
    maximum < fieldSize fields := by
  have tooLarge := offer_refuses.1 refused
  have necessary := decoded_minimum decoded
  simp only [Section.minimumSize, lines, List.map_append, List.map_cons, List.sum_append,
    List.sum_cons, List.map_reverse, List.sum_reverse] at necessary
  have cache := bounded.1
  omega

/-- A failed builder offer supplies the actual engine refusal guard. Its
threshold is exactly the advertised maximum, not another parser capacity. -/
theorem offer_refusal_ready {c : Config} {s : Connection} {id : Nat} {row : Stream}
    {head : StartedSection} {builder : Builder} {rep : Rep}
    (found : s.streams id = some row) (open_ : row.receivingOpen = true)
    (started : row.pending = [.started head])
    (refused : builder.offer c.fieldMax rep = none) :
    SectionTooLargeReady c s id (builder.minimum + representationMinimum rep) :=
  ⟨offer_refuses.1 refused, row, head, found, open_, started⟩

theorem partial_step_ready {c : Config} {before after : Connection} {id minimum : Nat}
    (step : Step c before (.sectionTooLarge id minimum) after) :
    SectionTooLargeReady c before id minimum := by
  rcases step with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, drain, _⟩
  · cases result with
    | core next core => cases core; assumption
    | escalate next _ _ core => cases core; assumption
    | errorResponse next _ _ _ _ _ _ core => cases core; assumption
    | finalInsteadOfContinue next _ _ _ _ _ _ core => cases core; assumption
    | otherOversizedStatus next _ _ _ _ _ _ core => cases core; assumption
    | cancelAfterReset _ _ _ input => cases input
  · cases drain

/-- The implementation's actual gate cannot refuse a size prefix at or
below the advertised maximum by selecting the early-oversized transition. -/
theorem entitled_prefix_not_refused {σ : Type} {trust : SetupTrust} {impl : Interface.Engine σ}
    (correct : Interface.Obligations trust impl) {c : Config} {state : σ} {id minimum : Nat}
    (valid : ConfigValid c) (reachable : impl.Reachable trust c state) (within : minimum ≤ c.fieldMax) :
    impl.step state (.sectionTooLarge id minimum) = none := by
  cases taken : impl.step state (.sectionTooLarge id minimum) with
  | none => rfl
  | some next =>
      have excessive := (partial_step_ready (correct.stepSound c state _ next valid reachable taken)).1
      omega

namespace Examples

def config : Config := { Http3Engine.Examples.config with role := .server, localSettings := [⟨0x21, 0⟩, ⟨1, 34⟩, ⟨7, 1⟩, ⟨6, 34⟩], maxBidirectional := 100, bidirectionalCredit := 1 }

theorem config_valid : ConfigValid config := by
  refine ⟨?_, rfl, by decide, by decide, by intro _; decide, ?_,
    by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩
  · refine ⟨?_, by decide +kernel, ⟨⟨0x21, 0⟩, by simp [config], rfl⟩⟩
    intro setting member
    have same : setting = ⟨0x21, 0⟩ ∨ setting = ⟨1, 34⟩ ∨ setting = ⟨7, 1⟩ ∨ setting = ⟨6, 34⟩ := by
      simpa [config] using member
    rcases same with same | same | same | same <;> subst setting <;> unfold VarInt <;> decide +kernel
  · intro scheme valid
    exact valid

def row : Stream := { kind := .request, isLocal := false }
def waiting : Connection := putStream (initial config Http3Engine.Examples.negotiated) 0 row
def one : Section := ⟨1, 0, 2, true, 0, [.indexed (.postBase 0)]⟩
def two : Section := { one with lines := one.lines ++ one.lines }
noncomputable def retained : Connection := receiveFrame config waiting 0 (.headers one) false false false
noncomputable def refused : Connection := receiveFrame config waiting 0 (.headers two) false false false
def pendingState : Connection := putStream waiting 0 { row with pending := [.frame (.headers one)] }

def partialHead : StartedSection := ⟨⟨0, false, 0⟩, 0, 0, 0, none⟩
def partialRow : Stream := { row with pending := [.started partialHead] }
def partialState : Connection := putStream waiting 0 partialRow
noncomputable def partialRefused : Connection := receiveSectionTooLarge config partialState 0

theorem partial_ready : SectionTooLargeReady config partialState 0 35 := by
  change SectionTooLargeReady config partialState 0
    (({} : Builder).minimum + representationMinimum (.literal false [120] [121, 122]))
  apply offer_refusal_ready (row := partialRow) (head := partialHead)
  · simp [partialState, putStream]
  · rfl
  · rfl
  · decide +kernel

example : ¬ SectionTooLargeReady config waiting 0 35 := by
  rintro ⟨_, foundRow, head, found, _, started⟩
  have same : foundRow = row := by simpa [waiting, putStream] using found.symm
  subst foundRow
  cases started

example : ¬ SectionTooLargeReady config partialState 0 34 := by
  intro ready
  have impossible := ready.1
  change 34 < 34 at impossible
  omega

example : ({} : Builder).offer config.fieldMax (.literal false [120] [121, 122]) = none := by
  decide +kernel

theorem partial_effects : partialRefused.lower =
    [.frame 0 (.headers (literalSection (statusFields 431))), .finish 0, .stop 0 .noError] ∧
    partialRefused.qpack.feedback = [(.streamCancel 0, 0)] ∧
    (partialRefused.streams 0).map Stream.pending = some [] ∧ partialRefused.closed = false := by
  decide +kernel

example : Step config partialState (.sectionTooLarge 0 35) partialRefused := by
  have parsed : Qpack.Interface.readReps Qpack.floorLimits [0x21, 120, 2, 121, 122] =
      .ok [.literal false [120] [121, 122]] := by decide +kernel
  refine Or.inl ⟨by decide +kernel, ?_, partialRefused, partialRefused,
    .core _ (.sectionTooLarge _ _ Qpack.floorLimits [0x21, 120, 2, 121, 122]
      [.literal false [120] [121, 122]] (by unfold VarInt; decide) parsed partial_ready), .inl rfl, ?_⟩
  · simp [InputReady, partialState, waiting, initial, putStream, config]
  · simp [closeNotifications, partial_effects.2.2.2]

example : (receiveSectionTooLarge config
    { partialState with qpack := { partialState.qpack with feedback := [(.sectionAck 4, 1)] } } 0).qpack.feedback =
      [(.sectionAck 4, 1), (.streamCancel 0, 0)] := by decide +kernel

theorem pending_within : ¬ BlockedLimitExceeded 1 (Blocked pendingState) := by
  rintro ⟨ids, distinct, many, blocked⟩
  have subset : ids ⊆ [0] := by
    intro id member
    obtain ⟨r, found, _⟩ := blocked id member
    have same : id = 0 := by
      by_contra different
      have absent : pendingState.streams id = none := by
        simp [pendingState, waiting, putStream, initial, different]
      rw [absent] at found
      cases found
    simp [same]
  have bound := distinct.length_le_of_subset subset
  simp only [List.length_cons, List.length_nil] at bound
  omega

example : PrefixValid 34 0 one ∧ PrefixValid 34 0 two := by unfold PrefixValid; decide +kernel
example : one.minimumSize = 32 ∧ two.minimumSize = 64 := by decide +kernel

example : ({} : Builder).offer 34 (.indexed (.postBase 0)) =
    some ⟨[.indexed (.postBase 0)], 32⟩ := by decide +kernel
example : (Builder.mk [.indexed (.postBase 0)] 32).offer 34 (.indexed (.postBase 0)) = none := by
  decide +kernel
example : ({} : Builder).offer 34 (.literal false [120] [121]) =
    some ⟨[.literal false [120] [121]], 34⟩ := by decide +kernel
example : ({} : Builder).offer 34 (.literal false [120] [121, 122]) = none := by decide +kernel

example : (retained.streams 0).map Stream.pending = some [.frame (.headers one)] ∧
    retained.closed = false := by
  classical
  have validPrefix : PrefixValid 34 0 one := by unfold PrefixValid; decide +kernel
  have safe : ¬ BlockedLimitExceeded (settingsValues config.localSettings).blocked
      (Blocked pendingState) := pending_within
  have found : waiting.streams 0 = some row := by simp [waiting, putStream]
  have parsed : receiveFrame config waiting 0 (.headers one) false false false = pendingState := by
    unfold receiveFrame
    simp only [found]
    have placement : placementError config waiting row (.headers one) = none := by decide +kernel
    have prefixSafe : ¬ ∃ sec, (Frame.headers one).sec = some sec ∧
        ¬ PrefixValid (settingsValues config.localSettings).table waiting.qpack.decoding.insertCount sec := by
      rintro ⟨sec, same, bad⟩
      cases same
      exact bad validPrefix
    have placementSafe : ¬ ∃ error, placementError config waiting row (.headers one) = some error := by
      simp [placement]
    have sizeSafe : ¬ ∃ sec maximum, (Frame.headers one).sec = some sec ∧
        (settingsValues config.localSettings).fields = some maximum ∧ maximum < sec.minimumSize := by
      simp [Frame.sec, config, settingsValues, one, Section.minimumSize, representationMinimum]
    have mustBlock : (Frame.headers one).unknownType = false ∧
        (row.pending ≠ [] ∨ ¬ PushReady waiting row ∨ ∃ sec, (Frame.headers one).sec = some sec ∧
          waiting.qpack.decoding.insertCount < sec.required) ∧
        (row.kind = .request ∨ ∃ push, row.kind = .push push) :=
      ⟨rfl, Or.inr (Or.inr ⟨one, rfl, by decide⟩), Or.inl rfl⟩
    rw [ite_eq_right (show ¬¬row.receivingOpen by decide), ite_eq_right (show row.kind ≠ .ignored by decide),
      ite_eq_right placementSafe, ite_eq_right prefixSafe, ite_eq_right sizeSafe, ite_eq_left mustBlock]
    rw [show row.pending = [] from rfl]
    change (if BlockedLimitExceeded (settingsValues config.localSettings).blocked (Blocked pendingState) then connectionError pendingState .decompression else pendingState) = _
    rw [ite_eq_right safe]
  rw [retained, parsed]
  simp [pendingState, waiting, putStream, initial]

example : refused = oversizedHeaders config waiting 0 row := by
  apply receive_oversized (sec := two) (maximum := 34)
  · simp [waiting, putStream]
  · rfl
  · decide
  · decide +kernel
  · rfl
  · unfold PrefixValid; decide +kernel
  · decide +kernel
  · decide +kernel

example : (oversizedHeaders config waiting 0 row).lower =
    [.frame 0 (.headers (literalSection (statusFields 431))), .finish 0, .stop 0 .noError] ∧
    (oversizedHeaders config waiting 0 row).qpack.feedback = [(.streamCancel 0, 0)] := by decide +kernel

example : promiseFields { config with role := .client } waiting 0 0 (targetFields "GET" "/") false =
    cancelStream { config with role := .client } waiting 0 .message := by
  have oversized : 34 < fieldSize (targetFields "GET" "/") := by decide +kernel
  simp [promiseFields, waiting, putStream, initial, config, DiscardedPush, grantedPushes,
    settingsValues, oversized]

end Examples

#print axioms decoded_minimum
#print axioms entitled_not_refused
#print axioms retained_storage
#print axioms receive_oversized
#print axioms offer_bounded
#print axioms builder_storage
#print axioms receive_refused_or_bounded
#print axioms offer_refusal_justified
#print axioms offer_refusal_ready
#print axioms partial_step_ready
#print axioms entitled_prefix_not_refused
#print axioms Examples.partial_effects

end Http3Engine.SectionSize
