import Http3EngineSpec

/-!
Field-section prefix admission, RFC 9204 sections 2.2.1 and 4.5.1.1.
These are engine transitions and concrete prefix runs. The actual byte-reader
and provider-lease composition is separate from this finite metadata contract.
-/

namespace Http3Engine.SectionPrefix

def current (s : Connection) (id : Nat) : Option StartedSection :=
  (s.streams id).bind fun row => match row.pending with
    | [.started head] => some head
    | _ => none

theorem current_ready {s : Connection} {id : Nat} (ready : SectionReady s id) : current s id = none := by
  cases found : s.streams id with
  | none => simp [current, found]
  | some row => simp [current, found, ready row found]

/-- A retained complete prefix has the exact cached RIC arrival snapshot and
passed both count and Base validation. Neither integer stage retains any
representations. RIC admission separately enforces the blocked-stream limit. -/
theorem receive_checked (c : Config) (s : Connection) (id : Nat) (push : Option Nat)
    (pfx : Qpack.Interface.Prefix) (ready : PrefixReady s id push pfx) :
    current (receiveSectionPrefix c s id push pfx) id = none ∨
      ∃ head, current (receiveSectionPrefix c s id push pfx) id = some head ∧
        head = StartedSection.arrive (settingsValues c.localSettings).table head.arrival push pfx ∧
        PrefixValid (settingsValues c.localSettings).table head.arrival (head.section []) := by
  classical
  have supplied := ready
  obtain ⟨row, count, found, _, pending, _, encoded, _, _⟩ := ready
  unfold receiveSectionPrefix
  simp only [found, pending, ite_eq_right (not_not_intro supplied)]
  split
  · exact Or.inl (by simp [current, connectionError, emit, found, pending])
  · rename_i checked
    have reconstructed := not_ne_iff.mp checked
    cases base : prefixBase count.required pfx.sign pfx.delta with
    | none => exact Or.inl (by simp [current, connectionError, emit, found, pending])
    | some value =>
      refine Or.inr ⟨⟨pfx, count.required, value, count.arrival, push⟩,
        by simp [current, putStream], ?_, ?_⟩
      · simp [StartedSection.arrive, ← encoded, reconstructed, base]
      · exact ⟨by simpa only [StartedSection.section, ← encoded] using reconstructed, base⟩

theorem required_step_ready {c : Config} {before after : Connection} {id : Nat}
    {push : Option Nat} {encoded : Nat}
    (step : Step c before (.sectionRequired id push encoded) after) : SectionReady before id := by
  rcases step with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, drain, _⟩
  · cases result with
    | core next core => cases core; assumption
    | escalate next _ _ core => cases core; assumption
    | errorResponse next _ _ _ _ _ _ core => cases core; assumption
    | finalInsteadOfContinue next _ _ _ _ _ _ core => cases core; assumption
    | otherOversizedStatus next _ _ _ _ _ _ core => cases core; assumption
    | cancelAfterReset _ _ _ input => cases input
  · cases drain

theorem prefix_step_ready {c : Config} {before after : Connection} {id : Nat}
    {push : Option Nat} {pfx : Qpack.Interface.Prefix}
    (step : Step c before (.sectionPrefix id push pfx) after) : PrefixReady before id push pfx := by
  rcases step with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, drain, _⟩
  · cases result with
    | core next core => cases core; assumption
    | escalate next _ _ core => cases core; assumption
    | errorResponse next _ _ _ _ _ _ core => cases core; assumption
    | finalInsteadOfContinue next _ _ _ _ _ _ core => cases core; assumption
    | otherOversizedStatus next _ _ _ _ _ _ core => cases core; assumption
    | cancelAfterReset _ _ _ input => cases input
  · cases drain

theorem complete_step_ready {c : Config} {before after : Connection} {id : Nat}
    {sec : Section} {duplicates excess repair : Bool}
    (step : Step c before (.sectionComplete id sec duplicates excess repair) after) :
    SectionCompleteReady before id sec := by
  rcases step with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, drain, _⟩
  · cases result with
    | core next core => cases core; assumption
    | escalate next _ _ core => cases core; assumption
    | errorResponse next _ _ _ _ _ _ core => cases core; assumption
    | finalInsteadOfContinue next _ _ _ _ _ _ core => cases core; assumption
    | otherOversizedStatus next _ _ _ _ _ _ core => cases core; assumption
    | cancelAfterReset _ _ _ input => cases input
  · cases drain

/-- Completeness and soundness together cannot consume a second prefix or a
section with absent dependencies. The source remains at the byte boundary. -/
theorem required_pending {σ : Type} {trust : SetupTrust} {impl : Interface.Engine σ}
    (ob : Interface.Obligations trust impl) {c : Config} {state : σ} {id : Nat}
    {push : Option Nat} {encoded : Nat} {row : Stream}
    (valid : ConfigValid c) (reachable : impl.Reachable trust c state)
    (found : (impl.view state).streams id = some row) (pending : row.pending ≠ []) :
    impl.step state (.sectionRequired id push encoded) = none := by
  cases taken : impl.step state (.sectionRequired id push encoded) with
  | none => rfl
  | some next =>
    have ready := required_step_ready (ob.stepSound c state _ next valid reachable taken)
    exact False.elim (pending (ready row found))

theorem completion_pending {σ : Type} {trust : SetupTrust} {impl : Interface.Engine σ}
    (ob : Interface.Obligations trust impl) {c : Config} {state : σ} {id : Nat} {sec : Section}
    {duplicates excess repair : Bool}
    (valid : ConfigValid c) (reachable : impl.Reachable trust c state)
    (blocked : ¬ SectionCompleteReady (impl.view state) id sec) :
    impl.step state (.sectionComplete id sec duplicates excess repair) = none := by
  cases taken : impl.step state (.sectionComplete id sec duplicates excess repair) with
  | none => rfl
  | some next =>
    exact False.elim (blocked (complete_step_ready (ob.stepSound c state _ next valid reachable taken)))

theorem prefix_pending {σ : Type} {trust : SetupTrust} {impl : Interface.Engine σ}
    (ob : Interface.Obligations trust impl) {c : Config} {state : σ} {id : Nat}
    {push : Option Nat} {pfx : Qpack.Interface.Prefix}
    (valid : ConfigValid c) (reachable : impl.Reachable trust c state)
    (blocked : ¬ PrefixReady (impl.view state) id push pfx) :
    impl.step state (.sectionPrefix id push pfx) = none := by
  cases taken : impl.step state (.sectionPrefix id push pfx) with
  | none => rfl
  | some next =>
    exact False.elim (blocked (prefix_step_ready (ob.stepSound c state _ next valid reachable taken)))

theorem completion_preserves_prefix {s : Connection} {id : Nat} {sec : Section}
    (ready : SectionCompleteReady s id sec) :
    ∃ row head, s.streams id = some row ∧ row.pending = [.started head] ∧
      sec.required = head.required ∧ sec.base = head.base ∧
      sec.encodedRequired = head.wire.encodedRequired ∧ sec.sign = head.wire.sign ∧ sec.delta = head.wire.delta := by
  obtain ⟨row, head, found, _, pending, same, _, _⟩ := ready
  exact ⟨row, head, found, pending, congrArg Section.required same,
    congrArg Section.base same, congrArg Section.encodedRequired same,
    congrArg Section.sign same, congrArg Section.delta same⟩

namespace Examples

def config : Config := { Http3Engine.Examples.config with role := .server, maxBidirectional := 100, bidirectionalCredit := 4096, localSettings := [⟨0x21, 0⟩, ⟨1, 64⟩, ⟨7, 1⟩, ⟨6, 4096⟩] }

theorem config_valid : ConfigValid config := by
  refine ⟨?_, rfl, by decide, by decide, by intro _; decide, ?_,
    by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩
  · refine ⟨?_, by decide +kernel, ⟨⟨0x21, 0⟩, by simp [config], rfl⟩⟩
    intro setting member
    have same : setting = ⟨0x21, 0⟩ ∨ setting = ⟨1, 64⟩ ∨ setting = ⟨7, 1⟩ ∨ setting = ⟨6, 4096⟩ := by
      simpa [config] using member
    rcases same with same | same | same | same <;> subst setting <;> unfold VarInt <;> decide +kernel
  · intro scheme valid
    exact valid
def row : Stream := { kind := .request, isLocal := false }
def encoder : Stream := { kind := .encoder, isLocal := false, sendingOpen := false }
def waiting : Connection := { putStream (putStream (initial config Http3Engine.Examples.negotiated) 0 row) 2 encoder with peerEncoder := some 2 }
def wire : Qpack.Interface.Prefix := ⟨2, false, 0⟩
def count : RequiredSection := ⟨2, 1, 0, none⟩
def head : StartedSection := ⟨wire, 1, 1, 0, none⟩
def staged : Connection := putStream waiting 0 { row with pending := [.required count] }

theorem blocked_only (id : Nat) : Blocked staged id ↔ id = 0 := by
  by_cases zero : id = 0
  · subst id
    simp [Blocked, staged, waiting, putStream, initial, DependenciesPresent, PrefixDependenciesPresent,
      count, row]
  · by_cases two : id = 2
    · subst id
      simp [Blocked, staged, waiting, putStream, initial, DependenciesPresent, PrefixDependenciesPresent,
        encoder, row]
    · simp [Blocked, staged, waiting, putStream, initial, zero, two]

theorem blocked_within : ¬ BlockedLimitExceeded 1 (Blocked staged) := by
  rintro ⟨ids, distinct, many, blocked⟩
  have subset : ids ⊆ [0] := by
    intro id member
    simp [(blocked_only id).1 (blocked id member)]
  have bound := distinct.length_le_of_subset subset
  simp only [List.length_cons, List.length_nil] at bound
  omega

theorem required_received : receiveSectionRequired config waiting 0 none 2 = staged := by
  classical
  have capacity : (settingsValues config.localSettings).table = 64 := by decide +kernel
  have blocked : (settingsValues config.localSettings).blocked = 1 := by decide +kernel
  have reconstructed : reconstructRequired 64 0 2 = some 1 := by decide +kernel
  have placement : placementError config waiting row (.headers Interface.unread) = none := by decide +kernel
  unfold receiveSectionRequired
  simp only [capacity, show waiting.qpack.decoding.insertCount = 0 from rfl,
    show waiting.streams 0 = some row from by simp [waiting, putStream], row,
    Bool.not_true, Bool.false_or]
  change (match placementError config waiting row (.headers Interface.unread) with
    | some error => connectionError waiting error
    | none => match reconstructRequired 64 0 2 with
      | none => connectionError waiting .decompression
      | some required =>
        let next := putStream waiting 0 { row with pending := [.required ⟨2, required, 0, none⟩] }
        if BlockedLimitExceeded (settingsValues config.localSettings).blocked (Blocked next)
          then connectionError waiting .decompression else next) = staged
  rw [placement, reconstructed, blocked]
  change (if BlockedLimitExceeded 1 (Blocked staged) then connectionError waiting .decompression else staged) = staged
  rw [ite_eq_right blocked_within]

theorem required_run : Run config waiting [.sectionRequired 0 none 2] staged := by
  apply Run.cons (next := staged)
  · have permitted : CoreStep config waiting (.sectionRequired 0 none 2) staged := by
      rw [← required_received]
      exact .sectionRequired waiting 0 none 2 (by simp)
        ⟨row, by simp [waiting, putStream], by simp [FramedSource, row]⟩
        (by simp [SectionReady, waiting, putStream, row])
    exact Or.inl ⟨rfl, by simp [InputReady, config, waiting, initial, putStream],
      staged, staged, .core _ permitted, .inl rfl,
      by simp [closeNotifications, staged, waiting, initial, putStream]⟩
  · exact .nil _

example : (staged.streams 0).map Stream.pending = some [.required count] ∧
    ¬ DataReady staged 0 ∧ ¬ SectionReady staged 0 := by
  simp [DataReady, SectionReady, staged, putStream]

example : (head.section []).lines = [] ∧ ¬ SectionCompleteReady staged 0 (head.section []) := by
  simp [SectionCompleteReady, staged, putStream, head, row, waiting, initial, StartedSection.section]

example : ¬ PrefixReady staged 0 none wire := by
  simp [PrefixReady, staged, putStream, row, count, waiting, initial]

def zeroBlocked : Config := { config with localSettings := [⟨0x21, 0⟩, ⟨1, 64⟩, ⟨7, 0⟩, ⟨6, 4096⟩] }

example : receiveSectionRequired zeroBlocked waiting 0 none 2 = connectionError waiting .decompression := by
  classical
  have tooMany : BlockedLimitExceeded 0 (Blocked staged) :=
    ⟨[0], by decide, by decide, by intro id member; simpa using (blocked_only id).2 (by simpa using member)⟩
  have capacity : (settingsValues zeroBlocked.localSettings).table = 64 := by decide +kernel
  have blocked : (settingsValues zeroBlocked.localSettings).blocked = 0 := by decide +kernel
  have reconstructed : reconstructRequired 64 0 2 = some 1 := by decide +kernel
  have placement : placementError zeroBlocked waiting row (.headers Interface.unread) = none := by decide +kernel
  unfold receiveSectionRequired
  simp only [capacity, show waiting.qpack.decoding.insertCount = 0 from rfl,
    show waiting.streams 0 = some row from by simp [waiting, putStream], row, Bool.not_true, Bool.false_or]
  change (match placementError zeroBlocked waiting row (.headers Interface.unread) with
    | some error => connectionError waiting error
    | none => match reconstructRequired 64 0 2 with
      | none => connectionError waiting .decompression
      | some required =>
        let next := putStream waiting 0 { row with pending := [.required ⟨2, required, 0, none⟩] }
        if BlockedLimitExceeded (settingsValues zeroBlocked.localSettings).blocked (Blocked next)
          then connectionError waiting .decompression else next) = connectionError waiting .decompression
  rw [placement, reconstructed, blocked]
  change (if BlockedLimitExceeded 0 (Blocked staged) then connectionError waiting .decompression else staged) = _
  rw [ite_eq_left tooMany]

example : reconstructRequired 64 0 wire.encodedRequired = some 1 ∧
    reconstructRequired 64 4 wire.encodedRequired = some 5 := by decide +kernel

noncomputable def advanced : Connection :=
  let sized := receiveEncoder config staged 2 (.setCapacity 64)
  let first := receiveEncoder config sized 2 (.insertLiteral [120] [121])
  let second := receiveEncoder config first 2 (.insertLiteral [120] [121])
  let third := receiveEncoder config second 2 (.insertLiteral [120] [121])
  receiveEncoder config third 2 (.insertLiteral [120] [121])

theorem advanced_table : advanced.qpack.decoding.insertCount = 4 ∧
    advanced.streams 0 = some { row with pending := [.required count] } ∧ advanced.closed = false := by
  decide +kernel

def body : Section := head.section []

noncomputable def prefixed : Connection := putStream advanced 0 { row with pending := [.started head] }

theorem prefix_ready : PrefixReady advanced 0 none wire := by
  refine ⟨_, count, advanced_table.2.1, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [advanced_table.1]
    decide +kernel
  · simp [PushReady, row]

theorem prefix_received : receiveSectionPrefix config advanced 0 none wire = prefixed := by
  classical
  have reconstructed : reconstructRequired (settingsValues config.localSettings).table 0 2 = some 1 := by decide +kernel
  have base : prefixBase 1 wire.sign wire.delta = some 1 := by decide +kernel
  simp only [receiveSectionPrefix, advanced_table.2.1, ite_eq_right (not_not_intro prefix_ready)]
  change (if reconstructRequired (settingsValues config.localSettings).table 0 2 ≠ some 1 then
    connectionError advanced .decompression
    else match prefixBase 1 wire.sign wire.delta with
      | none => connectionError advanced .decompression
      | some base => putStream advanced 0 { row with pending := [.started ⟨wire, 1, base, 0, none⟩] }) = prefixed
  rw [ite_eq_right (not_ne_iff.mpr reconstructed), base]
  rfl

theorem complete_ready : SectionCompleteReady prefixed 0 body := by
  refine ⟨{ row with pending := [.started head] }, head, by simp [prefixed, putStream], rfl, rfl, rfl, ?_, ?_⟩
  · change head.required ≤ advanced.qpack.decoding.insertCount
    rw [advanced_table.1]
    decide +kernel
  · simp [PushReady, row]

example : PrefixValid 64 0 body ∧ ¬ PrefixValid 64 4 body := by unfold PrefixValid; decide +kernel

example : ¬ SectionCompleteReady prefixed 0 { body with required := 5 } := by
  simp [SectionCompleteReady, prefixed, putStream, body, head, StartedSection.section]

example : dispatch config advanced (.resume 0 false false false) = none := by
  classical
  simp [dispatch, advanced_table.2.1, BatchPending, row]

/-- The section's original RIC survives four actual insertions. Its empty
field list is a malformed request, but successful QPACK decoding must still
ACK that original count before abandoning the request stream. -/
theorem completed : receiveSectionComplete config prefixed 0 body false false false =
    processFrame config (putStream prefixed 0 row) 0 row (.headers body) false false false := by
  classical
  have size : ¬ ∃ maximum, (settingsValues config.localSettings).fields = some maximum ∧ maximum < body.minimumSize := by
    simp [config, settingsValues, body, StartedSection.section, Section.minimumSize]
  have found : prefixed.streams 0 = some { row with pending := [.started head] } := by simp [prefixed, putStream]
  simp only [receiveSectionComplete, found, ite_eq_right (not_not_intro complete_ready), ite_eq_right size]
  rfl

noncomputable def acknowledged : Connection :=
  let next := putStream prefixed 0 row
  { next with qpack := { next.qpack with feedback := next.qpack.feedback ++ [(.sectionAck 0, 1)] } }

theorem completed_result : receiveSectionComplete config prefixed 0 body false false false =
    cancelStream config acknowledged 0 .message := by
  classical
  have invalid : ∀ authority : Bytes → Prop, ¬ ReceivingRequestFields [] authority := by
    intro authority accepted
    have bad := accepted.2.1
    change false = true at bad
    cases bad
  rw [completed]
  change decodeFrameSection config (putStream prefixed 0 row) 0 row (.headers body) body false false = _
  have decoded : decodeWithMaximum config.staticTable (putStream prefixed 0 row).qpack.decoding body
      (settingsValues config.localSettings).fields = .complete [] [] := by rfl
  simp only [decodeFrameSection, decoded, Bool.false_eq_true, false_and, ite_false,
    show body.required = 1 from rfl, Nat.one_ne_zero]
  change messageHeaders config acknowledged 0 row [] false = _
  have normalized : normalize [] = [] := rfl
  simp [messageHeaders, normalized, row, ReceivingResponse, config, fieldSize, invalid]

theorem completed_effects : (receiveSectionComplete config prefixed 0 body false false false).qpack.feedback =
    [(.sectionAck 0, 1), (.streamCancel 0, 0)] ∧
    (receiveSectionComplete config prefixed 0 body false false false).closed = false ∧
    ((receiveSectionComplete config prefixed 0 body false false false).streams 0).map Stream.pending = some [] := by
  rw [completed_result]
  simp [cancelStream, acknowledged, putStream, row, abandon, emit, config, settingsValues,
    prefixed, show advanced.qpack.feedback = [] from rfl, advanced_table.2.2]

private theorem live_edge {before after : Connection} {event : Event}
    (live : before.closed = false) (stays : after.closed = false)
    (current : before.restartPending = none) (core : CoreStep config before event after) :
    Step config before event after :=
  Or.inl ⟨live, by cases event <;> simp [InputReady, current, config], after, after, .core _ core, .inl rfl,
    by simp [closeNotifications, stays]⟩

/-- A complete typed run of the new ingress: RIC, five real encoder
instructions, Delta Base, then field-section completion. The split between
the prefix's integers is the reconstruction regression, not a clock delay. -/
theorem prefix_run : Run config waiting
    [.sectionRequired 0 none 2, .encoder 2 (.setCapacity 64),
      .encoder 2 (.insertLiteral [120] [121]), .encoder 2 (.insertLiteral [120] [121]),
      .encoder 2 (.insertLiteral [120] [121]), .encoder 2 (.insertLiteral [120] [121]),
      .sectionPrefix 0 none wire, .sectionComplete 0 body false false false]
    (receiveSectionComplete config prefixed 0 body false false false) := by
  let sized := receiveEncoder config staged 2 (.setCapacity 64)
  let first := receiveEncoder config sized 2 (.insertLiteral [120] [121])
  let second := receiveEncoder config first 2 (.insertLiteral [120] [121])
  let third := receiveEncoder config second 2 (.insertLiteral [120] [121])
  have initialStep : Step config waiting (.sectionRequired 0 none 2) staged := by
    cases required_run with
    | cons _ _ _ _ _ edge tail => cases tail; exact edge
  refine Run.cons _ staged _ _ _ initialStep ?_
  apply Run.cons (next := sized)
  · exact live_edge (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (.encoder staged 2 (.setCapacity 64) ⟨encoder, by decide +kernel, rfl, rfl⟩)
  apply Run.cons (next := first)
  · exact live_edge (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (.encoder sized 2 (.insertLiteral [120] [121]) ⟨encoder, by decide +kernel, rfl, rfl⟩)
  apply Run.cons (next := second)
  · exact live_edge (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (.encoder first 2 (.insertLiteral [120] [121]) ⟨encoder, by decide +kernel, rfl, rfl⟩)
  apply Run.cons (next := third)
  · exact live_edge (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (.encoder second 2 (.insertLiteral [120] [121]) ⟨encoder, by decide +kernel, rfl, rfl⟩)
  apply Run.cons (next := advanced)
  · exact live_edge (by decide +kernel) advanced_table.2.2 (by decide +kernel)
      (.encoder third 2 (.insertLiteral [120] [121]) ⟨encoder, by decide +kernel, rfl, rfl⟩)
  apply Run.cons (next := prefixed)
  · apply live_edge advanced_table.2.2 (by exact advanced_table.2.2) (by decide +kernel)
    rw [← prefix_received]
    exact .sectionPrefix advanced 0 none wire (by simp) prefix_ready
  apply Run.cons (next := receiveSectionComplete config prefixed 0 body false false false)
  · exact live_edge (by exact advanced_table.2.2) completed_effects.2.1 (by decide +kernel)
      (.sectionComplete prefixed 0 head Qpack.floorLimits [] false false false
        (by unfold VarInt; decide) (by rfl) complete_ready)
  exact .nil _

example : (receiveFinish config staged 0).closed = true ∧
    ((receiveFinish config staged 0).streams 0).map Stream.pending = some [] ∧
    (receiveFinish config staged 0).lower = [.close .frame] := by
  simp [receiveFinish, staged, putStream, row, connectionError, emit, waiting, initial]

example : placementError config waiting { row with receiving := { phase := .trailers } }
    (.headers body) = some .frameUnexpected := by decide +kernel

end Examples

#print axioms required_pending
#print axioms prefix_pending
#print axioms completion_pending
#print axioms completion_preserves_prefix
#print axioms receive_checked
#print axioms Examples.prefix_received
#print axioms Examples.required_run
#print axioms Examples.prefix_run
#print axioms Examples.completed_result

end Http3Engine.SectionPrefix
