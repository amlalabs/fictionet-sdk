import Http2EngineSpec

namespace Http2Spec.Interface.Reading

/-- RFC 9113 section 3.4: one wrong octet already disproves the client magic. -/
theorem bad_magic (s : State) (expected : expectsMagic s = true) :
    MagicRejected s [0] = true := by
  simp only [MagicRejected, expected, Bool.true_and]
  decide +kernel

/-- The former magic obligation reported the complete preface length even
    when the transport had supplied only its first, already wrong, octet. -/
def FormerMagic {σ : Type} (e : Engine σ) : Prop :=
  ∀ cfg s bs, e.Reachable cfg s → MagicRejected (e.view s) bs = true →
    e.read s bs = some (.decoderError .protocolError, Http2.clientMagic.length)

/-- Bounded ownership transfer cannot satisfy the former magic obligation.
    RFC 9113 section 3.4 requires rejection, not consumption of absent bytes. -/
theorem former_magic_no_model {σ : Type} (e : Engine σ) (former : FormerMagic e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s)
    (expected : expectsMagic (e.view s) = true)
    (bounded : ∀ bs input n, e.read s bs = some (input, n) → n ≤ bs.length) : False := by
  have read := former cfg s [0] reachable (bad_magic (e.view s) expected)
  have bound := bounded [0] _ _ read
  change 24 ≤ 1 at bound
  omega

/-- The constructor and magic fields of the former published obligations.
    Already this subset is inconsistent with bounded transport consumption. -/
structure FormerObligations {σ : Type} (e : Engine σ) : Prop where
  start : ∀ cfg, (e.start cfg).map e.view = cfg.start
  magic : FormerMagic e

/-- A valid server setup, with implementation-chosen HPACK integer limits. -/
def server : Config := {
  role := .server
  ours := {}
  hpack := { maxValue := fun _ => 65535, maxOctets := fun _ => 8 } }

theorem server_starts :
    ∃ state, server.start = some state ∧ expectsMagic state = true := by
  exact ⟨_, rfl, rfl⟩

/-- The contradiction is reachable from an ordinary valid constructor;
    refusing every server setup does not evade the former obligations. -/
theorem former_server_no_model {σ : Type} (e : Engine σ) (h : FormerObligations e)
    (bounded : ∀ cfg s, e.Reachable cfg s →
      ∀ bs input n, e.read s bs = some (input, n) → n ≤ bs.length) : False := by
  obtain ⟨state, started, expected⟩ := server_starts
  have start := h.start server
  rw [started] at start
  cases hs : e.start server with
  | none => simp [hs] at start
  | some s =>
    simp only [hs, Option.map_some, Option.some.injEq] at start
    have reachable : e.Reachable server s := .start s hs
    apply former_magic_no_model e h.magic server s reachable
    · simpa only [start] using expected
    · exact bounded server s reachable

/-- Every read under the corrected obligations transfers only supplied
    octets, including invalid magic and early frame rejection. -/
theorem read_used {σ : Type} (e : Engine σ) (h : Obligations e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s)
    (bs : Bytes) (input : Input) (n : Nat)
    (read : e.read s bs = some (input, n)) : n ≤ bs.length := by
  cases rejected : MagicRejected (e.view s) bs with
  | false =>
    obtain ⟨_, _, _, wire, _, _⟩ := h.read cfg s bs input n reachable rejected read
    exact wire.1
  | true =>
    have magic := h.magic cfg s bs reachable rejected
    rw [read] at magic
    have counts : n = min bs.length Http2.clientMagic.length :=
      congrArg Prod.snd (Option.some.inj magic)
    rw [counts]
    exact Nat.min_le_left _ _

/-- A read from any transport is a peer input and does not wait on local
    submission capacity. The count concerns the actual framing prefix.
    Owner decision 1: a DATA frame read must keep its stream's 64-bit
    content count below 2^64 (`fit`, the decision's run hypothesis); every
    other frame read has no count to keep. -/
theorem read_admitted {σ : Type} {e : Engine σ} (h : Obligations e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s)
    (bytes : Bytes) (input : Input) (used : Nat)
    (read : e.read s bytes = some (input, used))
    (fit : input.countsFit (e.view s)) :
    0 < used ∧ (e.step s input).1 = true := by
  have shape : 0 < used ∧
      (input.localSubmission = false ∧ input.supported (e.view s) = true) := by
    cases rejected : MagicRejected (e.view s) bytes with
    | true =>
      rw [h.magic cfg s bytes reachable rejected] at read
      cases read
      have nonempty : bytes ≠ [] := by
        intro empty
        simp [MagicRejected, empty] at rejected
      have size := List.length_pos_iff.mpr nonempty
      have magic : Http2.clientMagic.length = 24 := by decide
      exact ⟨by omega, rfl, rfl⟩
    | false =>
      obtain ⟨header, decoded, _, wire, report, _⟩ :=
        h.read cfg s bytes input used reachable rejected read
      refine ⟨?_, ?_⟩
      · rcases wire.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
      · cases decoded with
        | ok frame =>
          rcases report with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, (Input.supported_receive _ _ _).mpr fit⟩
        | error violation =>
          obtain ⟨rfl, _⟩ := report
          unfold violationInput
          split <;> exact ⟨rfl, rfl⟩
  obtain ⟨options, accepted, _⟩ := h.step cfg s input reachable
  exact ⟨shape.1, accepted.symm.trans (by simp only [admitted, shape.2.2, shape.2.1, Bool.not_false, Bool.true_or, Bool.and_self])⟩

/-- The wire log identifies a single consumed range. A header rejected
    by the codec still supplies its stream ID; a bad client magic has none. -/
structure Receipt where
  offset : Nat
  octets : Nat
  stream : Option Nat
  deriving DecidableEq, Repr

structure ReceiveResult (σ : Type) where
  state : σ
  receipt : Receipt

def receipt (s : State) (bytes : Bytes) (offset used : Nat) : Receipt :=
  let stream := if MagicRejected s bytes then none else
    (Http2.parseHeader (bytes.drop (magicLength s))).map (fun (h, _) => h.streamId)
  ⟨offset, used, stream⟩

/-- The byte driver hands one receipt to its log when it commits a read.
    It advances the byte offset by the receipt length. The separate HTTP
    application notices describe the semantic outcome of whole sections. -/
def receiveOctets (e : Engine σ) (s : σ) (offset : Nat) (bytes : Bytes) :
    Option (ReceiveResult σ) := do
  let (input, used) ← e.read s bytes
  let (accepted, next) := e.step s input
  if accepted then some ⟨next, receipt (e.view s) bytes offset used⟩ else none

theorem receiveOctets_reports_prefix {σ : Type} {e : Engine σ} (h : Obligations e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s) (offset : Nat)
    (bytes : Bytes) (input : Input) (used : Nat)
    (read : e.read s bytes = some (input, used))
    (fit : input.countsFit (e.view s)) :
    receiveOctets e s offset bytes =
      some ⟨(e.step s input).2, receipt (e.view s) bytes offset used⟩ ∧
      0 < used ∧ used ≤ bytes.length := by
  obtain ⟨positive, accepted⟩ := read_admitted h cfg s reachable bytes input used read fit
  exact ⟨by simp [receiveOctets, read, accepted], positive,
    read_used e h cfg s reachable bytes input used read⟩

/-- The former one-octet counterexample is rejected by the corrected
    obligations, rather than being hidden behind an unreachable state. -/
theorem corrected_rejects_former {σ : Type} (e : Engine σ) (h : Obligations e) :
    ¬ FormerMagic e := by
  intro former
  exact former_server_no_model e ⟨h.start, former⟩ (read_used e h)

/-- RFC 9113 section 3.4: invalid one-octet input consumes one octet;
    a complete invalid preface consumes 24, leaving any following bytes. -/
example : min [0].length Http2.clientMagic.length = 1 ∧
    min (List.replicate 25 (0 : UInt8)).length Http2.clientMagic.length = 24 := by
  decide +kernel

/-- RFC 9113 section 6.3: a PRIORITY length of four is rejected from the
    nine header octets, without pretending to consume the missing payload. -/
def shortPriority : Http2.FrameHeader := ⟨4, 2, 0, false, 3⟩

def priorityError : Http2.Violation :=
  ⟨.priorityLength, .stream 3, .frameSizeError, true⟩

theorem short_priority_header :
    Http2.Interface.ReadAllowed Http2.minMaxFrameSize (Http2.encodeHeader shortPriority)
      (.early shortPriority priorityError) := by
  refine ⟨⟨[], by decide +kernel⟩, by decide +kernel, ?_⟩
  intro _ v member _
  have singleton : Http2.Interface.headerViolations Http2.minMaxFrameSize shortPriority =
      [priorityError] := by decide +kernel
  rw [singleton] at member
  simp only [List.mem_singleton] at member
  subst v
  decide +kernel

/-- The former wire branch counted the advertised payload on both paths. -/
def FormerReadWire (limit magic : Nat) (bs : Bytes) (h : Http2.FrameHeader)
    (d : Except Http2.Violation Frame) (used : Nat) : Prop :=
  used = magic + 9 + h.length ∧
    ((∃ p, Http2.Interface.ReadAllowed limit (bs.drop magic) (.frame h p d (bs.drop used))) ∨
      ∃ v, d = .error v ∧
        Http2.Interface.ReadAllowed limit (bs.drop magic) (.early h v))

theorem former_short_priority :
    FormerReadWire Http2.minMaxFrameSize 0 (Http2.encodeHeader shortPriority)
      shortPriority (.error priorityError) 13 :=
  ⟨rfl, .inr ⟨priorityError, rfl, short_priority_header⟩⟩

theorem short_priority_accepted :
    ReadWire Http2.minMaxFrameSize 0 (Http2.encodeHeader shortPriority)
      shortPriority (.error priorityError) 9 :=
  ⟨by decide +kernel, .inr ⟨priorityError, rfl, rfl, short_priority_header⟩⟩

/-- The former advertised-length count is now rejected on the same input. -/
theorem short_priority_no_absent_payload :
    ¬ ReadWire Http2.minMaxFrameSize 0 (Http2.encodeHeader shortPriority)
      shortPriority (.error priorityError) 13 := by
  intro h
  have impossible := h.1
  change 13 ≤ 9 at impossible
  omega

/-- RFC 9113 section 6.7: a complete PING consumes its header and eight
    opaque octets, leaving the following octet with the transport. -/
theorem complete_ping_leaves_suffix :
    let frame : Frame := .ping false [0, 1, 2, 3, 4, 5, 6, 7]
    ReadWire Http2.minMaxFrameSize 0 (Http2.encode frame ++ [255])
      frame.header (.ok frame) 17 := by
  dsimp
  refine ⟨by decide +kernel, .inl ⟨[0, 1, 2, 3, 4, 5, 6, 7], rfl, ?_⟩⟩
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms former_magic_no_model
#print axioms former_server_no_model
#print axioms read_used
#print axioms corrected_rejects_former
#print axioms former_short_priority
#print axioms short_priority_accepted
#print axioms short_priority_no_absent_payload
#print axioms complete_ping_leaves_suffix

end Http2Spec.Interface.Reading
