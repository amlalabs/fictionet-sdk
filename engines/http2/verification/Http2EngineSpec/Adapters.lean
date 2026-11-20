import Http2EngineSpec.Agreement
import Http2EngineSpec.Progress
import Http2EngineSpec.Capacity
import Http2EngineSpec.Reading

/-!
The HTTP/2 boundary maps preserve the RFC engine relation `Step`, including
its accepted/busy result `Submission`. These are spec-level statements for
engines satisfying `Obligations`; no HTTP/2 Rust engine exists in this tree.

The extension record in `Layers.Extension` describes negotiation. It has no
transition callback. Receiver choices are already quantified by `Step`; no
unchecked extension function is called by these adapters. No observed-world
deviation is introduced here.

`Agreement.sendInputs` offers commands, rather than executing a retry loop.
Its local commands can be busy: the producer must keep them until accepted.
The notice alphabet mapping is not a successful incremental receive call to
the shared complete-message HTTP endpoint; that separate seam remains open.
-/

namespace Http2Spec.Interface.Adapters

open Agreement

/-- TLS control messages are reported exactly at HTTP/2's forbidden boundary;
    permitted server messages and pre-preface renegotiation give no command. -/
theorem tls_received_cases (s : State) (event : Layers.TlsEvent) :
    (Layers.tlsReceived s event = some (.decoderError .protocolError) ↔
      (event = .renegotiation ∧ s.engine.prefaceReceived = true) ∨
      (event = .certificateRequest ∧ s.engine.role = .client)) ∧
    (Layers.tlsReceived s event = none ↔
      (event = .renegotiation ∧ s.engine.prefaceReceived = false) ∨
      (event = .certificateRequest ∧ s.engine.role = .server)) := by
  cases event <;> cases role : s.engine.role <;> cases preface : s.engine.prefaceReceived <;>
    simp [Layers.tlsReceived, role, preface]

/-- TLS's selected protocol error is accepted by the actual engine step.
    There is no alternative state-changing path around `Submission`. -/
theorem tls_received_submission {σ : Type} {e : Engine σ} (h : Obligations e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s)
    (event : Layers.TlsEvent) (input : Input)
    (selected : Layers.tlsReceived (e.view s) event = some input) :
    input = .decoderError .protocolError ∧ (e.step s input).1 = true ∧
    Submission (e.view s) input true (e.view (e.step s input).2) ∧
    Step (e.view s) input (e.view (e.step s input).2) := by
  have input_eq : input = .decoderError .protocolError := by
    cases event <;> unfold Layers.tlsReceived at selected <;>
      split at selected <;> simp_all
  subst input
  obtain ⟨options, accepted, advanced⟩ := h.step cfg s _ reachable
  have taken : (e.step s (.decoderError .protocolError)).1 = true := by
    rw [← accepted]
    rfl
  exact ⟨rfl, taken, ⟨options, accepted.trans taken, advanced⟩, ⟨options, advanced⟩⟩

/-- A rejected DATA or PRIORITY frame retains its stream-size error; other
    codec violations become connection errors, as RFC 9113 section 5.4.1
    permits. In every case it is a peer fact rather than a local submission. -/
theorem violation_input_nonlocal (header : Http2.FrameHeader) (v : Http2.Violation) :
    (violationInput header v).localSubmission = false := by
  unfold violationInput
  split <;> rfl

/-- Rejection scope is preserved exactly for the two frame-size stream
    errors the frame codec reports. All other codec violations take the
    allowed connection-error path, without changing their reported code. -/
theorem violation_input_scope (header : Http2.FrameHeader) (v : Http2.Violation) :
    (∀ stream, v.scope = .stream stream →
      Http2.FrameType.ofNat header.type = .data →
      violationInput header v = .frameSizeError stream (.data header.length)) ∧
    (∀ stream, v.scope = .stream stream →
      Http2.FrameType.ofNat header.type = .priority →
      violationInput header v = .frameSizeError stream .priority) ∧
    (v.scope = .connection → violationInput header v = .decoderError v.code) := by
  constructor
  · intro stream scope type
    simp [violationInput, scope, type]
  constructor
  · intro stream scope type
    simp [violationInput, scope, type]
  · intro scope
    simp [violationInput, scope]

/-- Successful frame decoding reports the original frame and decoded fields;
    codec rejection uses `violationInput`. Neither path can be refused as busy. -/
theorem frame_input_nonlocal {limits : Hpack.Limits} {ctx next : Hpack.Ctx}
    {s : State} {header : Http2.FrameHeader} {decoded : Except Http2.Violation Frame}
    {input : Input} (selected : FrameInput limits ctx s header decoded input next) :
    input.localSubmission = false := by
  cases decoded with
  | error violation =>
    obtain ⟨rfl, _⟩ := selected
    exact violation_input_nonlocal header violation
  | ok frame =>
    rcases selected with ⟨_, rfl, _⟩ | ⟨fields, rfl, _⟩ <;> rfl

/-- Every input produced from a real read is an accepted RFC engine step,
    while a DATA frame keeps its stream's 64-bit content count below 2^64
    (`fit`, owner decision 1's run hypothesis). This includes bad magic,
    early header rejection and HPACK errors, and transfers only the
    consumed prefix of the received octets. -/
theorem read_submission {σ : Type} {e : Engine σ} (h : Obligations e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s)
    (bytes : Bytes) (input : Input) (used : Nat)
    (read : e.read s bytes = some (input, used))
    (fit : input.countsFit (e.view s)) :
    0 < used ∧ used ≤ bytes.length ∧ (e.step s input).1 = true ∧
    Submission (e.view s) input true (e.view (e.step s input).2) ∧
    Step (e.view s) input (e.view (e.step s input).2) := by
  obtain ⟨positive, taken⟩ := Reading.read_admitted h cfg s reachable bytes input used read fit
  have within := Reading.read_used e h cfg s reachable bytes input used read
  obtain ⟨options, accepted, advanced⟩ := h.step cfg s input reachable
  exact ⟨positive, within, taken, ⟨options, accepted.trans taken, advanced⟩,
    ⟨options, advanced⟩⟩

/-- Transport results that concern HTTP/2 (service events and completed
    transmissions) select only wire completion or transport loss, and both
    are accepted inside its RFC engine relation. -/
theorem transport_result_submission {σ : Type} {e : Engine σ} (h : Obligations e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s) (input : Input)
    (selected : (∃ event, eventInput event = some input) ∨ (∃ o, sentInput o = some input)) :
    (input = .drainWire ∨ input = .transportLost) ∧ (e.step s input).1 = true ∧
    Submission (e.view s) input true (e.view (e.step s input).2) ∧
    Step (e.view s) input (e.view (e.step s input).2) := by
  have cases : input = .drainWire ∨ input = .transportLost := by
    rcases selected with ⟨event, selected⟩ | ⟨o, selected⟩
    · cases event <;> simp_all [eventInput]
    · cases o <;> simp_all [sentInput]
  obtain ⟨options, accepted, advanced⟩ := h.step cfg s input reachable
  have taken : (e.step s input).1 = true := by
    rw [← accepted]
    exact result_admitted options (e.view s) input selected
  exact ⟨cases, taken, ⟨options, accepted.trans taken, advanced⟩, ⟨options, advanced⟩⟩

/-- The output adapter's exact owned write and close calls execute in the
    shared byte-stream service, preserve the polled octets in order, and
    complete through an accepted engine drain rather than a state mutation. -/
theorem outgoing_preserved {σ : Type} {e : Engine σ} (h : Obligations e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s)
    (service : ByteStream.Service.Config) (stream : ByteStream.Service.State) (backing : Nat)
    (ready : ∀ bytes, e.poll s = .octets bytes → SendReady service stream backing bytes) :
    ∃ next, ByteStream.Service.Run service stream
        (sendCalls service.send.segment backing (e.poll s)) next ∧
      ByteStream.Transfer.contents next.send.queue =
        ByteStream.Transfer.contents stream.send.queue ++ sentOctets (e.poll s) ∧
      (∀ hist, ByteStream.Service.Traced service stream hist → ∃ hist',
        ByteStream.Service.Traced service next hist' ∧
        hist'.send.accepted = hist.send.accepted ++ sentOctets (e.poll s)) ∧
      (e.poll s = .close → Closing next) ∧
      (e.poll s = .idle → next = stream) ∧
      Submission (e.view s) .drainWire true (e.view (e.step s .drainWire).2) ∧
      Step (e.view s) .drainWire (e.view (e.step s .drainWire).2) := by
  obtain ⟨next, ran, octets, history, closed, idle⟩ :=
    outgoing_accepted service stream backing (e.poll s) ready
  obtain ⟨options, accepted, advanced⟩ := h.step cfg s .drainWire reachable
  exact ⟨next, ran, octets, history, closed, idle,
    ⟨options, (Progress.drainWire_step options (e.view s)).1, advanced⟩,
    ⟨options, advanced⟩⟩

/-- Consuming a notice removes exactly that queue head. The notice handed
    to the neighboring alphabet is the original engine notice; wire work
    and remaining notices survive the accepted RFC engine drain. -/
theorem notice_consumed {σ : Type} {e : Engine σ} (h : Obligations e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s) (notice : Notice)
    (reported : e.event s = some notice) :
    (e.view s).events.head? = some notice ∧
    Submission (e.view s) .drainEvent true (e.view (e.step s .drainEvent).2) ∧
    Step (e.view s) .drainEvent (e.view (e.step s .drainEvent).2) ∧
    (e.view (e.step s .drainEvent).2).events = (e.view s).events.drop 1 ∧
    (e.view (e.step s .drainEvent).2).wire = (e.view s).wire := by
  obtain ⟨options, _, advanced⟩ := h.step cfg s .drainEvent reachable
  have drained := Progress.drainEvent_step options (e.view s)
  refine ⟨(h.event cfg s reachable).symm.trans reported,
    ⟨options, drained.1, advanced⟩, ⟨options, advanced⟩, ?_, ?_⟩
  all_goals rw [← advanced, drained.2]
  all_goals rfl

/-- Consuming completed HPACK work likewise removes exactly the original
    field-block queue head through the engine relation. -/
theorem fields_consumed {σ : Type} {e : Engine σ} (h : Obligations e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s) (octets : Nat)
    (reported : e.fields s = some octets) :
    (e.view s).processFields.head? = some octets ∧
    Submission (e.view s) .drainFields true (e.view (e.step s .drainFields).2) ∧
    Step (e.view s) .drainFields (e.view (e.step s .drainFields).2) ∧
    (e.view (e.step s .drainFields).2).processFields = (e.view s).processFields.drop 1 ∧
    (e.view (e.step s .drainFields).2).events = (e.view s).events := by
  obtain ⟨options, _, advanced⟩ := h.step cfg s .drainFields reachable
  have drained := Progress.drainFields_step options (e.view s)
  refine ⟨(h.fields cfg s reachable).symm.trans reported,
    ⟨options, drained.1, advanced⟩, ⟨options, advanced⟩, ?_, ?_⟩
  all_goals rw [← advanced, drained.2]
  all_goals rfl

/-- The extension send command preserves its original type, flags, stream
    and payload in the new batch. Its admission cannot authorize a built-in
    frame type or fields outside their wire widths. `Layers.Extension` is
    negotiation metadata and supplies no alternative transition callback. -/
theorem extension_batch (options : Options) (s : State) (type flags stream : Nat)
    (payload : Bytes)
    (accepted : admitted options s (.extension type flags stream payload) = true) :
    10 ≤ type ∧ type < 256 ∧ flags < 256 ∧ stream ≤ MaxWindow ∧
    payload.length ≤ s.engine.peerSettings.maxFrameSize ∧
    (baseAdvance options.receiver { s with wire := [], events := [], processFields := [] }
      (.extension type flags stream payload)).wire =
        [.frame (.unknown type flags stream payload)] := by
  have ready := admitted_ready options s (.extension type flags stream payload) rfl accepted
  simp only [localReady] at ready
  have batch :
      (baseAdvance options.receiver { s with wire := [], events := [], processFields := [] }
        (.extension type flags stream payload)).wire =
      (if 10 ≤ type && type < 256 && flags < 256 && stream ≤ MaxWindow &&
          payload.length ≤ s.engine.peerSettings.maxFrameSize &&
          !s.engine.transportClosed && s.engine.failure.isNone &&
          !((Lookup s.engine stream).tunnel && Active (Lookup s.engine stream).state) then
        [.frame (.unknown type flags stream payload)] else []) := by
    simp [baseAdvance, enqueue]
  rw [batch] at ready
  split at ready
  · rename_i allowed
    have sizes := allowed
    simp only [Bool.and_eq_true, decide_eq_true_eq] at sizes
    refine ⟨by tauto, by tauto, by tauto, by tauto, by tauto, ?_⟩
    rw [batch]
    simp only [allowed, ↓reduceIte]
  · simp at ready

/-- Every offered HTTP command is subject to ordinary local admission. -/
theorem send_inputs_local (stream : Nat) (kind : HttpSemantics.MessageKind)
    (message : HttpSemantics.SentMessage) (input : Input)
    (offered : input ∈ sendInputs stream kind message) : input.localSubmission = true := by
  unfold sendInputs at offered
  simp only [List.mem_append, List.mem_singleton] at offered
  rcases offered with (rfl | offered) | offered
  · rfl
  · split at offered <;> simp_all [Input.localSubmission]
  · split at offered <;> simp_all [Input.localSubmission]

/-- The HTTP send adapter retains its accepted/busy result. A busy command
    preserves the complete engine view; an accepted command has the actual
    chosen policy's readiness and resource checks. This does not claim that
    eagerly skipping a busy command delivers the message. -/
theorem send_input_submission {σ : Type} {e : Engine σ} (h : Obligations e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s)
    (stream : Nat) (kind : HttpSemantics.MessageKind)
    (message : HttpSemantics.SentMessage) (input : Input)
    (offered : input ∈ sendInputs stream kind message) :
    Submission (e.view s) input (e.step s input).1 (e.view (e.step s input).2) ∧
    Step (e.view s) input (e.view (e.step s input).2) ∧
    ((e.step s input).1 = false → e.view (e.step s input).2 = e.view s) ∧
    ((e.step s input).1 = true → ∃ options,
      admitted options (e.view s) input = true ∧
      localReady options (e.view s) input = true ∧
      fits (e.view s) (proposed options (e.view s) input) = true ∧
      advance options (e.view s) input = e.view (e.step s input).2) := by
  have isLocal := send_inputs_local stream kind message input offered
  obtain ⟨options, accepted, advanced⟩ := h.step cfg s input reachable
  refine ⟨⟨options, accepted, advanced⟩, ⟨options, advanced⟩, ?_, ?_⟩
  · intro busy
    rw [← advanced]
    exact Capacity.busy_unchanged options (e.view s) input (accepted.trans busy)
  · intro taken
    have admitted := accepted.trans taken
    exact ⟨options, admitted, admitted_ready options (e.view s) input isLocal admitted,
      admitted_fits options (e.view s) input isLocal admitted, advanced⟩

#print axioms tls_received_cases
#print axioms tls_received_submission
#print axioms violation_input_scope
#print axioms read_submission
#print axioms transport_result_submission
#print axioms outgoing_preserved
#print axioms notice_consumed
#print axioms fields_consumed
#print axioms extension_batch
#print axioms send_input_submission

end Http2Spec.Interface.Adapters
