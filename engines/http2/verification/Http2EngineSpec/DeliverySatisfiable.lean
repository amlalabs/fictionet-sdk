import Http2EngineSpec.Satisfiable
import Http2EngineSpec.Retirement
import Http2EngineSpec.Progress

namespace Http2Spec.Interface.Satisfiable.Runs

/-- The same request as before, with its content still to come. -/
def bodyHeaders : Frame := .headers 1 false true none none requestBlock

noncomputable def bodyOpened : Model :=
  (model.step server1 (.receive bodyHeaders (some requestFields))).2

/-- Drain the preface, its notices, and the request indication before receiving
content. This keeps the content indication at the head of its queue. -/
noncomputable def bodyReady : Model :=
  model.run bodyOpened [.drainWire, .drainWire, .drainEvent, .drainEvent, .drainEvent, .drainFields]

/-- Three content octets and two padding octets. The pad length field is also
flow controlled, so this consumes six octets of stream and connection credit. -/
def bodyData : Frame := .data 1 false (some [0, 0]) [1, 2, 3]

noncomputable def bodyBuffered : Model :=
  (model.step bodyReady (.receive bodyData none)).2

noncomputable def bodyDelivered : Model :=
  (model.step bodyBuffered (.deliver 1 3)).2

noncomputable def bodyConnectionCredited : Model :=
  (model.step bodyDelivered (.windowUpdate 0 6)).2

noncomputable def bodyCredited : Model :=
  (model.step bodyConnectionCredited (.windowUpdate 1 6)).2

/-- DATA arrives through the model's real frame reader, retaining the content
and counting padding only toward flow control. Padding is consumed immediately;
content is still pending for the application. -/
theorem buffers_data_with_padding :
    model.read bodyReady (Http2.encode bodyData) = some (.receive bodyData none, 15) ∧
    bodyBuffered.view.content 1 = [1, 2, 3] ∧
    (Lookup bodyBuffered.view.engine 1).received = 3 ∧
    (Lookup bodyBuffered.view.engine 1).delivered = 0 ∧
    bodyBuffered.view.engine.recvWindow = 65529 ∧
    (Lookup bodyBuffered.view.engine 1).recvWindow = 65529 ∧
    bodyBuffered.view.engine.owed = 3 ∧
    (Lookup bodyBuffered.view.engine 1).owed = 3 := by
  decide +kernel

/-- The enabled drain actually delivers the three buffered octets. The notice
contains those octets in order, with no padding, and the consumed content joins
the padding credit already owed back to the peer. -/
theorem delivers_buffered_data :
    (model.step bodyBuffered (.deliver 1 3)).1 = true ∧
    model.event bodyDelivered = some ⟨.data 1 3, none, [1, 2, 3]⟩ ∧
    bodyDelivered.view.content 1 = [] ∧
    (Lookup bodyDelivered.view.engine 1).delivered = 3 ∧
    bodyDelivered.view.engine.owed = 6 ∧
    (Lookup bodyDelivered.view.engine 1).owed = 6 := by
  decide +kernel

/-- Both real WINDOW_UPDATE submissions are accepted. They give back the
consumed credit on the connection and stream and are emitted in that order. -/
theorem returns_consumed_credit :
    (model.step bodyDelivered (.windowUpdate 0 6)).1 = true ∧
    (model.step bodyConnectionCredited (.windowUpdate 1 6)).1 = true ∧
    bodyCredited.view.engine.owed = 0 ∧
    (Lookup bodyCredited.view.engine 1).owed = 0 ∧
    bodyCredited.view.engine.recvWindow = 65535 ∧
    (Lookup bodyCredited.view.engine 1).recvWindow = 65535 ∧
    model.poll bodyCredited = .octets (Http2.encode (.windowUpdate 0 6)) ∧
    model.poll (drainWire bodyCredited) = .octets (Http2.encode (.windowUpdate 1 6)) := by
  decide +kernel

noncomputable def bodyPeerEnded : Model :=
  (model.step bodyCredited (.receive (.data 1 true none []) none)).2

noncomputable def bodyEndDelivered : Model :=
  (model.step bodyPeerEnded (.endStream 1)).2

noncomputable def bodyResponseSent : Model :=
  (model.step bodyEndDelivered (.sendHeaders 1 true responseFields)).2

noncomputable def bodyClosedNotified : Model :=
  (model.step bodyResponseSent (.closed 1)).2

/-- Peer END_STREAM, delivery of its end indication, and our final response
close this actual stream. It no longer occupies an active-stream slot, and its
closed indication follows the content and end indications. -/
theorem closes_delivered_stream :
    (Lookup bodyPeerEnded.view.engine 1).state = .halfClosedRemote ∧
    (Lookup bodyResponseSent.view.engine 1).state = .closed ∧
    ActiveCount bodyResponseSent.view.engine false = 0 ∧
    model.event (drainEvent bodyEndDelivered) = some ⟨.endStream 1, none, []⟩ ∧
    model.event (drainEvent (drainEvent bodyClosedNotified)) = some ⟨.closed 1, none, []⟩ := by
  decide +kernel

/-- Drain the content, end and closed notices and the two credit updates and
    response HEADERS. This was the former example's final state: a closed
    record with all its content counters still stored. -/
noncomputable def bodyQuiet : Model :=
  model.run bodyClosedNotified
    [.drainEvent, .drainEvent, .drainEvent, .drainWire, .drainWire, .drainWire]

/-- A SETTINGS sent after the close gives a causal barrier. The first ACK
    acknowledges the preface; the second acknowledges this later SETTINGS.
    Drain their settings notices before reclaiming the stream. -/
noncomputable def bodyBarrier : Model :=
  (model.step bodyQuiet (.settings [])).2

noncomputable def bodyRetirementWaiting : Model :=
  model.run bodyBarrier [.drainWire,
    .receive (.settings true []) none, .receive (.settings true []) none,
    .drainEvent, .drainEvent, .drainEvent]

/-- The final drain's candidate, before the engine's automatic sweep. This
    state is deliberately not a completed model step. -/
noncomputable def bodyRetirable : Model :=
  { bodyRetirementWaiting with
    view := proposed {} bodyRetirementWaiting.view .drainEvent }

noncomputable def bodyRetired : Model :=
  (model.step bodyRetirementWaiting .drainEvent).2

/-- The prior stopping point releases concurrency but retains the record.
    Reclamation waits for the peer to have observed the close. -/
theorem former_closed_record_persists :
    bodyQuiet.view.engine.streams 1 ≠ ({} : Stream) ∧
    (bodyQuiet.view.engine.streams 1).received = 3 ∧
    (bodyQuiet.view.engine.streams 1).delivered = 3 ∧
    (bodyQuiet.view.engine.streams 1).closedDelivered = true ∧
    retirable bodyQuiet.view 1 = false := by
  decide +kernel

/-- This single run delivers real DATA, returns its connection and stream
    credit, delivers end and closed notices, observes the post-close barrier,
    and then removes every stream field rather than just its active count. -/
def RetirementRun : Prop :=
    (model.step bodyBuffered (.deliver 1 3)).1 = true ∧
    model.event bodyDelivered = some ⟨.data 1 3, none, [1, 2, 3]⟩ ∧
    (model.step bodyQuiet (.settings [])).1 = true ∧
    model.poll bodyBarrier = .octets (Http2.encode (.settings false [])) ∧
    bodyRetirable.view.engine.settingsAcked = 2 ∧
    retirable bodyRetirable.view 1 = true ∧
    (model.step bodyRetirementWaiting .drainEvent).1 = true ∧
    bodyRetired.view.engine.streams 1 = ({} : Stream) ∧
    bodyRetired.view.content 1 = [] ∧
    bodyRetired.view.engine.remoteHigh = 1 ∧
    (Lookup bodyRetired.view.engine 1).state = .closed ∧
    bodyRetired.view.engine.recvWindow = 65535 ∧
    bodyRetired.view.engine.owed = 0 ∧
    model.event bodyRetired = none ∧
    model.poll bodyRetired = .idle

theorem retires_delivered_stream : RetirementRun := by
  unfold RetirementRun
  decide +kernel

/-- Keeping the record at the ready point is no longer an allowed step. -/
theorem retirement_rejects_former_state :
    (¬ Http2Spec.Interface.Step bodyRetirementWaiting.view .drainEvent bodyRetirable.view) ∧
    bodyRetirable.view.engine.streams 1 ≠ ({} : Stream) ∧
    bodyRetired.view.engine.streams 1 ≠ bodyRetirable.view.engine.streams 1 := by
  refine ⟨?_, by decide +kernel⟩
  intro ⟨options, step⟩
  have retired := advance_none_retirable options bodyRetirementWaiting.view .drainEvent rfl 1
  rw [step] at retired
  have ready : retirable bodyRetirable.view 1 = true := by decide +kernel
  rw [ready] at retired
  cases retired

/-- A locally reset stream retains its racing-frame metadata until the peer
    sees the reset. The reset notice drains before reclamation; discarded
    content still owes connection credit after the stream record is gone. -/
noncomputable def bodyResetQuiet : Model :=
  model.run bodyBuffered [.reset 1 .cancel, .drainWire, .drainEvent]

noncomputable def bodyResetRetirable : Model :=
  model.run bodyResetQuiet [.settings [], .drainWire,
    .receive (.settings true []) none, .receive (.settings true []) none,
    .drainEvent, .drainEvent, .drainEvent, .drainEvent, .tick 101]

theorem reset_stream_retires_after_race :
    Racing bodyResetQuiet.view.engine 1 = true ∧
    retirable bodyResetQuiet.view 1 = false ∧
    (model.step bodyResetQuiet (.tick 0)).2.view.engine.streams 1 =
      bodyResetQuiet.view.engine.streams 1 ∧
    retirable bodyResetRetirable.view 1 = false ∧
    bodyResetRetirable.view.engine.streams 1 = ({} : Stream) ∧
    bodyResetRetirable.view.engine.owed = 6 := by
  decide +kernel

/-- A connection error terminates delivery. Once GOAWAY, transport close and
    the error notice drain, cleanup also removes buffered content that can no
    longer be delivered (RFC 9113 sections 5.4.1 and 5.4.3). -/
noncomputable def bodyFailedQuiet : Model :=
  model.run bodyBuffered
    [.decoderError .internalError, .drainWire, .drainWire, .drainEvent]

theorem failed_transport_retires_content :
    bodyFailedQuiet.view.engine.transportClosed = true ∧
    bodyBuffered.view.content 1 = [1, 2, 3] ∧
    retirable bodyFailedQuiet.view 1 = false ∧
    bodyFailedQuiet.view.engine.streams 1 = ({} : Stream) ∧
    bodyFailedQuiet.view.content 1 = [] := by
  decide +kernel

/-- Both wire directions finish before the application reads the buffered
    content. A normal transport close does not turn that content into an error. -/
noncomputable def closedBodyAwaiting : Model :=
  model.run bodyBuffered [
    .receive (.data 1 true none []) none, .sendHeaders 1 true responseFields,
    .receive (.goaway 0 .noError []) none, .drainEvent, .finish,
    .drainWire, .drainWire, .drainWire]

/-- The former terminal branch admitted cleanup without checking delivery or
    failure, once output and field work had drained. -/
def formerClosedReady (s : State) (id : Nat) : Bool :=
  0 < id && id ≤ (if Local s.engine id then s.engine.localHigh else s.engine.remoteHigh) &&
    (s.engine.streams id).state != .idle && s.engine.transportClosed &&
    s.wire.isEmpty && s.events.isEmpty && s.processFields.isEmpty &&
    s.fragments.frames == 0 && s.engine.block.isNone

noncomputable def formerClosedBodyState : State :=
  { closedBodyAwaiting.view with
    engine := Put closedBodyAwaiting.view.engine 1 {}
    content := closedBodyAwaiting.view.content.put 1 [] }

theorem former_closed_body_drop :
    closedBodyAwaiting.view.engine.failure = none ∧
    (closedBodyAwaiting.view.engine.streams 1).failed = false ∧
    formerClosedReady closedBodyAwaiting.view 1 = true ∧
    closedBodyAwaiting.view.content 1 = [1, 2, 3] ∧
    formerClosedBodyState.content 1 = [] := by
  decide +kernel

/-- Every permitted implementation must retain the content when retirement is
    premature; no receiver choice can silently turn it into an empty buffer. -/
theorem fixed_retire_rejects_data_loss :
    ¬ Http2Spec.Interface.Step closedBodyAwaiting.view .drainFields formerClosedBodyState := by
  intro ⟨options, step⟩
  rw [(Progress.drainFields_step options closedBodyAwaiting.view).2] at step
  let candidate : State :=
    { Progress.settled closedBodyAwaiting.view with
      processFields := closedBodyAwaiting.view.processFields.drop 1 }
  have kept := (sweep_waits candidate 1 (by decide +kernel)).2
  have same := congrArg (fun state => state.content 1) step
  have received : candidate.content 1 = [1, 2, 3] := by decide +kernel
  have dropped : formerClosedBodyState.content 1 = [] := by simp [formerClosedBodyState]
  rw [kept, dropped, received] at same
  cases same

noncomputable def closedBodyDelivered : Model :=
  (model.step closedBodyAwaiting (.deliver 1 3)).2

noncomputable def closedBodyNotified : Model :=
  model.run closedBodyDelivered [.endStream 1, .closed 1, .drainEvent, .drainEvent, .drainEvent]

/-- Completed content remains readable after a healthy transport close. Only
    after delivery and the end/closed notices drain does retirement remove it. -/
def ClosedBodyRetirementRun : Prop :=
    closedBodyAwaiting.view.engine.transportClosed = true ∧
    retirable closedBodyAwaiting.view 1 = false ∧
    (sweep closedBodyAwaiting.view).content 1 = [1, 2, 3] ∧
    model.event closedBodyDelivered = some ⟨.data 1 3, none, [1, 2, 3]⟩ ∧
    retirable closedBodyNotified.view 1 = false ∧
    closedBodyNotified.view.engine.streams 1 = ({} : Stream) ∧
    closedBodyNotified.view.content 1 = []

theorem completed_content_survives_close : ClosedBodyRetirementRun := by
  unfold ClosedBodyRetirementRun
  decide +kernel

/-- A peer GOAWAY is followed by a late, incomplete field block on the
    completed request. A local finish may close the connection at this point. -/
noncomputable def closedBlockStarted : Model :=
  model.run bodyQuiet [
    .receive (.goaway 0 .noError []) none, .drainEvent,
    .receive (.headers 1 false false none none [0x40]) none]

/-- The former finish branch marked the transport closed and sent GOAWAY,
    but retained the receiver block even after its output drained. -/
noncomputable def formerClosedBlockState : State :=
  { closedBlockStarted.view with
    engine := { closedBlockStarted.view.engine with
      transportClosed := true
      goawaySent := some (LastProcessed closedBlockStarted.view.engine) }
    wire := []
    fragments := {} }

theorem former_finish_retains_block :
    closedBlockStarted.view.engine.transportClosed = false ∧
    formerClosedBlockState.engine.transportClosed = true ∧
    formerClosedBlockState.engine.block = some (.headers 1 false) ∧
    formerClosedBlockState.engine.streams 1 ≠ ({} : Stream) ∧
    retirable formerClosedBlockState 1 = false := by
  decide +kernel

/-- Every receiver choice in the fixed spec rejects the former retained
    block result. This is a spec transition rejection, not just a model choice. -/
theorem fixed_finish_rejects_former (output : Output) :
    ¬ Http2Spec.Step closedBlockStarted.view.engine .finish output
      formerClosedBlockState.engine := by
  intro ⟨ch, step⟩
  have closed : (Advance ch closedBlockStarted.view.engine .finish).2.transportClosed = true := by
    rw [step]
    change formerClosedBlockState.engine.transportClosed = true
    decide +kernel
  have released := finish_releases_block ch closedBlockStarted.view.engine
    (by decide +kernel) (by decide +kernel) closed
  rw [step] at released
  have retained : formerClosedBlockState.engine.block = some (.headers 1 false) := by
    decide +kernel
  rw [retained] at released
  cases released

noncomputable def closedBlockFinishing : Model :=
  (model.step closedBlockStarted .finish).2

noncomputable def closedBlockQuiet : Model :=
  model.run closedBlockFinishing [.drainWire, .drainWire]

/-- RFC 9113 sections 6.8 and 10.5.1: GOAWAY precedes transport close,
    then both partial field state and the stream record can leave the state. -/
def TerminalRetirementRun : Prop :=
    (model.step closedBlockStarted .finish).1 = true ∧
    model.poll closedBlockFinishing = .octets (Http2.encode (.goaway 1 .noError [])) ∧
    model.poll (drainWire closedBlockFinishing) = .close ∧
    closedBlockQuiet.view.engine.transportClosed = true ∧
    closedBlockQuiet.view.engine.block = none ∧
    closedBlockQuiet.view.fragments = {} ∧
    retirable closedBlockQuiet.view 1 = false ∧
    closedBlockQuiet.view.engine.streams 1 = ({} : Stream) ∧
    closedBlockQuiet.view.content 1 = []

theorem terminal_block_retires : TerminalRetirementRun := by
  unfold TerminalRetirementRun
  decide +kernel

/-- Late DATA is discarded but still debits connection credit and owes it
    back. In-flight WINDOW_UPDATE and RST_STREAM do not resurrect the stream
    or cause an error (RFC 9113 sections 5.1, 6.1 and 6.9). -/
theorem retired_stream_handles_late_frames :
    let data := (model.step bodyRetired (.receive (.data 1 false none [9, 8]) none)).2
    let update := (model.step data (.receive (.windowUpdate 1 1) none)).2
    let reset := (model.step update (.receive (.rstStream 1 .cancel) none)).2
    data.view.engine.recvWindow = 65533 ∧
    data.view.engine.owed = 2 ∧
    reset.view.engine.streams 1 = ({} : Stream) ∧
    reset.view.content 1 = [] ∧
    reset.view.engine.failure = none ∧
    model.event reset = none ∧ model.poll reset = .idle := by
  decide +kernel

/-- A PING sent while the closed record is still stored lists stream 1. The
    record is retired before the acknowledgment arrives. -/
noncomputable def pingRetired : Model :=
  model.run bodyQuiet [.ping [0, 0, 0, 0, 0, 0, 0, 7], .settings [], .drainWire, .drainWire,
    .receive (.settings true []) none, .receive (.settings true []) none,
    .drainEvent, .drainEvent, .drainEvent, .drainEvent]

noncomputable def pingAnswered : Model :=
  (model.step pingRetired (.receive (.ping true [0, 0, 0, 0, 0, 0, 0, 7]) none)).2

/-- The acknowledgment matches the outstanding PING and is reported, and the
    retired record stays erased. The former transition stored `peerSaw` on
    stream 1 again here, as an idle record that could never be retired
    (RFC 9113 sections 5.1 and 6.7). -/
theorem ping_ack_after_retirement :
    pingRetired.view.engine.pingClosed = [(7, [1])] ∧
    pingRetired.view.engine.streams 1 = ({} : Stream) ∧
    model.event pingAnswered = some ⟨.pingAck 7, none, []⟩ ∧
    pingAnswered.view.engine.pings = [] ∧
    pingAnswered.view.engine.pingClosed = [] ∧
    pingAnswered.view.engine.streams 1 = ({} : Stream) ∧
    (Lookup pingAnswered.view.engine 1).state = .closed := by
  decide +kernel

/-- Reclamation preserves the model decoder. The request's classical decoding
    is identified using its actual HPACK derivation before evaluating the run. -/
theorem retired_decoder : bodyRetired.dec = Hpack.Ctx.initial 4096 := by
  have requestResult : decodeResult server1.limits server1.dec server1.view bodyHeaders =
      (some requestFields, Hpack.Ctx.initial 4096) := by
    have before : server1.dec = Hpack.Ctx.initial 4096 := by decide +kernel
    have openConnection : server1.view.engine.failure = none ∧
        server1.view.engine.transportClosed = false := by decide +kernel
    unfold decodeResult
    simp only [openConnection.1, openConnection.2, Option.isSome_none, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, before]
    exact decodeBlock_of_candidate limits (Hpack.Ctx.initial 4096) requestBlock
      (requestFields.map (fun f => ⟨f, false⟩), Hpack.Ctx.initial 4096)
      (by decide +kernel) request_decodes
  have opened : bodyOpened.dec = Hpack.Ctx.initial 4096 := by
    simp only [bodyOpened, model, Model.step, requestResult]
    decide +kernel
  unfold bodyRetired bodyRetirementWaiting bodyBarrier bodyQuiet bodyClosedNotified bodyResponseSent
    bodyEndDelivered bodyPeerEnded bodyCredited bodyConnectionCredited bodyDelivered bodyBuffered bodyReady
  simp only [Engine.run, model, Model.step, decodeResult, Layers.completesBlock,
    Bool.false_eq_true, ↓reduceIte, ite_self, opened]
  decide +kernel

/-- Late HEADERS are still decoded. With causal evidence that the peer saw
    closure, section 5.1 permits PROTOCOL_ERROR. The existing identifier check
    rejects HEADERS on an erased identifier, without recreating its record. -/
theorem retired_stream_processes_fields :
    let frame : Frame := .headers 1 false true none none [0x20]
    let next := (model.step bodyRetired (.receive frame (some []))).2
    model.read bodyRetired (Http2.encode frame) = some (.receive frame (some []), 10) ∧
    (model.decoder bodyRetired).maxSize = 4096 ∧
    (model.decoder next).maxSize = 0 ∧
    next.view.engine.streams 1 = ({} : Stream) ∧
    next.view.engine.failure = some .protocolError ∧
    model.poll next = .octets (Http2.encode (.goaway 1 .protocolError [])) := by
  dsimp only
  let ctx : Hpack.Ctx := { Hpack.Ctx.initial 4096 with maxSize := 0 }
  have decoded : Hpack.Decodes limits true (Hpack.Ctx.initial 4096) [0x20] [] ctx := by
    refine ⟨[.sizeUpdate 0], ?_, trivial, fun _ => ⟨[.sizeUpdate 0], [], rfl, ?_, ?_⟩,
      ctx, rfl, rfl⟩
    · refine ⟨[0x20], [], rfl, ?_, rfl⟩
      simp only [Hpack.RepWire, Hpack.IntIn, Hpack.Limits.policy, limits]
      decide +kernel
    · decide +kernel
    · simp
  have hdec := retired_decoder
  have hres : decodeResult bodyRetired.limits bodyRetired.dec bodyRetired.view
      (.headers 1 false true none none [0x20]) = (some [], ctx) := by
    unfold decodeResult
    have openConnection : bodyRetired.view.engine.failure = none ∧
        bodyRetired.view.engine.transportClosed = false := by decide +kernel
    simp only [openConnection.1, openConnection.2, Option.isSome_none, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hdec]
    exact decodeBlock_of_candidate limits (Hpack.Ctx.initial 4096) [0x20] ([], ctx)
      (by decide +kernel) decoded
  rw [hdec] at hres
  constructor
  · rw [read_frame bodyRetired _ ⟨1, 1, 4, false, 1⟩ [0x20] []
      (.headers 1 false true none none [0x20]) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)]
    unfold Model.receiveInput
    rw [hdec, hres]
    decide +kernel
  · simp only [model, Model.step, hdec, hres]
    decide +kernel

#print axioms buffers_data_with_padding
#print axioms delivers_buffered_data
#print axioms returns_consumed_credit
#print axioms closes_delivered_stream
#print axioms former_closed_record_persists
#print axioms retires_delivered_stream
#print axioms retirement_rejects_former_state
#print axioms reset_stream_retires_after_race
#print axioms failed_transport_retires_content
#print axioms former_closed_body_drop
#print axioms fixed_retire_rejects_data_loss
#print axioms completed_content_survives_close
#print axioms former_finish_retains_block
#print axioms fixed_finish_rejects_former
#print axioms terminal_block_retires
#print axioms retired_stream_handles_late_frames
#print axioms ping_ack_after_retirement
#print axioms retired_decoder
#print axioms retired_stream_processes_fields

end Http2Spec.Interface.Satisfiable.Runs
