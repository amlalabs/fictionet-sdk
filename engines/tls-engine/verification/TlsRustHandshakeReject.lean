import TlsRustControlWitness
import TlsRustCloseReceive
import TlsRustReassembly

open Aeneas Aeneas.Std Result
open fictionet_engine_tls control delivery read record transport write
open fictionet_core.piece (Piece)
open TlsRust.Delivery (Endpoint)
open TlsRust.RecordIntake (deliveryState)
open TlsEngine (Codec Config Crypto Deliver Good ReceiveRecord State Transition)

/-!
These statements are false under the Rust behavior that keeps queued records ahead of a fatal alert.
The counterexample is recorded in tls-split/msgs/fork-d-sol-it3-report3.md.
They wait for a statement decision. This module is excluded from the package build.
-/

namespace TlsRust.HandshakeReceive

variable {A B S P : Type} {T N : Usize}
  {reader : core.convert.AsRef B (Slice U8)} {writer : core.convert.AsMut B (Slice U8)}
  {inst : Aead A}
  {octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes}
  {rest : Write A (Read A (Receive S)) → tickets.Tickets P T → State → Prop}
  {view : Piece B → Tls.Bytes} {cfg : Config}
  {rust : Endpoint B A S P T N} {spec : TlsEngine.Endpoint}

/-- A record fault discovered after authentication uses the same outgoing
alert and erases the same state as the fault before the read nonce bump. -/
private theorem abort_after_read (w : Codec) (k : Crypto) (cfg : Config)
    (c : State) (key : OpenedWith) (description : UInt8) (effects : List TlsEngine.Effect)
    (aborting : TlsEngine.Abort w k cfg c description (TlsEngine.erase c) effects) :
    TlsEngine.Abort w k cfg (deliveryState cfg c key) description (TlsEngine.erase c) effects := by
  obtain ⟨r, e, s, eq⟩ := CloseReceive.prepared_read_state cfg c key
  rw [eq]
  cases aborting with
  | closed _ closed => exact .closed _ _ closed
  | held _ open_ held => exact .held _ _ open_ held
  | exhausted _ open_ epoch usage =>
    exact .exhausted _ _ open_
      (by simpa [TlsEngine.recordTraffic, TlsEngine.writeTraffic] using epoch)
      (by simpa [TlsEngine.recordTraffic, TlsEngine.writeTraffic, TlsEngine.trafficSuite] using usage)
  | alert _ _ wire open_ noHeld sent =>
    let after := { c with read := r, earlyRead := e, earlySkipEnded := s }
    have sending : ∃ d, TlsEngine.SendRecord w k cfg { after with outgoing := [] } 21
        (Tls.alertG.enc ⟨2, description⟩) d wire := by
      cases sent with
      | plain version epoch app bound versionOk content =>
        exact ⟨_, .plain _ _ _ version epoch app bound versionOk content⟩
      | encrypted padding info ciphertext suite epoch ccs seq reserve inner nonempty sealed limit content =>
        exact ⟨_, .encrypted _ _ _ padding info ciphertext suite epoch ccs seq reserve inner nonempty sealed limit content⟩
    obtain ⟨d, send⟩ := sending
    exact .alert after d description wire open_ noHeld send

private theorem reject_after_open (w : Codec) (k : Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (rep : Control.Related octets rest (CloseReceive.effect view) cfg rust spec)
    (notifies : Control.Notifies (CloseReceive.effect view))
    (session : Session (Connection B (Write A (Read A (Receive S)))) P T)
    (opened : rust.read = .Open session) (reading : TlsEngine.ReadsRecords cfg spec.connection)
    (keys : Alerts.WriteKeyRep w k inst cfg session.state.state spec.connection)
    (visible : Slice U8) (ready : ReadyRecord B) (raw : Tls.TLSPlaintext)
    (decoded : TlsEngine.decodeRecord (bytes visible) = .ok raw) (payload : Slice U8)
    (description : U8)
    (rejected : Delivery.Meaning w k cfg (deliveryState cfg spec.connection ready.content.opened_with)
      (byte ready.content.kind) (bytes payload) (.Reject description))
    (receive : ∀ d out, Deliver w k cfg (deliveryState cfg spec.connection ready.content.opened_with)
      (byte ready.content.kind) (bytes payload) d out → ReceiveRecord w k cfg spec.connection raw d out) :
    ∃ next effects,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.reject_content reader writer inst
        rust ready description = ok (.Taken, next) ∧
      TlsEngine.Abort w k cfg spec.connection (byte description) (TlsEngine.erase spec.connection) effects ∧
      Transition w k cfg spec (.input (.record (bytes visible))) .silent ⟨TlsEngine.erase spec.connection,
        TlsEngine.queueAfter spec.connection (TlsEngine.erase spec.connection) spec.output effects⟩ ∧
      Control.Related octets rest (CloseReceive.effect view) cfg next ⟨TlsEngine.erase spec.connection,
        TlsEngine.queueAfter spec.connection (TlsEngine.erase spec.connection) spec.output effects⟩ := by
  have live := rep.2.2.1.2
  simp only [opened] at live
  obtain ⟨next, effects, abortCall, abortSpec, bounded, related⟩ :=
    Alerts.abort_agrees w k services aead inst description rep notifies live.1 (by simpa [opened] using keys)
  refine ⟨next, effects, ?_, abortSpec, ?_, related⟩
  · simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.reject_content,
      abortCall]
  · obtain ⟨allowed, fault⟩ := rejected
    have delivery := Deliver.rejected _ _ _ _ _ _ allowed fault
      (abort_after_read w k cfg spec.connection ready.content.opened_with _ effects abortSpec)
    have step := TlsEngine.Step.receive _ _ (bytes visible) raw effects live.1 live.2.1 reading decoded
      (receive _ _ delivery)
    exact Transition.input _ _ spec.output _ _ step bounded

/-- A failed content check consumes the input and replaces the FIFO with
the effects of the first failed check, even when all slots were occupied. -/
theorem receive_rejected_content_step (w : Codec) (k : Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (rep : Control.Related octets rest (CloseReceive.effect view) cfg rust spec)
    (notifies : Control.Notifies (CloseReceive.effect view))
    (session : Session (Connection B (Write A (Read A (Receive S)))) P T)
    (opened : rust.read = .Open session) (reading : TlsEngine.ReadsRecords cfg spec.connection)
    (keys : Alerts.WriteKeyRep w k inst cfg session.state.state spec.connection)
    (wire : Piece B) (visible : Slice U8) (ready : ReadyRecord B)
    (staged : TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery inst reader writer rust wire =
      ok (.Ready ready, rust)) (raw : Tls.TLSPlaintext)
    (decoded : TlsEngine.decodeRecord (bytes visible) = .ok raw)
    (payload : Slice U8) (peeked : ready.payload reader = ok payload) (description : U8)
    (classified : Receive.classify session.state.state.state.state session.state.progress
      ready.content.opened_with ready.content.kind payload = ok (.Reject description))
    (rejected : Delivery.Meaning w k cfg (deliveryState cfg spec.connection ready.content.opened_with)
      (byte ready.content.kind) (bytes payload) (.Reject description))
    (receive : ∀ d out, Deliver w k cfg (deliveryState cfg spec.connection ready.content.opened_with)
      (byte ready.content.kind) (bytes payload) d out → ReceiveRecord w k cfg spec.connection raw d out) :
    ∃ next effects,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content reader writer inst
        rust wire = ok (.Taken, next) ∧
      TlsEngine.Abort w k cfg spec.connection (byte description) (TlsEngine.erase spec.connection) effects ∧
      Transition w k cfg spec (.input (.record (bytes visible))) .silent ⟨TlsEngine.erase spec.connection,
        TlsEngine.queueAfter spec.connection (TlsEngine.erase spec.connection) spec.output effects⟩ ∧
      Control.Related octets rest (CloseReceive.effect view) cfg next ⟨TlsEngine.erase spec.connection,
        TlsEngine.queueAfter spec.connection (TlsEngine.erase spec.connection) spec.output effects⟩ := by
  obtain ⟨next, effects, rejectedCall, abortSpec, step, related⟩ := reject_after_open
    w k services aead (reader := reader) (writer := writer) rep notifies session opened reading keys
    visible ready raw decoded payload description rejected receive
  refine ⟨next, effects, ?_, abortSpec, step, related⟩
  simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content, staged,
    TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver, Transport.read_state,
    opened, ReadyRecord.impl.content, peeked, classified, rejectedCall]

/-- A handshake continuation from a different epoch takes the fatal
unexpected_message transition before copying any of the new prefix. -/
theorem receive_wrong_epoch_step (w : Codec) (k : Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (rep : Control.Related octets rest (CloseReceive.effect view) cfg rust spec)
    (notifies : Control.Notifies (CloseReceive.effect view))
    (session : Session (Connection B (Write A (Read A (Receive S)))) P T)
    (opened : rust.read = .Open session) (reading : TlsEngine.ReadsRecords cfg spec.connection)
    (keys : Alerts.WriteKeyRep w k inst cfg session.state.state spec.connection)
    (wire : Piece B) (visible : Slice U8) (ready : ReadyRecord B)
    (staged : TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery inst reader writer rust wire =
      ok (.Ready ready, rust)) (raw : Tls.TLSPlaintext)
    (decoded : TlsEngine.decodeRecord (bytes visible) = .ok raw)
    (payload : Slice U8) (peeked : ready.payload reader = ok payload)
    (classified : Receive.classify session.state.state.state.state session.state.progress
      ready.content.opened_with ready.content.kind payload = ok .Handshake)
    (handshake : Delivery.Meaning w k cfg (deliveryState cfg spec.connection ready.content.opened_with)
      (byte ready.content.kind) (bytes payload) .Handshake)
    (held : Reassembly.Held session.state.state.state.state.receiver.fragments spec.connection.incomingFragment)
    (nonempty : spec.connection.incomingFragment ≠ [])
    (past : Reassembly.Epoch.spec session.state.state.state.state.receiver.epoch = spec.connection.incomingEpoch)
    (current : Reassembly.Epoch.spec ready.content.epoch =
      (TlsEngine.readTraffic cfg (deliveryState cfg spec.connection ready.content.opened_with)).epoch)
    (different : Reassembly.Epoch.spec session.state.state.state.state.receiver.epoch ≠
      Reassembly.Epoch.spec ready.content.epoch)
    (receive : ∀ d out, Deliver w k cfg (deliveryState cfg spec.connection ready.content.opened_with)
      (byte ready.content.kind) (bytes payload) d out → ReceiveRecord w k cfg spec.connection raw d out) :
    ∃ next effects,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content reader writer inst
        rust wire = ok (.Taken, next) ∧
      Transition w k cfg spec (.input (.record (bytes visible))) .silent ⟨TlsEngine.erase spec.connection,
        TlsEngine.queueAfter spec.connection (TlsEngine.erase spec.connection) spec.output effects⟩ ∧
      Control.Related octets rest (CloseReceive.effect view) cfg next ⟨TlsEngine.erase spec.connection,
        TlsEngine.queueAfter spec.connection (TlsEngine.erase spec.connection) spec.output effects⟩ := by
  let prepared := deliveryState cfg spec.connection ready.content.opened_with
  obtain ⟨_, _, _, directions⟩ := CloseReceive.prepared_read_state cfg spec.connection ready.content.opened_with
  change prepared = _ at directions
  obtain ⟨kind, someBytes, notCanceled⟩ := handshake
  have occupied : prepared.incomingFragment ≠ [] := by simpa only [directions] using nonempty
  have wrongEpoch : prepared.incomingEpoch ≠ (TlsEngine.readTraffic cfg prepared).epoch := by
    rw [← current]
    simpa only [directions, ← past] using different
  have rejected : Delivery.Meaning w k cfg prepared (byte ready.content.kind) (bytes payload) (.Reject 10#u8) := by
    have readingData : prepared.readCanceled = false := notCanceled
    rw [kind]
    simp [Delivery.Meaning, readingData, TlsEngine.contentChecks, TlsEngine.fault, someBytes,
      occupied, wrongEpoch]
    rfl
  obtain ⟨next, effects, rejectedCall, _, step, related⟩ := reject_after_open
    w k services aead (reader := reader) (writer := writer) rep notifies session opened reading keys
    visible ready raw decoded payload 10#u8 rejected receive
  let receiver := session.state.state.state.state.receiver
  obtain ⟨⟨took, saved⟩, retainCall, accepted, outcome⟩ := TableProofs.ok_of_spec
    (Reassembly.retain_pending receiver spec.connection.incomingFragment payload ready.content.epoch held)
  have declined : took = false := by
    cases took with
    | false => rfl
    | true => exact ((accepted.mp rfl).1.elim nonempty different).elim
  subst took
  have unchanged : saved = receiver := outcome
  subst saved
  have disallowed := Reassembly.accepts_epoch receiver spec.connection.incomingFragment held ready.content.epoch
  simp only [nonempty, different, or_self, decide_false, receiver] at disallowed
  have same : { rust with read := .Open session } = rust := by cases rust; simp_all
  have tail : TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.retain_handshake_fragment
      reader writer inst rust ready = ok (.Taken, next) := by
    simpa [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.retain_handshake_fragment,
      Transport.live_mut, opened, ReadyRecord.impl.content, peeked, retainCall, receiver, disallowed, same]
      using rejectedCall
  refine ⟨next, effects, ?_, step, related⟩
  simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content, staged,
    TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver, Transport.read_state,
    opened, ReadyRecord.impl.content, peeked, classified, tail]

end TlsRust.HandshakeReceive

namespace TlsRust.Control

/-- Run both public receive calls from the translated constructor. An alert
interleaved with a retained handshake prefix takes the content fault and
queues the exact fatal alert instead of delivering the peer's close_notify. -/
theorem interleaved_alert_witness :
    let prefixInput : fictionet_core.piece.Piece Own := ⟨handshakePrefixWire, 0#usize, 6#usize⟩
    let closing : fictionet_core.piece.Piece Own := ⟨closeWire, 0#usize, 7#usize⟩
    let staged := HandshakeReceive.retained config (TlsEngine.initial config).connection [2]
    let pending : TlsEngine.Endpoint := ⟨staged, []⟩
    let fatal : Tls.Bytes := [21, 3, 3, 0, 2, 2, 10]
    let effects := [TlsEngine.Effect.wire fatal, .log 10, .failed 10, .closeWrite]
    ∃ (session : CloseSession) (start intermediate next drained : CloseMachine)
      (head : Effect (Output (delivery.Received Own))),
      Transport.new (Output (delivery.Received Own)) 16#usize session 0#u64 = ok (some start) ∧
      delivery.TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content
        sliceRef sliceMut noInstalledKey start prefixInput = ok (.Taken, intermediate) ∧
      TlsEngine.Transition codec crypto config (TlsEngine.initial config)
        (.input (.record (bytes handshakePrefixWire))) .silent pending ∧
      delivery.TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content
        sliceRef sliceMut noInstalledKey intermediate closing = ok (.Taken, next) ∧
      TlsEngine.Transition codec crypto config pending (.input (.record (bytes closeWire))) .silent
        ⟨TlsEngine.erase staged, effects⟩ ∧ next.read = .Failed ∧
      Transport.Insts.Fictionet_coreSourceEffect.next next = ok (some head, drained) ∧
      TransportProofs.effect (output (CloseReceive.effect seePayload)) head = .wire fatal := by
  dsimp only
  obtain ⟨session, start, intermediate, after, _, built, prefixRun,
    prefixStep, opened, _, _, held, _, rep⟩ := handshake_prefix_witness
  let wire : fictionet_core.piece.Piece Own := ⟨closeWire, 0#usize, 7#usize⟩
  let raw : Tls.TLSPlaintext := ⟨21, 771, [1, 0]⟩
  let header : record.Header := ⟨21#u8, 771#u16, 2#usize⟩
  let content : read.RecordContent := ⟨21#u8, 2#usize, .Plaintext, .Plaintext⟩
  let c := HandshakeReceive.retained config (TlsEngine.initial config).connection [2]
  change Related view initialHandshakeRest (CloseReceive.effect seePayload) config intermediate ⟨c, []⟩ at rep
  have live := rep.2.2.1.2
  simp only [opened] at live
  obtain ⟨side, _, _, serverFinished, writeClosed, _, _, rest⟩ := live.2.2
  obtain ⟨_, _, _, canceled, mode, readKey, writeKey, earlyWrite⟩ := rest
  have client : after.state.progress.side = .Client := by
    cases h : after.state.progress.side <;> simp_all [Side.spec, config]
  have notFinished : after.state.progress.server_finished = false := serverFinished
  have notCanceled : after.state.state.state.state.read_canceled = false := canceled
  obtain ⟨_, _, _, cursor⟩ := rep.2.2.2
  have emptyCursor := TransportProofs.cursor_empty cursor
  change SendCursor.is_empty intermediate.outgoing = ok true at emptyCursor
  have pending : (alloc.vec.Vec.deref after.state.state.state.state.receiver.fragments.buffer).val ≠ [] := by
    intro none
    have represented := (Reassembly.pending _ held).2
    simp [bytes, none] at represented
  have visible : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref sliceRef wire =
      ok closeWire := by
    simp [fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref, sliceRef, wire,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv, closeWire]
  have decoded : TlsEngine.decodeRecord (bytes closeWire) = .ok raw := by decide +kernel
  have framed : record.decode closeWire = ok (.Ok header) := closeWire_header decoded
  have unchanged : { intermediate with read := .Open after } = intermediate := by
    cases intermediate
    cases opened
    rfl
  have admitted : read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open
      noInstalledKey sliceRef intermediate wire = ok (.Body header wire, intermediate) := by
    simp [read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open,
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_before_server_hello,
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_header,
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_content_header,
      read.TransportSessionConnectionBWriteAReadPTOutputN.content_header_fault,
      write.TransportSessionConnectionBWritePTOutputN.receive_record_prefix,
      write.TransportSessionConnectionBWritePTOutputN.receive_compatibility,
      write.TransportSessionConnectionBWritePTOutputN.receive_envelope,
      control.TransportSessionConnectionPTOutputN.frame_record,
      control.TransportSessionConnectionPTOutputN.admit_record, Progress.owes_flight, SendCursor.is_empty,
      Transport.read_state, Transport.live_mut, opened, visible, framed, header, client, notFinished,
      read.Read.header_fault, read.Read.protection, read.header_fault, read.Read.skip_before_server_hello,
      mode, readKey, record.PLAINTEXT_LIMIT, unchanged, emptyCursor, writeClosed]
  have inspected : read.Read.inspect_body noInstalledKey after.state.state.state header closeWire =
      ok (.Ready content, closeWire) := by
    simp [read.Read.inspect_body, read.Read.inspect_regular, mode, readKey, header, content]
  obtain ⟨borrow⟩ := slice_borrow wire (by decide) (by decide +kernel)
  have range : borrow.wire = closeWire := by
    simpa only [Result.ok.injEq] using borrow.viewed.symm.trans visible
  obtain ⟨ready, payload, _, checkedBody, chosen, peeked, exactData, _, _, _⟩ := stage_owned
    noInstalledKey intermediate after opened header wire borrow content closeWire (by rw [range])
    (by rw [range]; decide +kernel) (by rwa [range])
  have staged : read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery noInstalledKey
      sliceRef sliceMut intermediate wire = ok (.Ready ready, intermediate) := by
    simp [read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery, admitted, checkedBody]
  have data : bytes payload = [1, 0] := by rw [exactData]; decide +kernel
  have classified : delivery.Receive.classify after.state.state.state.state after.state.progress
      ready.content.opened_with ready.content.kind payload = ok (.Reject 10#u8) := by
    simp [delivery.Receive.classify, chosen, content, notCanceled, handshake.Receiver.pending,
      handshake.Reassembly.pending, core.slice.Slice.is_empty, Slice.length, pending]
  have prep : RecordIntake.deliveryState config c ready.content.opened_with = c := by rw [chosen]; rfl
  have rejected : Delivery.Meaning codec crypto config
      (RecordIntake.deliveryState config c ready.content.opened_with) (byte ready.content.kind)
      (bytes payload) (.Reject 10#u8) := by
    rw [prep, chosen, data]
    have alertKind : byte 21#u8 = 21 := rfl
    simp [Delivery.Meaning, TlsEngine.contentChecks, TlsEngine.fault, content, alertKind, c,
      HandshakeReceive.retained, TlsEngine.initial]
    rfl
  have checkedRecord : TlsEngine.Good (TlsEngine.recordChecks config c raw) := by
    simp [TlsEngine.Good, TlsEngine.recordChecks, TlsEngine.readTraffic, c,
      HandshakeReceive.retained, TlsEngine.initial, raw, config]
  have received : ∀ d out, TlsEngine.Deliver codec crypto config
      (RecordIntake.deliveryState config c ready.content.opened_with)
      (byte ready.content.kind) (bytes payload) d out → TlsEngine.ReceiveRecord codec crypto config c raw d out := by
    rw [prep, chosen, data]
    intro d out delivery
    exact .plain c d raw out (by decide) checkedRecord rfl delivery
  have keys : Alerts.WriteKeyRep codec crypto noInstalledKey config after.state.state c := by
    simp [Alerts.WriteKeyRep, Alerts.alertKey, earlyWrite, writeKey, Alerts.DirectionRep]
    rfl
  have aead : TlsEngine.AeadServicesOk crypto :=
    supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨next, out, ran, abort, step, related⟩ := HandshakeReceive.receive_rejected_content_step codec crypto
    services aead (writer := sliceMut) rep after opened (by decide) keys wire closeWire ready staged
    raw decoded payload peeked 10#u8 classified rejected received
  have effects : out = [.wire [21, 3, 3, 0, 2, 2, 10], .log 10, .failed 10, .closeWrite] := by
    cases abort with
    | closed _ closed => cases closed
    | held _ _ held => cases held
    | exhausted _ _ protected_ _ => exact (protected_ rfl).elim
    | alert _ _ _ _ _ sent =>
      cases sent with
      | encrypted _ _ _ _ protected_ _ _ _ _ _ _ _ _ => exact (protected_ rfl).elim
      | plain version _ _ _ permitted _ =>
        rcases permitted with rfl | ⟨_, _, wrong, _⟩
        · decide +kernel
        · cases wrong
  subst out
  have failed : next.read = .Failed := by
    have phase := related.2.2.1.2
    cases status : next.read with
    | Failed => rfl
    | Open | Closed => simp only [status] at phase; cases phase.1
  obtain ⟨out, drained, _, drainedCall, observed, _⟩ := TransportProofs.drain_step
    (Live view initialHandshakeRest config) (output (CloseReceive.effect seePayload)) codec crypto config _ _ related
  have found := TlsEngine.Observation.output.inj (drain_head observed)
  cases out with
  | none => cases found
  | some head =>
    exact ⟨session, start, intermediate, next, drained, head,
      built, prefixRun, prefixStep, ran, step, failed, drainedCall, Option.some.inj found⟩

#print axioms interleaved_alert_witness


end TlsRust.Control

namespace TlsRust.EarlySkip

/-- Consume pre-ServerHello rejected early records exactly within the byte
budget, without touching the output queue or attempting authentication. An
exceeded budget takes the spec's fatal step. Other bodies stay owned and
unchanged for the remaining receive stages. -/
theorem receive_before_open_step (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (inst : Aead A) (rep : Related (octets := octets) (rest := rest) (other := other)
      (cfg := cfg) (rust := rust) (spec := spec))
    (keep : ∀ prev cache c value, rest prev cache c →
      rest (countWrite prev value) cache { c with earlySkipped := value.val })
    (keys : match rust.read with
      | .Open s | .Closed s => Alerts.WriteKeyRep w k inst cfg s.state.state spec.connection
      | .Failed => True)
    (buffer : core.convert.AsRef B (Slice U8)) (wire : fictionet_core.piece.Piece B)
    (visible : Slice U8)
    (view : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer wire = ok visible) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open inst buffer rust wire = ok (result, next) ∧
      match result with
      | .Taken => ∃ target, TlsEngine.Transition w k cfg spec (.input (.record (bytes visible))) .silent target ∧
          Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg next target
      | .Blocked returned => returned = wire ∧ next = rust ∧ ∀ target,
          ¬ TlsEngine.Transition w k cfg spec (.input (.record (bytes visible))) .silent target
      | .Body header returned => header.kind ≠ 20#u8 ∧ returned = wire ∧ next = rust ∧
          spec.connection.failed = false ∧ spec.connection.readClosed = false ∧
          TlsEngine.ReadsRecords cfg spec.connection ∧ header.length.val = (bytes visible).length - 5 ∧
          TlsEngine.decodeRecord (bytes visible) = .ok (Receive.framedPlaintext header visible) ∧
          (TlsEngine.Good (TlsEngine.recordChecks cfg spec.connection (Receive.framedPlaintext header visible)) ∨
           TlsEngine.Skippable cfg spec.connection (Receive.framedPlaintext header visible)) ∧
          ¬ BeforeHello cfg spec.connection (Receive.framedPlaintext header visible) := by
  obtain ⟨result, next, ran, checkedHeader⟩ := receive_record_header_step w k services aead inst rep
    (by cases h : rust.read <;> simp only [h] at keys ⊢ <;> exact keys) buffer wire visible view
  cases result with
  | Taken => exact ⟨.Taken, next,
      by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open, ran], checkedHeader⟩
  | Blocked returned => exact ⟨.Blocked returned, next,
      by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open, ran], checkedHeader⟩
  | Body header returned =>
    obtain ⟨nonCcs, owner, same, active, opened, reading, measured, decoded, checked⟩ := checkedHeader
    subst returned
    subst next
    obtain ⟨s, openState, projection⟩ := open_projection rep active opened
    have held := rep.2.2.1.2
    simp only [openState] at held
    obtain ⟨_, _, _, _, _, _, _, _, _, count, limit, _⟩ := held
    let raw := Receive.framedPlaintext header visible
    have size : raw.fragment.length = header.length.val := by simpa [raw, Receive.framedPlaintext] using measured.symm
    have max : header.length.val ≤ 16640 := size ▸ (TlsEngine.decodeRecord_sound decoded).2
    obtain ⟨result, next, inspected, meaning⟩ := live_skip cfg spec.connection s.state.state.state
      projection header raw rfl size max count limit
    have unchanged : { rust with read := .Open s } = rust := by cases rust; simp_all
    cases result with
    | ForDelivery =>
      obtain ⟨rfl, later⟩ := meaning
      exact ⟨.Body header wire, rust,
        by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open, ran,
          TransportSessionConnectionBWriteAReadPTOutputN.receive_before_server_hello, Transport.live_mut,
          openState, inspected, unchanged],
        nonCcs, rfl, rfl, active, opened, reading, measured, decoded, checked, later⟩
    | Skipped =>
      obtain ⟨⟨skip, before⟩, fits, value, total, rfl⟩ := meaning
      let after := { spec.connection with earlySkipped := value.val }
      have discarded : TlsEngine.ReceiveRecord w k cfg spec.connection raw after [] := by
        rw [show after = { spec.connection with earlySkipped := spec.connection.earlySkipped + raw.fragment.length } from
          by simp [after, total]]
        exact .skip _ _ skip (size.symm ▸ max) (.inl before) fits
      have move := Receive.received active opened reading decoded discarded
        (by simpa [after, active] using Control.pending_bound rep)
      refine ⟨.Taken, _, ?_, ⟨after, spec.output⟩, ?_, accounted rep openState value (fun _ _ _ => keep _ _ _ value)⟩
      · simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open, ran,
          TransportSessionConnectionBWriteAReadPTOutputN.receive_before_server_hello, Transport.live_mut,
          openState, inspected, countWrite]
      · simpa [after, active] using move
    | LimitExceeded =>
      obtain ⟨rfl, ⟨skip, before⟩, exceeds⟩ := meaning
      obtain ⟨erased, effects, abort, aborted, related⟩ :=
        Alerts.abort_agrees w k services aead inst 10#u8 rep active
          (by simpa only [openState] using keys)
      have rejected : TlsEngine.ReceiveRecord w k cfg spec.connection raw (TlsEngine.erase spec.connection) effects :=
        .skipExceeded _ _ _ _ skip (size.symm ▸ max) (.inl before) exceeds (by simpa [byte] using aborted)
      have move := Receive.received active opened reading decoded rejected
        (by simpa [TlsEngine.erase] using Control.pending_bound related)
      refine ⟨.Taken, erased, ?_, ⟨TlsEngine.erase spec.connection, effects⟩, ?_, related⟩
      · simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open, ran,
          TransportSessionConnectionBWriteAReadPTOutputN.receive_before_server_hello, Transport.live_mut,
          openState, inspected, unchanged, abort]
      · simpa [TlsEngine.erase] using move


end TlsRust.EarlySkip

namespace TlsRust.ReadBody

/-- The checked plaintext path preserves the endpoint and original backing.
The narrowed body supplies the exact content of the spec's plaintext record. -/
theorem receive_checked_plaintext (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (inst : Aead A)
    (session : Session (Connection B (Write A (Read A S))) P T) (openRust : rust.read = .Open session)
    (key : session.state.state.state.key = .Plaintext)
    (earlyOff : session.state.state.state.early ≠ .Accepted ∨ session.state.state.state.early_key = none)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (wire : Piece B) (held : Owned.RangeBorrow reader writer wire) (header : Header)
    (extent : header.length.val + 5 = held.wire.length)
    (checked : TlsEngine.Good (TlsEngine.recordChecks cfg spec.connection
      (Receive.framedPlaintext header held.wire)))
    (nonCcs : byte header.kind ≠ 20) (epoch : (TlsEngine.readTraffic cfg spec.connection).epoch = .plaintext) :
    ∃ ready payload part,
      TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body inst reader writer rust header wire =
        ok (.Ready ready, rust) ∧ ready.wire = wire ∧ ready.content.opened_with = .Plaintext ∧
      ReadyRecord.into_content reader ready = ok (ready.content, payload) ∧
      payload.bytes = wire.bytes ∧ payload.start.val = wire.start.val + 5 ∧
      Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader payload = ok part ∧
      ReadyRecord.payload reader ready = ok part ∧
      Inspected inst session.state.state.state header held.wire ready.content part ∧
      TransportSessionConnectionBWriteAReadPTOutputN.defer_record inst reader writer rust ready = ok wire ∧
      ∀ d effects, TlsEngine.Deliver w k cfg spec.connection (byte ready.content.kind) (bytes part) d effects →
        TlsEngine.ReceiveRecord w k cfg spec.connection (Receive.framedPlaintext header held.wire) d effects := by
  let content : RecordContent := ⟨header.kind, header.length, .Plaintext, .Plaintext⟩
  let rx := session.state.state.state
  change rx.key = .Plaintext at key
  change rx.early ≠ .Accepted ∨ rx.early_key = none at earlyOff
  have inspection : Read.inspect_body inst rx header held.wire = ok (.Ready content, held.wire) := by
    cases mode : rx.early with
    | Accepted =>
      rcases earlyOff with no | withoutKey
      · exact (no mode).elim
      · simp [Read.inspect_body, mode, withoutKey, Read.inspect_regular, key, content]
    | Regular | SkipBeforeServerHello | TrialAfterServerHello =>
      all_goals simp [Read.inspect_body, mode, Read.inspect_regular, key, content]
  change Read.inspect_body inst session.state.state.state header held.wire = ok (.Ready content, held.wire) at inspection
  obtain ⟨body, part, extract, owner, start, _, visible, view, peeked⟩ :=
    Owned.ready_record_content held held.wire rfl content (by change 5 + header.length.val ≤ _; omega)
  have contents : bytes part = (Receive.framedPlaintext header held.wire).fragment := by
    rw [view]
    have size : header.length.val = (bytes held.wire).length - 5 := by
      simp [bytes, Slice.length] at extent ⊢
      omega
    simp [content, Open.segment, Receive.framedPlaintext, size]
  refine ⟨⟨content, wire⟩, body, part, ?_, rfl, rfl, ?_, ?_, start, visible,
    by simpa only [held.unchanged] using peeked,
    ⟨held.wire, inspection, rfl, by change 5 + header.length.val ≤ _; omega, view.symm⟩, ?_, ?_⟩
  · simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body, Transport.read_state,
      openRust, held.borrowed, inspection, held.unchanged]
  · simpa only [held.unchanged] using extract
  · simpa only [held.unchanged] using owner
  · simpa only [held.unchanged] using defer_checked inst reader writer rust session openRust wire held
      content held.wire rfl (by simp [Read.reseal, content])
  · intro d effects delivers
    rw [contents] at delivers
    exact .plain _ _ _ _ nonCcs checked epoch delivers

/-- Compose regular record authentication with owned delivery staging. A
failed handshake trial or fatal record already takes its spec transition.
A ready result leaves the endpoint unchanged and retains the original
range for the subsequent `Deliver` operation. -/
theorem receive_checked_regular (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (inst : Aead A)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (rep : Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg rust spec)
    (keep : ∀ prev cache c value, rest prev cache c →
      rest (countWrite prev value) cache { c with earlySkipped := value.val })
    (session : Session (Connection B (Write A (Read A S))) P T) (openRust : rust.read = .Open session)
    (writeKey : Alerts.WriteKeyRep w k inst cfg session.state.state spec.connection)
    (epoch : Epoch) (traffic : Traffic A) (info : TlsEngine.SuiteInfo)
    (key : session.state.state.state.key = .Protected epoch traffic)
    (agrees : KeyAgreement w k inst spec.connection spec.connection.read info traffic)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (wire : Piece B) (held : Owned.RangeBorrow reader writer wire)
    (raw : Tls.TLSPlaintext) (decoded : TlsEngine.decodeRecord (bytes held.wire) = .ok raw)
    (header : Header) (extent : header.length.val + 5 = held.wire.length)
    (size : header.length.val = raw.fragment.length) (outer : raw.ctype = 23)
    (checked : TlsEngine.Good (TlsEngine.recordChecks cfg spec.connection raw))
    (active : spec.connection.failed = false) (opened : spec.connection.readClosed = false)
    (reads : TlsEngine.ReadsRecords cfg spec.connection)
    (regular : ¬ (cfg.side = .server ∧ spec.connection.earlyAccepted = true ∧ spec.connection.earlyEnded = false))
    (afterHello : ¬ EarlySkip.BeforeHello cfg spec.connection raw) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body inst reader writer rust header wire =
        ok (result, next) ∧
      match result with
      | .Taken => ∃ target, TlsEngine.Transition w k cfg spec (.input (.record (bytes held.wire))) .silent target ∧
          Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg next target
      | .Blocked _ => False
      | .Ready ready => next = rust ∧
        ready.content.opened_with = .Regular ∧ ready.content.epoch = epoch ∧
        ∃ payload part, read.ReadyRecord.into_content reader ready = ok (ready.content, payload) ∧
          payload.bytes = ready.wire.bytes ∧ payload.start.val = wire.start.val + 5 ∧
          payload.end.val = payload.start.val + ready.content.content_bytes.val ∧
          Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader payload = ok part ∧
      ReadyRecord.payload reader ready = ok part ∧
          Inspected inst session.state.state.state header held.wire ready.content part ∧
          TransportSessionConnectionBWriteAReadPTOutputN.defer_record inst reader writer rust ready = ok wire ∧
          ∀ d effects,
            TlsEngine.Deliver w k cfg (TlsEngine.bumpRead cfg { spec.connection with earlySkipEnded := true })
              (byte ready.content.kind) (bytes part) d effects →
            TlsEngine.ReceiveRecord w k cfg spec.connection raw d effects := by
  have live := rep.2.2.1.2
  rw [openRust] at live
  obtain ⟨_, _, _, _, _, _, _, _, projection, _⟩ := live
  let rx := session.state.state.state
  change ReadHeader.ReadProjection cfg rx spec.connection at projection
  have protected_ : spec.connection.read.epoch ≠ .plaintext := by
    rw [← projection.regular, key]
    exact projection.encrypted _ _ key
  have notAccepted : rx.early ≠ .Accepted := fun h => regular (projection.accepted.mp h)
  have trial := ReadHeader.trial_iff_skippable projection raw outer afterHello
  have usesRegular : Read.inspect_body inst rx header held.wire = Read.inspect_regular inst rx header held.wire := by
    cases mode : rx.early <;> simp_all [Read.inspect_body]
  obtain ⟨⟨result, edited⟩, ran, meaning⟩ := ok_of_spec
    (inspect_regular_record w k cfg spec.connection inst rx epoch traffic key info agrees services header held.wire
      extent raw decoded checked outer protected_ regular trial)
  have openedBody : Read.inspect_body inst rx header held.wire = ok (result, edited) := usesRegular.trans ran
  change Read.inspect_body inst session.state.state.state header held.wire = ok (result, edited) at openedBody
  cases result with
  | Fatal code =>
    obtain ⟨erased, effects, abort, aborted, related⟩ :=
      Alerts.abort_agrees w k services aead inst code rep active (by simpa only [openRust] using writeKey)
    have move := Receive.received active opened reads decoded (meaning _ _ aborted)
      (by simpa [TlsEngine.erase] using Control.pending_bound related)
    refine ⟨.Taken, erased, ?_, ⟨TlsEngine.erase spec.connection, effects⟩, ?_, related⟩
    · simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body, Transport.read_state,
        openRust, held.borrowed, openedBody,
        TransportSessionConnectionBWriteAReadPTOutputN.reject_checked_body, abort, massert]
    · simpa [TlsEngine.erase] using move
  | RejectedEarly =>
    obtain ⟨_, skip, failed⟩ := meaning
    obtain ⟨next, target, discarded, step, related⟩ := EarlySkip.skip_after_server_hello_step w k services aead inst
      rep keep (by simpa only [openRust] using writeKey) (bytes held.wire) raw decoded header.length size
      active opened reads skip failed
    refine ⟨.Taken, next, ?_, target, step, related⟩
    simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body, Transport.read_state,
      openRust, held.borrowed, openedBody, discarded]
  | Ready content =>
    obtain ⟨payload, ⟨meta', equal, picked, atEpoch, _, length, kept, octets'⟩, received⟩ := meaning
    have same : content = meta' := BodyCheck.Ready.inj equal
    subst meta'
    have fits : 5 + content.content_bytes.val ≤ held.wire.length := by
      have measure := congrArg List.length octets'
      simp [Open.segment, bytes] at measure
      change edited.val.length = held.wire.length at kept
      omega
    obtain ⟨body, view, extract, owns, start, stop, readable, bytesRead, peeked⟩ :=
      Owned.ready_record_content held edited kept content fits
    have editedFits : 5 + content.content_bytes.val ≤ edited.length := kept.symm ▸ fits
    have regularLaw : RegularOpens inst rx (DecryptFor w k spec.connection spec.connection.read info) := by
      intro e t installed
      rw [key] at installed
      cases installed
      exact agrees.opens
    obtain ⟨resealed, _⟩ := inspect_regular_reseal inst rx _ regularLaw held.wire header extent content edited ran
    refine ⟨.Ready ⟨content, held.commit edited⟩, rust, ?_, rfl, picked, atEpoch, body, view, extract,
      owns, start, stop, readable, peeked, ⟨edited, openedBody, kept, editedFits, bytesRead.symm⟩,
      defer_checked inst reader writer rust session openRust wire held content edited kept resealed, ?_⟩
    · simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body, Transport.read_state,
        openRust, held.borrowed, openedBody]
    · intro d effects step
      rw [bytesRead, octets'] at step
      exact received _ _ step


end TlsRust.ReadBody

namespace TlsRust.RecordIntake

/-- Public record intake preserves a refused owner and rules out every spec
transition for that wire input. Terminal and ignored records take a spec
transition. Ready records identify the verified content and decryption
prestate for the subsequent delivery step. -/
theorem receive_record_for_delivery (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (inst : Aead A)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (rep : Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg rust spec)
    (known : TlsEngine.KeysKnown k spec.connection)
    (keep : ∀ prev cache c value, rest prev cache c →
      rest (countWrite prev value) cache { c with earlySkipped := value.val })
    (writeKeys : match rust.read with
      | .Open s | .Closed s => Alerts.WriteKeyRep w k inst cfg s.state.state spec.connection
      | .Failed => True)
    (readKeys : ∀ s, rust.read = .Open s → ReadKeys w k cfg inst spec.connection s.state.state.state)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (wire : Piece B) (held : Owned.RangeBorrow reader writer wire) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery inst reader writer rust wire =
        ok (result, next) ∧
      match result with
      | .Taken => ∃ target, TlsEngine.Transition w k cfg spec (.input (.record (bytes held.wire))) .silent target ∧
          Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg next target
      | .Blocked returned => returned = wire ∧ next = rust ∧ ∀ target,
          ¬ TlsEngine.Transition w k cfg spec (.input (.record (bytes held.wire))) .silent target
      | .Ready ready => next = rust ∧
          TransportSessionConnectionBWriteAReadPTOutputN.defer_record inst reader writer rust ready = ok wire ∧
          ∃ part,
          ReadyForDelivery w k cfg spec.connection reader wire held.wire ready part ∧
          InspectedRecord inst reader rust wire held.wire ready part := by
  obtain ⟨stage, after, ran, result⟩ := EarlySkip.receive_before_open_step w k services aead inst rep keep
    (by cases read : rust.read <;> simp only [read] at writeKeys ⊢ <;> exact writeKeys)
    reader wire held.wire held.viewed
  cases stage with
  | Taken =>
    exact ⟨.Taken, after,
      by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery, ran], result⟩
  | Blocked returned =>
    exact ⟨.Blocked returned, after,
      by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery, ran], result⟩
  | Body header returned =>
    obtain ⟨nonCcs, owner, unchanged, active, opened, reads, measured, decoded, passed, notBefore⟩ := result
    subst returned
    subst after
    obtain ⟨s, openRust, projection⟩ := ReadHeader.open_projection rep active opened
    let raw := Receive.framedPlaintext header held.wire
    have nonCcsRaw : raw.ctype ≠ 20 := by
      change byte header.kind ≠ 20
      intro eq
      exact nonCcs ((ReadHeader.kind_eq header 20#u8).mp eq)
    have extent : header.length.val + 5 = held.wire.length := by
      have serialized := (TlsEngine.decodeRecord_sound decoded).1.2
      have size := congrArg List.length serialized
      simp [Tls.tlsPlaintextG, Tls.u8, Tls.u16, Tls.be, bytes, Slice.length] at measured size ⊢
      omega
    have size : header.length.val = raw.fragment.length := by simpa [raw, Receive.framedPlaintext] using measured
    have limit := (TlsEngine.decodeRecord_sound decoded).2
    have visibleLimit : held.wire.length ≤ 16645 := by
      rw [← extent, size]
      exact Nat.add_le_add_right limit 5
    have inspected (ready : ReadyRecord B) (part : Slice U8)
        (body : ReadBody.Inspected inst s.state.state.state header held.wire ready.content part) :
        InspectedRecord inst reader rust wire held.wire ready part :=
      ⟨header, s, ran, openRust, visibleLimit, body⟩
    have writeKey : Alerts.WriteKeyRep w k inst cfg s.state.state spec.connection := by
      simpa only [openRust] using writeKeys
    cases readKeys s openRust with
    | plaintext key earlyOff epoch =>
      have noSkip : ¬ TlsEngine.Skippable cfg spec.connection raw := by
        intro skip
        rcases known with prior | protected_
        · exact notBefore ⟨skip, prior.2.2.2.2.2⟩
        · exact protected_.2.2 (by rw [← projection.regular, key]; rfl)
      have good := passed.resolve_right noSkip
      obtain ⟨ready, payload, part, staged, same, selection, extract, owns, start, actual, peeked, body, deferred, delivers⟩ :=
        ReadBody.receive_checked_plaintext (cfg := cfg) (spec := spec) w k inst s openRust key earlyOff reader writer
          wire held header extent good nonCcsRaw epoch
      have taken : ∀ d effects,
          TlsEngine.Deliver w k cfg (deliveryState cfg spec.connection ready.content.opened_with)
            (byte ready.content.kind) (bytes part) d effects →
          TlsEngine.ReceiveRecord w k cfg spec.connection raw d effects := by
        simpa only [selection, deliveryState] using delivers
      refine ⟨.Ready ready, rust, ?_, rfl, deferred, part, ⟨raw, payload, decoded, extract,
        by simpa only [same] using owns, start, actual, peeked, taken⟩, inspected ready part body⟩
      simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery, ran, staged]
    | regular epoch traffic info key agrees regular =>
      have protected_ : (TlsEngine.readTraffic cfg spec.connection).epoch ≠ .plaintext := by
        simp only [TlsEngine.readTraffic, regular, ↓reduceIte, ← projection.regular, key]
        exact projection.encrypted _ _ key
      obtain ⟨outer, good⟩ := protected_checks spec.connection raw protected_ nonCcsRaw limit passed
      obtain ⟨ready, next, staged, meaning⟩ := ReadBody.receive_checked_regular w k inst services aead rep keep s
        openRust writeKey epoch traffic info key agrees reader writer wire held raw decoded header extent size outer
        good active opened reads regular notBefore
      refine ⟨ready, next, by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery,
        ran, staged], ?_⟩
      cases ready with
      | Taken => exact meaning
      | Blocked => exact meaning.elim
      | Ready body =>
        obtain ⟨same, selection, _, payload, part, extract, owns, start, _, actual, peeked, openedBody, deferred, delivers⟩ := meaning
        have taken : ∀ d effects,
            TlsEngine.Deliver w k cfg (deliveryState cfg spec.connection body.content.opened_with)
              (byte body.content.kind) (bytes part) d effects →
            TlsEngine.ReceiveRecord w k cfg spec.connection raw d effects := by
          simpa only [selection, deliveryState] using delivers
        exact ⟨same, deferred, part, ⟨raw, payload, decoded, extract, owns, start, actual, peeked, taken⟩,
          inspected body part openedBody⟩
    | early early readEarly info earlyKey earlySpec earlyAgreement accepts =>
      have protected_ : (TlsEngine.readTraffic cfg spec.connection).epoch ≠ .plaintext := by
        simp [TlsEngine.readTraffic, accepts.1, accepts.2.1, accepts.2.2, earlySpec,
          projection.early_epoch _ earlySpec]
      obtain ⟨outer, good⟩ := protected_checks spec.connection raw protected_ nonCcsRaw limit passed
      obtain ⟨ready, next, staged, meaning⟩ := ReadBody.receive_checked_early w k inst services aead rep s openRust
        writeKey early readEarly info earlyKey earlySpec earlyAgreement reader writer
        wire held raw decoded header extent good outer active opened reads accepts
      refine ⟨ready, next, by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery,
        ran, staged], ?_⟩
      cases ready with
      | Taken => exact meaning
      | Blocked => exact meaning.elim
      | Ready body =>
        obtain ⟨same, payload, part, extract, owns, start, _, actual, peeked, openedBody, deferred, delivers⟩ := meaning
        have taken : ∀ d effects,
            TlsEngine.Deliver w k cfg (deliveryState cfg spec.connection body.content.opened_with)
              (byte body.content.kind) (bytes part) d effects →
            TlsEngine.ReceiveRecord w k cfg spec.connection raw d effects := by
          cases selection : body.content.opened_with with
          | Plaintext | Regular => simp only [selection] at delivers
          | Early => simp only [selection] at delivers; simpa only [selection, deliveryState] using delivers.2
        exact ⟨same, deferred, part, ⟨raw, payload, decoded, extract, owns, start, actual, peeked, taken⟩,
          inspected body part openedBody⟩


end TlsRust.RecordIntake

namespace TlsRust.Control

private theorem stage_owned {A S P E : Type} {T N : Usize}
    (inst : record.Aead A) (rust : ReadHeader.Endpoint Own A S P E T N)
    (session : Session (Connection Own (write.Write A (read.Read A S))) P T)
    (opened : rust.read = .Open session) (header : record.Header)
    (wire : fictionet_core.piece.Piece Own) (held : Owned.RangeBorrow sliceRef sliceMut wire)
    (content : read.RecordContent) (edited : Slice U8) (width : edited.length = held.wire.length)
    (fits : 5 + content.content_bytes.val ≤ held.wire.length)
    (checked : read.Read.inspect_body inst session.state.state.state header held.wire = ok (.Ready content, edited)) :
    ∃ (ready : read.ReadyRecord Own) (part : Slice U8) (owned : fictionet_core.piece.Piece Own),
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body inst sliceRef sliceMut rust header wire =
        ok (.Ready ready, rust) ∧ ready.content = content ∧
      read.ReadyRecord.payload sliceRef ready = ok part ∧
      bytes part = TlsRust.Open.segment edited 5 (5 + content.content_bytes.val) ∧
      read.ReadyRecord.into_content sliceRef ready = ok (ready.content, owned) ∧
      fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref sliceRef owned = ok part ∧
      ready = ⟨content, held.commit edited, ready.saved⟩ := by
  obtain ⟨owned, part, extract, _, _, _, actual, data, peeked⟩ :=
    Owned.ready_record_content held edited width content fits
  refine ⟨⟨content, held.commit edited, none⟩, part, owned, ?_, rfl, peeked, data, extract, actual, rfl⟩
  simp [read.TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body,
    Transport.read_state, opened, held.borrowed, checked]


end TlsRust.Control
