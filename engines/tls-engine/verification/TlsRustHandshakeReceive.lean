import TlsRustCloseReceive
import TlsRustReassembly

open Aeneas Aeneas.Std Result
open fictionet_engine_tls control delivery read record transport write
open fictionet_core.piece (Piece)
open TlsRust.Delivery (Endpoint)
open TlsRust.RecordIntake (deliveryState)
open TlsEngine (Codec Config Crypto Deliver Good ReceiveRecord State Transition)

namespace TlsRust.HandshakeReceive

variable {A B S P : Type} {T N : Usize}
  {reader : core.convert.AsRef B (Slice U8)} {writer : core.convert.AsMut B (Slice U8)}
  {inst : Aead A}
  {octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes}
  {rest : Write A (Read A (Receive S)) → tickets.Tickets P T → State → Prop}
  {view : Piece B → Tls.Bytes} {cfg : Config}
  {rust : Endpoint B A S P T N} {spec : TlsEngine.Endpoint}

def retained (cfg : Config) (c : State) (content : Tls.Bytes) : State :=
  { c with incomingFragment := c.incomingFragment ++ content
           incomingEpoch := (TlsEngine.readTraffic cfg c).epoch }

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

/-- A record ending inside its first handshake message takes the prefix
transition even with a full effect queue. It stores exactly the received
prefix and its epoch, commits the selected nonce and preserves the FIFO. -/
theorem receive_prefix_step (w : Codec) (k : Crypto)
    (rep : Control.Related octets rest (CloseReceive.effect view) cfg rust spec)
    (session : Session (Connection B (Write A (Read A (Receive S)))) P T)
    (opened : rust.read = .Open session) (reading : TlsEngine.ReadsRecords cfg spec.connection)
    (wire : Piece B) (visible : Slice U8) (ready : ReadyRecord B)
    (staged : TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery inst reader writer rust wire =
      ok (.Ready ready, rust)) (raw : Tls.TLSPlaintext)
    (decoded : TlsEngine.decodeRecord (bytes visible) = .ok raw)
    (payload : Slice U8) (peeked : ready.payload reader = ok payload)
    (classified : Receive.classify session.state.state.state.state session.state.progress
      ready.content.opened_with ready.content.kind payload = ok .Handshake)
    (held : Reassembly.Held session.state.state.state.state.receiver.fragments spec.connection.incomingFragment)
    (aligned : spec.connection.incomingFragment = [] ∨ Reassembly.Epoch.spec
      session.state.state.state.state.receiver.epoch = Reassembly.Epoch.spec ready.content.epoch)
    (short : TlsEngine.Incomplete (spec.connection.incomingFragment ++ bytes payload))
    (nonempty : bytes payload ≠ [])
    (readingData : (deliveryState cfg spec.connection ready.content.opened_with).readCanceled = false)
    (checks : Good (TlsEngine.contentChecks w cfg (deliveryState cfg spec.connection ready.content.opened_with) 22
      (bytes payload)))
    (receive : ∀ d out, Deliver w k cfg (deliveryState cfg spec.connection ready.content.opened_with)
      22 (bytes payload) d out → ReceiveRecord w k cfg spec.connection raw d out)
    (advance : ∀ receiver : handshake.Receiver,
      Reassembly.Held receiver.fragments (spec.connection.incomingFragment ++ bytes payload) →
      receiver.epoch = ready.content.epoch → ∃ rx,
      ReadAReceive.commit inst { session.state.state.state with state :=
        { session.state.state.state.state with receiver } } ready.content.opened_with = ok rx ∧
      (rest session.state.state session.tickets spec.connection →
        rest { session.state.state with state := rx } session.tickets
          (retained cfg (deliveryState cfg spec.connection ready.content.opened_with) (bytes payload)))) :
    let final : TlsEngine.Endpoint := ⟨retained cfg (deliveryState cfg spec.connection ready.content.opened_with) (bytes payload),
      spec.output⟩
    ∃ next,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content reader writer inst
        rust wire = ok (.Taken, next) ∧
      Transition w k cfg spec (.input (.record (bytes visible))) .silent final ∧
      Control.Related octets rest (CloseReceive.effect view) cfg next final := by
  dsimp only
  let receiver := session.state.state.state.state.receiver
  obtain ⟨⟨taken, buffered⟩, stored, accepted, outcome⟩ := TableProofs.ok_of_spec
    (Reassembly.retain_pending receiver spec.connection.incomingFragment payload ready.content.epoch held)
  have takes : taken = true := accepted.mpr ⟨aligned, short⟩
  subst taken
  obtain ⟨rx, committed, keeps⟩ := advance buffered outcome.1 outcome.2
  let updated := { session with state := { session.state with state := { session.state.state with state := rx } } }
  let next := { rust with read := .Open updated }
  have live := rep.2.2.1.2
  simp only [opened] at live
  let c := deliveryState cfg spec.connection ready.content.opened_with
  obtain ⟨_, _, _, directions⟩ := CloseReceive.prepared_read_state cfg spec.connection ready.content.opened_with
  change c = _ at directions
  have prefixMatches : c.incomingFragment = spec.connection.incomingFragment := by rw [directions]
  have consumed : TlsEngine.Consume w k cfg c (c.incomingFragment ++ bytes payload)
      (retained cfg c (bytes payload)) [] 0 := by
    apply TlsEngine.Consume.prefix
    · simp [nonempty]
    · rwa [prefixMatches]
  have delivered : Deliver w k cfg c 22 (bytes payload) (retained cfg c (bytes payload)) [] :=
    .handshake _ _ _ _ _ readingData checks consumed
  have step := TlsEngine.Step.receive spec.connection _ (bytes visible) raw [] live.1 live.2.1 reading decoded
    (receive _ _ delivered)
  have active : (retained cfg c (bytes payload)).failed = false := by simpa only [retained, directions] using live.1
  change deliveryState cfg spec.connection ready.content.opened_with = _ at directions
  refine ⟨next, ?_, ?_, ?_⟩
  · have tail : TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.retain_handshake_fragment
        reader writer inst rust ready = ok (.Taken, next) := by
      dsimp only [receiver] at stored
      simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.retain_handshake_fragment,
        Transport.live_mut, opened, ReadyRecord.impl.content, peeked, stored, committed,
        next, updated]
    simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content, staged,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver, Transport.read_state, opened,
      ReadyRecord.impl.content, peeked, classified, tail]
  · simpa [TlsEngine.queueAfter, active] using (Transition.input _ _ spec.output _ _ step
      (by simpa [TlsEngine.queueAfter, active] using Control.pending_bound rep))
  · obtain ⟨capacity, enough, ⟨clock, _⟩, items, pending, order, cursor⟩ := rep
    obtain ⟨side, first, client, server, closed, reply, exports, component⟩ := live.2.2
    refine ⟨capacity, enough, ⟨?_, ?_⟩, items, pending, order, ?_⟩
    · simpa only [next, retained, directions] using clock
    · refine ⟨active, ?_, side, ?_, ?_, ?_, ?_, ?_, ?_, keeps component⟩
      · simpa only [retained, directions] using live.2.1
      · simpa only [retained, directions, updated] using first
      · simpa only [retained, directions, updated] using client
      · simpa only [retained, directions, updated] using server
      · simpa only [retained, directions, updated] using closed
      · simpa only [retained, directions, updated, Control.HelloOwed] using reply
      · simpa only [retained, directions, updated, Control.ExportKeys] using exports
    · simpa only [next, retained, directions] using cursor

#print axioms receive_prefix_step
#print axioms receive_rejected_content_step
#print axioms receive_wrong_epoch_step

end TlsRust.HandshakeReceive
