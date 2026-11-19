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

end TlsRust.HandshakeReceive
