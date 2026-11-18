import TlsRustCloseReceive

open Aeneas Aeneas.Std Result
open fictionet_engine_tls control delivery read record transport write
open fictionet_core.piece (Piece)
open TlsRust.Delivery (Endpoint)
open TlsRust.RecordIntake (deliveryState)
open TlsEngine (Codec Config Crypto Deliver ReceiveRecord ReadsRecords State Transition)

namespace TlsRust.PeerAlert

private def terminal (description : U8) : List (transport.Effect (Output (Received B))) :=
  [.Protocol (.Protocol (.PeerAlert description)), .Protocol (.Log description),
    .Failed description, .CloseWrite]

private def effects (description : U8) : List TlsEngine.Effect :=
  [.peerAlert (byte description), .log (byte description), .failed (byte description), .closeWrite]

variable {A B S P : Type} {T N : Usize}
  {reader : core.convert.AsRef B (Slice U8)} {writer : core.convert.AsMut B (Slice U8)}
  {inst : Aead A}

/-- A fatal peer alert replaces the FIFO and the send cursor, preserves
the clock and erases the live state, even when the original FIFO is full. -/
private theorem replace_queue (rust : Endpoint B A S P T N) (description : U8)
    (space : 4 ≤ N.val) :
    ∃ queue, QueueProofs.Holds queue (terminal description) ∧
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.peer_failure reader writer inst
        rust description = ok { rust with
          read := .Failed
          output := queue
          outgoing := ⟨alloc.vec.Vec.new _, 0#usize⟩ } := by
  obtain ⟨q, created, empty⟩ := QueueProofs.new_spec (transport.Effect (Output (Received B))) N
  obtain ⟨first, alerted, held₁⟩ := TransportProofs.push_terminal rust q [] empty
    (.Protocol (.Protocol (.PeerAlert description))) (by simp; omega)
  obtain ⟨second, logged, held₂⟩ := TransportProofs.push_terminal rust first _ held₁
    (.Protocol (.Log description)) (by simp; omega)
  obtain ⟨third, failed, held₃⟩ := TransportProofs.push_terminal rust second _ held₂
    (.Failed description) (by simp; omega)
  obtain ⟨last, closed, held₄⟩ := TransportProofs.push_terminal rust third _ held₃
    .CloseWrite (by simp; omega)
  refine ⟨last, by simpa [terminal] using held₄, ?_⟩
  simp only [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.peer_failure,
    created, alerted, logged, failed, closed, SendCursor.new, bind_ok]

private theorem erase_delivery (cfg : Config) (c : State) (key : OpenedWith) :
    TlsEngine.erase (deliveryState cfg c key) = TlsEngine.erase c := by
  cases key <;> simp [deliveryState, TlsEngine.erase, TlsEngine.bumpRead]
  all_goals split <;> rfl

variable {octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes}
  {rest : Write A (Read A (Receive S)) → tickets.Tickets P T → State → Prop}
  {view : Piece B → Tls.Bytes} {cfg : Config}
  {rust : Endpoint B A S P T N} {spec : TlsEngine.Endpoint}

/-- A staged fatal peer alert always takes the record step. The public
receive call replaces the old FIFO with the four specified effects and
erases both directions. Authentication and key commitment refer to the
same preview and the same endpoint. -/
theorem receive_peer_fatal_step (w : Codec) (k : Crypto)
    (rep : Control.Related octets rest (CloseReceive.effect view) cfg rust spec)
    (session : Session (Connection B (Write A (Read A (Receive S)))) P T)
    (opened : rust.read = .Open session) (reading : ReadsRecords cfg spec.connection)
    (wire : Piece B) (visible : Slice U8) (scratch : RecordScratch) (ready : RecordPreview B)
    (previewed : TransportSessionConnectionBWriteAReadPTOutputN.preview_record inst reader rust wire scratch =
      ok (.Ready ready, rust)) (payload : Slice U8) (peeked : ready.payload = ok payload)
    (description : U8) (classified : Receive.classify session.state.state.state.state session.state.progress
      ready.content.opened_with ready.content.kind payload = ok (.PeerFatal description))
    (advanced : Read A (Receive S))
    (committed : ReadAReceive.commit inst session.state.state.state ready.content.opened_with = ok advanced)
    (raw : Tls.TLSPlaintext) (decoded : TlsEngine.decodeRecord (bytes visible) = .ok raw)
    (meaning : Delivery.Meaning w k cfg (deliveryState cfg spec.connection ready.content.opened_with)
      (byte ready.content.kind) (bytes payload) (.PeerFatal description))
    (receive : ∀ state emitted,
      Deliver w k cfg (deliveryState cfg spec.connection ready.content.opened_with)
        (byte ready.content.kind) (bytes payload) state emitted →
      ReceiveRecord w k cfg spec.connection raw state emitted) :
    ∃ next,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content reader writer inst
        rust wire scratch = ok (.Taken ready.scratch, next) ∧
      Transition w k cfg spec (.input (.record (bytes visible))) .silent
        ⟨TlsEngine.erase spec.connection, effects description⟩ ∧
      Control.Related octets rest (CloseReceive.effect view) cfg next
        ⟨TlsEngine.erase spec.connection, effects description⟩ := by
  have live := rep.2.2.1.2
  simp only [opened] at live
  have bounded := Control.pending_bound rep
  have room : Transport.output_room rust 0#usize = ok true := by
    simpa [bounded] using Control.output_room rep 0#usize
  let updated := { session with state := { session.state with state :=
    { session.state.state with state := advanced } } }
  let afterCommit : Endpoint B A S P T N := { rust with read := .Open updated }
  obtain ⟨queue, exactQueue, failed⟩ := replace_queue (reader := reader) (writer := writer) (inst := inst)
    afterCommit description (by have six := rep.2.1; omega)
  let next : Endpoint B A S P T N := { rust with
    read := .Failed
    output := queue
    outgoing := ⟨alloc.vec.Vec.new _, 0#usize⟩ }
  have finished : TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.peer_failure reader writer inst
        afterCommit description = ok next := failed
  have committedAlert : TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_alert_or_discard
      reader writer inst afterCommit ready (.PeerFatal description) = ok (ready.scratch, next) := by
    simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_alert_or_discard,
      finished, RecordPreview.defer]
  have delivered : TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_delivery reader writer inst
      rust ready (.PeerFatal description) = ok (.Taken ready.scratch, next) := by
    dsimp only [afterCommit, updated] at committedAlert
    simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_delivery,
      Transport.live_mut, opened, RecordPreview.impl.content, committed, committedAlert]
  refine ⟨next, ?_, ?_, ?_⟩
  · simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content, previewed,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver, Transport.read_state,
      opened, RecordPreview.impl.content, peeked, classified, delivery.Delivery.slots, room, delivered]
  · have received := receive _ _ meaning
    rw [erase_delivery] at received
    have moved := TlsEngine.Step.receive _ _ (bytes visible) raw (effects description)
      live.1 live.2.1 reading decoded received
    have capacity : (effects description).length ≤ cfg.outputLimit := by
      have six := rep.2.1
      simp only [effects, List.length_cons, List.length_nil, rep.1]
      omega
    simpa [TlsEngine.erase, live.1] using
      (Transition.input _ _ spec.output _ _ moved (by simpa [TlsEngine.erase, live.1] using capacity))
  · refine ⟨rep.1, rep.2.1, ⟨rep.2.2.1.1, rfl⟩, terminal description, exactQueue, ?_, ?_⟩
    · simp [terminal, effects, TransportProofs.effect, Control.output, CloseReceive.effect, byte]
    · exact TransportProofs.cursor_starts _

#print axioms receive_peer_fatal_step

end TlsRust.PeerAlert
