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

private def canceled (c : State) : State := { c with readCanceled := true }

/-- After a peer cancellation, an authenticated application record that
passes the record-layer checks (no partly received handshake message;
decision 10, RFC 8446 sections 5.1 and 6.1) consumes its selected read
nonce without appending an effect. Its spec step is enabled at every FIFO
occupancy, including a full FIFO. -/
theorem receive_canceled_application_step (w : Codec) (k : Crypto)
    (rep : Control.Related octets rest (CloseReceive.effect view) cfg rust spec)
    (session : Session (Connection B (Write A (Read A (Receive S)))) P T)
    (opened : rust.read = .Open session) (reading : ReadsRecords cfg spec.connection)
    (wire : Piece B) (visible : Slice U8) (ready : ReadyRecord B)
    (staged : TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery inst reader writer rust wire =
      ok (.Ready ready, rust)) (payload : Slice U8) (peeked : ready.payload reader = ok payload)
    (kind : ready.content.kind = 23#u8)
    (raw : Tls.TLSPlaintext) (decoded : TlsEngine.decodeRecord (bytes visible) = .ok raw)
    (rustCanceled : session.state.state.state.state.read_canceled = true)
    (specCanceled : (deliveryState cfg spec.connection ready.content.opened_with).readCanceled = true)
    (noFragment : spec.connection.incomingFragment = [])
    (fragment : (alloc.vec.Vec.deref session.state.state.state.state.receiver.fragments.buffer).val = [])
    (receive : ∀ d out, Deliver w k cfg (deliveryState cfg spec.connection ready.content.opened_with)
      23 (bytes payload) d out → ReceiveRecord w k cfg spec.connection raw d out)
    (advanced : Read A (Receive S))
    (committed : ReadAReceive.commit inst session.state.state.state ready.content.opened_with = ok advanced)
    (retained : rest session.state.state session.tickets spec.connection →
      rest { session.state.state with state := advanced } session.tickets
        (deliveryState cfg spec.connection ready.content.opened_with)) :
    let target : TlsEngine.Endpoint := ⟨deliveryState cfg spec.connection ready.content.opened_with, spec.output⟩
    ∃ next,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content reader writer inst
        rust wire = ok (.Taken, next) ∧
      Transition w k cfg spec (.input (.record (bytes visible))) .silent target ∧
      Control.Related octets rest (CloseReceive.effect view) cfg next target := by
  dsimp only
  have live := rep.2.2.1.2
  simp only [opened] at live
  let prepared := deliveryState cfg spec.connection ready.content.opened_with
  obtain ⟨_, _, _, directions⟩ := CloseReceive.prepared_read_state cfg spec.connection ready.content.opened_with
  change prepared = _ at directions
  have active : prepared.failed = false := by simpa only [directions] using live.1
  have bounded := Control.pending_bound rep
  have room : Transport.output_room rust 0#usize = ok true := by
    simpa [bounded] using Control.output_room rep 0#usize
  have classified : Receive.classify session.state.state.state.state session.state.progress
      ready.content.opened_with ready.content.kind payload = ok .Discard := by
    rw [kind]
    simp [Receive.classify, rustCanceled, Receive.classify_canceled, handshake.Receiver.pending,
      handshake.Reassembly.pending, core.slice.Slice.is_empty, Slice.length, fragment]
  have shaped : TlsEngine.Good (TlsEngine.shapeChecks prepared 23 (bytes payload)) := by
    have emptyFragment : prepared.incomingFragment = [] := by simpa only [directions] using noFragment
    simp [TlsEngine.Good, emptyFragment]
  let updated := { session with state := { session.state with state := { session.state.state with state := advanced } } }
  let next := { rust with read := .Open updated }
  have finished : TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_delivery reader writer inst
      rust ready .Discard = ok (.Taken, next) := by
    simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_delivery,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_alert_or_discard,
      Transport.live_mut, ReadyRecord.impl.content, opened, committed, next, updated]
  refine ⟨next, ?_, ?_, ?_⟩
  · simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content, staged,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver_with_room, Transport.read_state,
      opened, ReadyRecord.impl.content, peeked, classified, delivery.Delivery.slots, room, finished]
  · have taken := TlsEngine.Step.receive spec.connection prepared (bytes visible) raw [] live.1 live.2.1 reading decoded
      (receive _ _ (.canceledData _ _ _ specCanceled (by decide) shaped))
    simpa [TlsEngine.queueAfter, active] using
      (Transition.input _ _ spec.output _ _ taken (by simpa [TlsEngine.queueAfter, active] using bounded))
  · change Control.Related octets rest (CloseReceive.effect view) cfg next ⟨prepared, spec.output⟩
    obtain ⟨capacity, enough, ⟨clock, _⟩, items, pending, order, cursor⟩ := rep
    obtain ⟨side, first, client, server, closed, owed, exports, component⟩ := live.2.2
    refine ⟨capacity, enough, ⟨?_, ?_⟩, items, pending, order, ?_⟩
    · simpa only [next, directions] using clock
    · refine ⟨active, ?_, side, ?_, ?_, ?_, ?_, ?_, ?_, retained component⟩
      · simpa only [directions] using live.2.1
      · simpa only [directions] using first
      · simpa only [directions] using client
      · simpa only [directions] using server
      · simpa only [directions] using closed
      · simpa only [directions, Control.HelloOwed] using owed
      · simpa only [directions, Control.ExportKeys] using exports
    · simpa only [next, directions] using cursor

private theorem good_cancel (w : Codec) (cfg : Config) (c : State) (level : UInt8)
    (noFragment : c.incomingFragment = []) :
    TlsEngine.Good (TlsEngine.contentChecks w cfg c 21 [level, 90]) := by
  simp [TlsEngine.Good, TlsEngine.contentChecks, noFragment, TlsEngine.decodeAlert]

private theorem cancel_delivery_exact (w : Codec) (k : Crypto) (cfg : Config)
    (c d : State) (level : UInt8) (out : List TlsEngine.Effect) (noFragment : c.incomingFragment = [])
    (delivery : Deliver w k cfg c 21 [level, 90] d out) :
    d = canceled c ∧ out = [.peerAlert 90] := by
  cases delivery with
  | canceled => exact ⟨rfl, rfl⟩
  | canceledData _ _ _ nonAlert => exact (nonAlert rfl).elim
  | canceledRejected _ _ _ _ _ _ nonAlert => exact (nonAlert rfl).elim
  | closure _ a _ parsed close =>
    have alert : a = ⟨level, 90⟩ := by simpa [TlsEngine.decodeAlert] using parsed.symm
    subst a
    exact ((by decide : (90 : UInt8) ≠ 0) close).elim
  | fatal _ a _ parsed _ notCancel =>
    have alert : a = ⟨level, 90⟩ := by simpa [TlsEngine.decodeAlert] using parsed.symm
    subst a
    exact (notCancel rfl).elim
  | rejected _ _ _ _ _ _ bad _ =>
    rw [(TlsEngine.fault_eq_none _).mpr (good_cancel w cfg c level noFragment)] at bad
    contradiction

private theorem cancel_full (w : Codec) (k : Crypto) (cfg : Config) (spec : TlsEngine.Endpoint)
    (wire : Tls.Bytes) (raw : Tls.TLSPlaintext) (level : UInt8) (prepared : State)
    (decoded : TlsEngine.decodeRecord wire = .ok raw)
    (receive : ∀ d out, ReceiveRecord w k cfg spec.connection raw d out →
      Deliver w k cfg prepared 21 [level, 90] d out)
    (noFragment : prepared.incomingFragment = []) (stillActive : prepared.failed = false)
    (active : spec.connection.failed = false) (open_ : spec.connection.readClosed = false)
    (full : ¬ spec.output.length + 1 ≤ cfg.outputLimit) :
    ∀ target, ¬ Transition w k cfg spec (.input (.record wire)) .silent target := by
  intro target step
  cases step with
  | input _ _ _ _ _ moved capacity =>
    cases moved with
    | ignored _ inactive => simp_all
    | malformedRecord _ _ _ _ _ _ _ failure _ => rw [decoded] at failure; contradiction
    | receive _ _ parsed _ _ _ _ exactFrame taken =>
      cases Except.ok.inj (exactFrame.symm.trans decoded)
      obtain ⟨rfl, rfl⟩ := cancel_delivery_exact w k cfg prepared _ level _ noFragment (receive _ _ taken)
      exact full (by simpa [TlsEngine.queueAfter, canceled, stillActive] using capacity)

/-- A staged user_canceled alert takes one output slot. It advances the
selected read direction, suppresses later data delivery, and keeps both
halves open as they were. With a full FIFO, the public receive call returns
the original ciphertext and state, and the spec has no transition. -/
theorem receive_peer_cancel_step (w : Codec) (k : Crypto)
    (rep : Control.Related octets rest (CloseReceive.effect view) cfg rust spec)
    (session : Session (Connection B (Write A (Read A (Receive S)))) P T)
    (opened : rust.read = .Open session) (reading : ReadsRecords cfg spec.connection)
    (wire : Piece B) (visible : Slice U8) (ready : ReadyRecord B)
    (staged : TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery inst reader writer rust wire =
      ok (.Ready ready, rust))
    (restored : ¬ spec.output.length + 1 ≤ cfg.outputLimit →
      TransportSessionConnectionBWriteAReadPTOutputN.restore (Receive S) P (Received B) T N
        inst reader writer ready.wire ready.saved = ok wire)
    (raw : Tls.TLSPlaintext) (level : U8) (payload : Slice U8)
    (decoded : TlsEngine.decodeRecord (bytes visible) = .ok raw)
    (peeked : ready.payload reader = ok payload) (shape : payload.val = [level, 90#u8])
    (kind : ready.content.kind = 21#u8)
    (receive : ∀ d out, ReceiveRecord w k cfg spec.connection raw d out ↔
      Deliver w k cfg (deliveryState cfg spec.connection ready.content.opened_with) 21 [byte level, 90] d out)
    (advanced : Read A (Receive S))
    (committed : ReadAReceive.commit inst session.state.state.state ready.content.opened_with = ok advanced)
    (noFragment : spec.connection.incomingFragment = [])
    (fragment : (alloc.vec.Vec.deref session.state.state.state.state.receiver.fragments.buffer).val = [])
    (retained : rest session.state.state session.tickets spec.connection →
      rest { session.state.state with state := { advanced with state := { advanced.state with read_canceled := true } } }
        session.tickets (canceled (deliveryState cfg spec.connection ready.content.opened_with))) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content reader writer inst
        rust wire = ok (result, next) ∧
      match result with
      | .Taken => ∃ target,
          Transition w k cfg spec (.input (.record (bytes visible))) .silent target ∧
          Control.Related octets rest (CloseReceive.effect view) cfg next target
      | .Blocked returned => returned = wire ∧ next = rust ∧
          ∀ target, ¬ Transition w k cfg spec (.input (.record (bytes visible))) .silent target
      | .Handshake _ => False := by
  have live := rep.2.2.1.2
  simp only [opened] at live
  let c := deliveryState cfg spec.connection ready.content.opened_with
  obtain ⟨_, _, _, readFields⟩ := CloseReceive.prepared_read_state cfg spec.connection ready.content.opened_with
  change c = _ at readFields
  have stillActive : c.failed = false := by simpa only [readFields] using live.1
  have emptyFragment : c.incomingFragment = [] := by simpa only [readFields] using noFragment
  have classified := Delivery.classify_cancel session.state.state.state.state session.state.progress
    ready.content.opened_with payload level shape fragment
  rw [← kind] at classified
  have queueRoom := Control.output_room rep 1#usize
  by_cases fits : spec.output.length + 1 ≤ cfg.outputLimit
  · obtain ⟨capacity, enough, ⟨clock, _⟩, items, pending, listed, cursor⟩ := rep
    have room : items.length < N.val := by
      rw [capacity, listed, List.length_map] at fits
      omega
    obtain ⟨next, ran, stays, now, outgoing, held⟩ := Delivery.deliver_cancel (reader := reader) (writer := writer)
      ready session opened payload peeked classified advanced committed items pending room (by simpa [fits] using queueRoom)
    refine ⟨.Taken, next, ?_, ⟨canceled c, spec.output ++ [.peerAlert 90]⟩, ?_, ?_⟩
    · simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content, staged, ran]
    · have delivery : Deliver w k cfg c 21 [byte level, 90] (canceled c) [.peerAlert 90] :=
        .canceled _ _ ⟨byte level, 90⟩ (good_cancel w cfg _ _ emptyFragment) rfl rfl
      have step := TlsEngine.Step.receive spec.connection _ (bytes visible) raw _ live.1 live.2.1 reading
        decoded ((receive _ _).mpr delivery)
      simpa [TlsEngine.queueAfter, canceled, stillActive] using
        (Transition.input _ _ spec.output _ _ step
          (by simpa [TlsEngine.queueAfter, canceled, stillActive] using fits))
    · refine ⟨capacity, enough, ⟨by simpa only [canceled, now, readFields] using clock, ?_⟩, _, held, ?_, ?_⟩
      · rw [stays]
        obtain ⟨side, first, client, server, writeClosed, owed, exports, more⟩ := live.2.2
        refine ⟨stillActive, by simpa only [canceled, readFields] using live.2.1,
          side, ?_, ?_, ?_, ?_, ?_, ?_, retained more⟩
        · simpa only [canceled, readFields] using first
        · simpa only [canceled, readFields] using client
        · simpa only [canceled, readFields] using server
        · simpa only [canceled, readFields] using writeClosed
        · simpa only [canceled, readFields, Control.HelloOwed] using owed
        · simpa only [canceled, readFields, Control.ExportKeys] using exports
      · simp [listed, TransportProofs.effect, Control.output, CloseReceive.effect, byte]
      · simpa only [canceled, readFields, outgoing] using cursor
  · have ran := Delivery.receive_content_defers (writer := writer) wire ready staged (restored fits) session opened
      payload peeked .Cancel classified 1#usize rfl (by decide) (by simpa [fits] using queueRoom)
    exact ⟨.Blocked wire, rust, ran, rfl, rfl,
      cancel_full w k cfg spec _ raw (byte level) c decoded (fun d out => (receive d out).mp)
        emptyFragment stillActive live.1 live.2.1 fits⟩

/-- A staged fatal peer alert always takes the record step. The public
receive call replaces the old FIFO with the four specified effects and
erases both directions. Authentication and key commitment refer to the
same preview and the same endpoint. -/
theorem receive_peer_fatal_step (w : Codec) (k : Crypto)
    (rep : Control.Related octets rest (CloseReceive.effect view) cfg rust spec)
    (session : Session (Connection B (Write A (Read A (Receive S)))) P T)
    (opened : rust.read = .Open session) (reading : ReadsRecords cfg spec.connection)
    (wire : Piece B) (visible : Slice U8) (ready : ReadyRecord B)
    (staged : TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery inst reader writer rust wire =
      ok (.Ready ready, rust)) (payload : Slice U8) (peeked : ready.payload reader = ok payload)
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
        rust wire = ok (.Taken, next) ∧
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
      reader writer inst afterCommit (.PeerFatal description) = ok next := by
    simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_alert_or_discard,
      finished]
  have delivered : TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_delivery reader writer inst
      rust ready (.PeerFatal description) = ok (.Taken, next) := by
    dsimp only [afterCommit, updated] at committedAlert
    simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_delivery,
      Transport.live_mut, opened, ReadyRecord.impl.content, committed, committedAlert]
  refine ⟨next, ?_, ?_, ?_⟩
  · simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content, staged,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver_with_room, Transport.read_state,
      opened, ReadyRecord.impl.content, peeked, classified, delivery.Delivery.slots, room, delivered]
  · have received := receive _ _ meaning
    rw [erase_delivery] at received
    have moved := TlsEngine.Step.receive _ _ (bytes visible) raw (effects description)
      live.1 live.2.1 reading decoded received
    have capacity : (effects description).length ≤ cfg.outputLimit := by
      have six := rep.2.1
      simp only [effects, List.length_cons, List.length_nil, rep.1]
      omega
    simpa [TlsEngine.queueAfter, TlsEngine.erase, effects, TlsEngine.Effect.isWire, live.1] using
      (Transition.input _ _ spec.output _ _ moved (by
        simpa [TlsEngine.queueAfter, TlsEngine.erase, effects, TlsEngine.Effect.isWire, live.1] using capacity))
  · refine ⟨rep.1, rep.2.1, ⟨rep.2.2.1.1, rfl⟩, terminal description, exactQueue, ?_, ?_⟩
    · simp [terminal, effects, TransportProofs.effect, Control.output, CloseReceive.effect, byte]
    · exact TransportProofs.cursor_starts _

#print axioms receive_peer_fatal_step
#print axioms receive_peer_cancel_step
#print axioms receive_canceled_application_step

end TlsRust.PeerAlert
