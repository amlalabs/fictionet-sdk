import TlsRustRecord
import TlsRustTransport

open Aeneas Aeneas.Std Result
open fictionet_engine_tls control transport
open TableProofs (ok_of_spec)

namespace TlsRust.Control

variable {B S P E : Type} {T N : Usize}

def Side.spec : control.Side → TlsEngine.Side
  | .Client => .client
  | .Server => .server

private def encodedHello (ch : Tls.ClientHello) : Tls.Bytes :=
  Tls.handshakeG.enc ⟨1, (Tls.Body.clientHello ch).enc⟩

def exportHash : exporter.Hash → Tls.HashAlg
  | .Sha256 => .sha256
  | .Sha384 => .sha384

def digestSlice : exporter.Digest → Slice U8
  | .Sha256 v => v.to_slice
  | .Sha384 v => v.to_slice

/-- The hash a digest is an output of (`Digest::hash`). -/
def digestHash : exporter.Digest → exporter.Hash
  | .Sha256 _ => .Sha256
  | .Sha384 _ => .Sha384

/-- An exporter slot holds the spec's secret, and the secret's hash is the
hash of its digest, so a slot cannot pair a secret with another hash (review
2107 item 5). An empty slot is the spec's empty secret (decision 14: no
exporter before its secret is installed, RFC 8446 section 7.5). -/
def ExportSlot (slot : Option exporter.Digest) (hash : Tls.HashAlg) (secret : Tls.Bytes) : Prop :=
  match slot with
  | none => secret = []
  | some d => exportHash (digestHash d) = hash ∧ bytes (digestSlice d) = secret

def ExportKeys (keys : exporter.Exporters) (state : TlsEngine.State) : Prop :=
  ExportSlot keys.normal state.hash state.exporterMaster ∧
  ExportSlot keys.early state.earlyHash state.earlyExporterMaster

def vecBytes (v : alloc.vec.Vec U8) : Tls.Bytes := v.val.map byte

/-- `Progress.hello_reply` is `Owed` exactly while a server holds a
ClientHello and has not sent its EncryptedExtensions or HelloRetryRequest
(decision 18; RFC 8446 section 4.2.10). -/
def HelloOwed (cfg : TlsEngine.Config) (reply : control.HelloReply) (state : TlsEngine.State) :
    Prop :=
  reply = .Owed ↔
    cfg.side = .server ∧ (state.phase = .answerHello ∨ state.phase = .encryptedExtensions)

def alertBytes : record.AlertRecord → Tls.Bytes
  | .Plaintext v => v.val.map byte
  | .Protected v => vecBytes v

def Live (octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes)
    (rest : S → tickets.Tickets P T → TlsEngine.State → Prop) (cfg : TlsEngine.Config)
    (rust : Session (Connection B S) P T) (state : TlsEngine.State) : Prop :=
  Side.spec rust.state.progress.side = cfg.side ∧
  rust.state.progress.first_hello.map octets = state.firstHello.map encodedHello ∧
  rust.state.progress.client_finished = state.clientFinished ∧
  rust.state.progress.server_finished = state.serverFinished ∧
  rust.state.progress.write_closed = state.writeClosed ∧
  HelloOwed cfg rust.state.progress.hello_reply state ∧
  ExportKeys rust.state.exporters state ∧
  rest rust.state.state rust.tickets state

/-- The application's own effects are notifications, never records on the
wire: only the endpoint seals (RFC 8446 section 5.3). -/
def Notifies (other : E → TlsEngine.Effect) : Prop :=
  ∀ e, (other e).isWire = false

def output (other : E → TlsEngine.Effect) : Output E → TlsEngine.Effect
  | .ChangeCipherSpec => .wire (CCS_RECORD.val.map byte)
  | .Exported bytes early => .exported (vecBytes bytes) early
  | .Alert alert => .wire (alertBytes alert)
  | .Record record => .wire ((vecBytes record.buffer.bytes).take record.wire_bytes.val)
  | .Log code => .log (byte code)
  | .Protocol e => other e

theorem output_sealed (notifies : Notifies other) (item : Output E) :
    Output.Insts.Fictionet_engine_tlsTransportSealed.is_record item =
      ok (output other item).isWire := by
  cases item <;> try rfl
  exact congrArg Result.ok (notifies _).symm

def Related (octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes)
    (rest : S → tickets.Tickets P T → TlsEngine.State → Prop) (other : E → TlsEngine.Effect)
    (cfg : TlsEngine.Config) (rust : Transport (Session (Connection B S) P T) (Output E) N)
    (spec : TlsEngine.Endpoint) : Prop :=
  TransportProofs.Represents (Live octets rest cfg) (output other) cfg rust spec

variable {octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes}
  {rest : S → tickets.Tickets P T → TlsEngine.State → Prop} {other : E → TlsEngine.Effect}
  {cfg : TlsEngine.Config} {spec : TlsEngine.Endpoint}
  {rust : Transport (Session (Connection B S) P T) (Output E) N}

/-- A returned false keeps the complete Rust state unchanged and means
that the specification has no transition for this input. -/
def InputResult {R : Type} (rel : R → TlsEngine.Endpoint → Prop)
    (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (rust : R) (spec : TlsEngine.Endpoint) (input : TlsEngine.Input)
    (run : Result (Bool × R)) : Prop :=
  (∃ next target, run = ok (true, next) ∧
    TlsEngine.Transition w k cfg spec (.input input) .silent target ∧ rel next target) ∨
  (run = ok (false, rust) ∧
    ∀ target, ¬ TlsEngine.Transition w k cfg spec (.input input) .silent target)

private abbrev CcsAllowed (cfg : TlsEngine.Config) (c : TlsEngine.State) : Prop :=
  c.failed = false ∧ c.writeClosed = false ∧
    c.firstHello.isSome = true ∧ TlsEngine.localFinished cfg c = false

private theorem local_finished (cfg : TlsEngine.Config) (state : TlsEngine.State)
    (p : Progress B) (side : Side.spec p.side = cfg.side)
    (client : p.client_finished = state.clientFinished)
    (server : p.server_finished = state.serverFinished) :
    Progress.local_finished p = ok (TlsEngine.localFinished cfg state) := by
  cases h : p.side <;>
    simp only [h, Side.spec] at side <;>
    simp [Progress.local_finished, TlsEngine.localFinished, h, ← side, client, server]

private theorem live_ccs (cfg : TlsEngine.Config)
    (rust : Session (Connection B S) P T) (state : TlsEngine.State)
    (rep : Live octets rest cfg rust state) (running : state.failed = false) :
    Progress.ccs_allowed rust.state.progress = ok (decide (CcsAllowed cfg state)) := by
  obtain ⟨side, first, client, server, closed, _⟩ := rep
  have hasHello : rust.state.progress.first_hello.isSome = state.firstHello.isSome := by
    simpa using congrArg Option.isSome first
  simp [Progress.ccs_allowed, local_finished cfg state _ side client server, hasHello, closed,
    CcsAllowed, running]
  cases state.writeClosed <;> cases state.firstHello.isSome <;> rfl

private theorem ccs_allowed (rep : Related octets rest other cfg rust spec) :
    TransportSessionConnectionPTOutputN.ccs_allowed rust =
      ok (decide (CcsAllowed cfg spec.connection)) := by
  have read := rep.2.2.1.2
  cases h : rust.read with
  | Open s =>
    simp only [h] at read
    simpa [TransportSessionConnectionPTOutputN.ccs_allowed, Transport.read_state, h] using
      live_ccs cfg s spec.connection read.2.2 read.1
  | Closed s =>
    simp only [h] at read
    simpa [TransportSessionConnectionPTOutputN.ccs_allowed, Transport.read_state, h] using
      live_ccs cfg s spec.connection read.2.2 read.1
  | Failed =>
    simp only [h] at read
    have failed : spec.connection.failed = true := congrArg TlsEngine.State.failed read
    simp [TransportSessionConnectionPTOutputN.ccs_allowed, Transport.read_state, h, CcsAllowed, failed]

theorem ccs_wire (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) :
    CCS_RECORD.val.map byte = w.recordBytes ⟨20, 0x0303, [1]⟩ := by
  rw [services.recordBytes]
  decide +kernel

section TransportQueue

variable {R F : Type} {tr : Transport R F N}

private theorem running (rep : TransportProofs.ReadRep live tr.now_ms tr.read state)
    (active : state.failed = false) : Transport.failed tr = ok false := by
  have held := rep.2
  cases h : tr.read with
  | Open _ => simp [Transport.failed, h]
  | Closed _ => simp [Transport.failed, h]
  | Failed =>
    simp only [h] at held
    have := congrArg TlsEngine.State.failed held
    simp [TlsEngine.erase, active] at this

theorem pending_bound (rep : TransportProofs.Represents live view cfg tr spec) :
    spec.output.length ≤ cfg.outputLimit := by
  obtain ⟨items, held, listed, _⟩ := rep.2.2.2
  rw [rep.1, listed, List.length_map]
  exact held.2.1

/-- Exact queue room for appending a known number of effects. -/
theorem output_room (rep : TransportProofs.Represents live view cfg tr spec) (count : Usize) :
    Transport.output_room tr count = ok (decide (spec.output.length + count.val ≤ cfg.outputLimit)) := by
  obtain ⟨items, held, listed, _⟩ := rep.2.2.2
  have len := held.1
  have bound : tr.output.len.val ≤ N.val := held.1.trans_le held.2.1
  obtain ⟨free, sub, freeVal⟩ :=
    ok_of_spec (Usize.sub_spec (x := N) (y := tr.output.len) bound)
  rw [rep.1, listed, List.length_map]
  simp only [Transport.output_room, fictionet_core.queue.Queue.impl.len, bind_ok, sub]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, UScalar.le_equiv]
  omega

theorem emit (rep : TransportProofs.Represents live view cfg tr spec)
    (active : spec.connection.failed = false) (item : F) :
    (spec.output.length < cfg.outputLimit →
      ∃ next, Transport.emit tr item = ok (.Ok (), next) ∧
        TransportProofs.Represents live view cfg next
          ⟨spec.connection, spec.output ++ [TransportProofs.effect view (.Protocol item)]⟩) ∧
    (cfg.outputLimit ≤ spec.output.length → Transport.emit tr item = ok (.Err item, tr)) := by
  have online := running rep.2.2.1 active
  obtain ⟨cap, space, read, items, held, listed, outgoing⟩ := rep
  have size : tr.output.len.val = spec.output.length := by simpa [listed] using held.1
  refine ⟨?_, ?_⟩
  · intro room
    have below : tr.output.len.val < N.val := by omega
    obtain ⟨r, q, run, good | full⟩ :=
      QueueProofs.push_spec _ _ held (transport.Effect.Protocol item)
    · obtain ⟨_, rfl, tail⟩ := good
      refine ⟨{ tr with output := q }, ?_, cap, space, read, items ++ [.Protocol item], tail, ?_, outgoing⟩
      · simp [Transport.emit, online, fictionet_core.queue.Queue.impl.len, below, run]
      · simp [listed]
    · rw [listed, List.length_map] at room
      omega
  · intro full
    have atLimit : ¬ tr.output.len.val < N.val := by omega
    simp [Transport.emit, online, fictionet_core.queue.Queue.impl.len, atLimit]

end TransportQueue

/-- The CCS input takes exactly one slot in the appendix D.4 window. It
changes neither keys nor transcript, including when the read half is closed. -/
theorem change_cipher_spec_step (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (rep : Related octets rest other cfg rust spec) :
    InputResult (Related octets rest other cfg) w k cfg rust spec .changeCipherSpec
      (TransportSessionConnectionPTOutputN.change_cipher_spec rust) := by
  have guard := ccs_allowed rep
  obtain ⟨_, _, _, cursor⟩ := rep.2.2.2
  have empty := TransportProofs.cursor_empty cursor
  have wire := ccs_wire w k services
  rcases spec with ⟨c, pending⟩
  by_cases noOutgoing : c.outgoing = []
  swap
  · refine Or.inr ⟨by simp [TransportSessionConnectionPTOutputN.change_cipher_spec, empty, noOutgoing], ?_⟩
    intro target step
    cases step with
    | input _ _ _ _ _ moved _ => cases moved with
      | ccs _ _ _ outgoing => exact noOutgoing outgoing
  by_cases allowed : CcsAllowed cfg c
  · have safe := emit rep allowed.1 (Output.ChangeCipherSpec : Output E)
    by_cases room : pending.length < cfg.outputLimit
    · obtain ⟨next, ran, related⟩ := safe.1 room
      refine Or.inl ⟨next, ⟨c, pending ++ [.wire (w.recordBytes ⟨20, 0x0303, [1]⟩)]⟩, ?_, ?_, ?_⟩
      · simp [TransportSessionConnectionPTOutputN.change_cipher_spec, empty, noOutgoing, guard, allowed, ran,
          core.result.Result.is_ok]
      · simpa [TlsEngine.queueAfter, allowed.1] using
          (TlsEngine.Transition.input c c pending _ .changeCipherSpec
            (.ccs c allowed.1 allowed.2.1 allowed.2.2 noOutgoing)
            (by simp [TlsEngine.queueAfter, allowed.1]; omega) :
            TlsEngine.Transition w k cfg ⟨c, pending⟩ (.input .changeCipherSpec) .silent _)
      · simpa [Related, TransportProofs.effect, output, wire] using related
    · have ran := safe.2 (Nat.le_of_not_lt room)
      refine Or.inr ⟨?_, ?_⟩
      · simp [TransportSessionConnectionPTOutputN.change_cipher_spec, empty, noOutgoing, guard, allowed, ran,
          core.result.Result.is_ok]
      · intro target step
        cases step with
        | input c d pending effects value move fits =>
          cases move with
          | ccs active _ _ _ => simp [TlsEngine.queueAfter, active] at fits; omega
  · refine Or.inr ⟨?_, ?_⟩
    · simp [TransportSessionConnectionPTOutputN.change_cipher_spec, empty, noOutgoing, guard, allowed]
    · intro target step
      cases step with
      | input c d pending effects value move fits =>
        cases move with
        | ccs active open_ window _ => exact allowed ⟨active, open_, window⟩

private instance (cfg : TlsEngine.Config) (c : TlsEngine.State) :
    Decidable (TlsEngine.OwesFlight cfg c) := by
  unfold TlsEngine.OwesFlight
  infer_instance

private instance (cfg : TlsEngine.Config) (c : TlsEngine.State) :
    Decidable (TlsEngine.ReadsRecords cfg c) := by
  unfold TlsEngine.ReadsRecords
  infer_instance

/-- `Progress::owes_flight` decides `OwesFlight` (decisions 18 and 19). -/
theorem live_owes (cfg : TlsEngine.Config) (state : TlsEngine.State)
    (p : Progress B) (side : Side.spec p.side = cfg.side)
    (client : p.client_finished = state.clientFinished)
    (server : p.server_finished = state.serverFinished)
    (closed : p.write_closed = state.writeClosed)
    (reply : HelloOwed cfg p.hello_reply state) :
    Progress.owes_flight p = ok (decide (TlsEngine.OwesFlight cfg state)) := by
  unfold HelloOwed at reply
  cases hs : p.side <;> simp only [hs, Side.spec] at side <;>
    cases hr : p.hello_reply <;> simp only [hr] at reply <;>
    cases hw : p.write_closed <;>
    simp_all [Progress.owes_flight, TlsEngine.OwesFlight]
  simp_all [← side]

private theorem record_blocked (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (c : TlsEngine.State) (pending : List TlsEngine.Effect) (bytes : Tls.Bytes)
    (running : c.failed = false) (open_ : c.readClosed = false)
    (blocked : ¬ TlsEngine.ReadsRecords cfg c) :
    ∀ target, ¬ TlsEngine.Transition w k cfg ⟨c, pending⟩ (.input (.record bytes)) .silent target := by
  intro target step
  cases step with
  | input c d pending effects value move fits =>
    cases move with
    | receive _ _ _ _ _ _ reads _ _ => exact blocked reads
    | malformedRecord _ _ _ _ _ _ reads _ _ => exact blocked reads
    | ignored _ dead => simp [running, open_] at dead

/-- Ignored records take the unchanged spec step. A client blocked on its
own Finished returns the same buffer owner, and has no enabled record
transition. An admitted record still has to run the record processor. -/
theorem admit_record (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (rep : Related octets rest other cfg rust spec) (wire : fictionet_core.piece.Piece B)
    (bytes : Tls.Bytes) :
    ∃ admitted, TransportSessionConnectionPTOutputN.admit_record rust wire = ok admitted ∧
    match admitted with
    | .Ignored =>
      TlsEngine.Transition w k cfg spec (.input (.record bytes)) .silent spec
    | .Blocked returned =>
      returned = wire ∧
        ∀ target, ¬ TlsEngine.Transition w k cfg spec (.input (.record bytes)) .silent target
    | .Read returned =>
      returned = wire ∧ spec.connection.failed = false ∧ spec.connection.readClosed = false ∧
        TlsEngine.ReadsRecords cfg spec.connection
    := by
  have within := pending_bound rep
  have read := rep.2.2.1.2
  rcases spec with ⟨c, pending⟩
  have ignored (dead : c.failed = true ∨ c.readClosed = true) :
      TlsEngine.Transition w k cfg ⟨c, pending⟩ (.input (.record bytes)) .silent ⟨c, pending⟩ := by
    have same : TlsEngine.queueAfter c c pending [] = pending := by
      cases c.failed <;> simp [TlsEngine.queueAfter]
    simpa only [same] using (TlsEngine.Transition.input c c pending [] (.record bytes)
      (.ignored c bytes dead) (by rw [same]; exact within) :
      TlsEngine.Transition w k cfg ⟨c, pending⟩ (.input (.record bytes)) .silent _)
  cases h : rust.read with
  | Open s =>
    simp only [h] at read
    obtain ⟨running, open_, side, _, client, server, closed, reply, _⟩ := read
    have gate := live_owes cfg c s.state.progress side client server closed reply
    obtain ⟨_, _, _, cursor⟩ := rep.2.2.2
    have empty := TransportProofs.cursor_empty cursor
    by_cases reads : TlsEngine.ReadsRecords cfg c
    · exact ⟨.Read wire,
        by simpa [TransportSessionConnectionPTOutputN.admit_record, Transport.read_state, h,
          gate, empty, TlsEngine.ReadsRecords] using reads,
        rfl, running, open_, reads⟩
    · exact ⟨.Blocked wire,
        by simpa [TransportSessionConnectionPTOutputN.admit_record, Transport.read_state, h,
          gate, empty, TlsEngine.ReadsRecords] using reads,
        rfl, record_blocked w k c pending bytes running open_ reads⟩
  | Closed s =>
    simp only [h] at read
    exact ⟨.Ignored, by simp [TransportSessionConnectionPTOutputN.admit_record, Transport.read_state, h],
      ignored (Or.inr read.2.1)⟩
  | Failed =>
    simp only [h] at read
    have failed : c.failed = true := congrArg TlsEngine.State.failed read
    exact ⟨.Ignored, by simp [TransportSessionConnectionPTOutputN.admit_record, Transport.read_state, h],
      ignored (Or.inl failed)⟩

/-- Admission and outer framing use the same owned input. A blocked or
ignored record never reaches the decoder. A complete record retains its
owner and reports the exact raw header. -/
theorem frame_record_agrees (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (rep : Related octets rest other cfg rust spec)
    (buffer : core.convert.AsRef B (Slice U8)) (wire : fictionet_core.piece.Piece B)
    (visible : Slice U8)
    (view : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer wire = ok visible) :
    ∃ framed, TransportSessionConnectionPTOutputN.frame_record buffer rust wire = ok framed ∧
    match framed with
    | .Ignored => TlsEngine.Transition w k cfg spec (.input (.record (bytes visible))) .silent spec
    | .Blocked returned => returned = wire ∧ ∀ target,
        ¬ TlsEngine.Transition w k cfg spec (.input (.record (bytes visible))) .silent target
    | .Malformed alert returned => returned = wire ∧
        spec.connection.failed = false ∧ spec.connection.readClosed = false ∧
        TlsEngine.ReadsRecords cfg spec.connection ∧ TlsEngine.decodeRecord (bytes visible) = .error (byte alert)
    | .Complete header returned => returned = wire ∧ spec.connection.failed = false ∧
        spec.connection.readClosed = false ∧ TlsEngine.ReadsRecords cfg spec.connection ∧
        header.length.val = (bytes visible).length - 5 ∧ TlsEngine.decodeRecord (bytes visible) =
          .ok ⟨byte header.kind, UInt16.ofNat header.version.val, (bytes visible).drop 5⟩ := by
  obtain ⟨admitted, run, correct⟩ := admit_record w k rep wire (bytes visible)
  cases admitted with
  | Ignored => exact ⟨.Ignored, by simp [TransportSessionConnectionPTOutputN.frame_record, run], correct⟩
  | Blocked returned =>
    exact ⟨.Blocked returned, by simp [TransportSessionConnectionPTOutputN.frame_record, run], correct⟩
  | Read returned =>
    obtain ⟨owner, running, readOpen, reads⟩ := correct
    subst returned
    obtain ⟨outcome, decoded, exactFrame, exactLength⟩ := ok_of_spec (decode_agrees visible)
    cases outcome with
    | Ok header =>
      exact ⟨.Complete header wire,
        by simp [TransportSessionConnectionPTOutputN.frame_record, run, view, decoded],
        rfl, running, readOpen, reads, exactLength header rfl, exactFrame.symm⟩
    | Err failure =>
      cases failure
      · exact ⟨.Malformed 22#u8 wire,
          by simp [TransportSessionConnectionPTOutputN.frame_record, run, view, decoded],
          rfl, running, readOpen, reads, exactFrame.symm⟩
      · exact ⟨.Malformed 50#u8 wire,
          by simp [TransportSessionConnectionPTOutputN.frame_record, run, view, decoded],
          rfl, running, readOpen, reads, exactFrame.symm⟩

end TlsRust.Control

#print axioms TlsRust.Control.live_owes
#print axioms TlsRust.Control.output_sealed
#print axioms TlsRust.Control.frame_record_agrees
