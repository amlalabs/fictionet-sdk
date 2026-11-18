import TlsRustExporter
import TlsTicketExample
import Timers

open Aeneas Aeneas.Std Result
open fictionet_engine_tls control transport
open TlsEngine.HandshakeExample (afterHello clientHello codec config crypto supported connected
  pskHeard pskHello pskConfig ticketCodec ticketSupported)

namespace TlsRust.Control

private abbrev Own := Slice U8
private abbrev LiveSession := Session (Connection Own Unit) Unit 4#usize
private abbrev Machine := Transport LiveSession (Output Unit) 16#usize

private def view : fictionet_core.byte_stream.octets.Octets Own → Tls.Bytes
  | .Range p => ((p.bytes.val.drop p.start.val).take (p.end.val - p.start.val)).map byte
  | .Short p => (p.octets.val.take p.len.val).map byte

private def fixtureEffect (_ : Unit) : TlsEngine.Effect := .closeWrite

private def initialExporters : exporter.Exporters := ⟨⟨.Sha256, none⟩, ⟨.Sha256, none⟩⟩

private theorem setupTickets :
    ∃ t : tickets.Tickets Unit 4#usize, tickets.Tickets.new Unit 4#usize = ok t ∧ t.len.val = 0 := by
  obtain ⟨rows, hr, _⟩ := TableProofs.new_spec Unit Unit 4#usize
  obtain ⟨deadlines, hd, _⟩ := TimersProofs.new_spec 4#usize 4#usize
  exact ⟨⟨rows, deadlines, Array.repeat 4#usize 0#usize, 0#usize⟩,
    by simp [tickets.Tickets.new, hr, hd], rfl⟩

private theorem services : TlsEngine.RecordServicesOk codec crypto :=
  supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem queueStart (sess : LiveSession) :
    ∃ m : Machine, Transport.new (Output Unit) 16#usize sess 0#u64 = ok (some m) ∧
      m.read = .Open sess ∧ m.now_ms = 0#u64 ∧ QueueProofs.Holds m.output [] := by
  obtain ⟨q, run, held⟩ := QueueProofs.new_spec (transport.Effect (Output Unit)) 16#usize
  exact ⟨⟨.Open sess, 0#u64, q⟩, by simp [Transport.new, run], rfl, rfl, held⟩

/-- Before the first ClientHello the translated entry point refuses CCS,
with the exact constructor state. -/
theorem initial_ccs_refusal_witness :
    ∃ (sess : LiveSession) (initial : Machine),
      Progress.new Own .Client = ok sess.state.progress ∧
      tickets.Tickets.new Unit 4#usize = ok sess.tickets ∧
      Transport.new (Output Unit) 16#usize sess 0#u64 = ok (some initial) ∧
      TransportSessionConnectionPTOutputN.change_cipher_spec initial = ok (false, initial) ∧
      ∀ s, ¬ TlsEngine.Transition codec crypto config (TlsEngine.initial config)
        (.input .changeCipherSpec) .silent s := by
  obtain ⟨t, ht, _⟩ := setupTickets
  let p : Progress Own := ⟨.Client, none, false, false, false⟩
  let sess : LiveSession := ⟨⟨p, initialExporters, ()⟩, t⟩
  obtain ⟨initial, made, read, clock, held⟩ := queueStart sess
  refine ⟨sess, initial, rfl, ht, made, ?_, ?_⟩
  · simp [TransportSessionConnectionPTOutputN.change_cipher_spec,
      TransportSessionConnectionPTOutputN.ccs_allowed, Transport.read_state,
      Progress.ccs_allowed, Progress.local_finished, read, sess, p]
  · intro s move
    cases move with
    | input _ _ _ _ _ step _ =>
      cases step with
      | ccs _ _ window => exact Bool.noConfusion window.1

private def holdHello (hello : Tls.ClientHello)
    (size : (TlsEngine.HandshakeExample.encode (.clientHello hello)).length ≤ 16384) :
    fictionet_core.byte_stream.octets.Octets Own :=
  let wire := Slice.from ((TlsEngine.HandshakeExample.encode (.clientHello hello)).map
    (fun x => U8.ofNat x.toNat (by have := x.toBitVec.isLt; exact Nat.le_of_lt_succ this)))
    (by rw [List.length_map]; exact size.trans (by scalar_tac))
  .Range ⟨wire, 0#usize, Slice.len wire⟩

private def heldHello : fictionet_core.byte_stream.octets.Octets Own :=
  holdHello clientHello (by decide +kernel)

private theorem hello_view : view heldHello = codec.encode (.clientHello clientHello) := by
  decide +kernel

private def ccsSlice : Slice U8 := Slice.from CCS_RECORD.val (by rw [CCS_RECORD.property]; scalar_tac)

private theorem drained_ccs {seen : TlsEngine.Observation} {target : TlsEngine.Endpoint}
    (move : TlsEngine.Transition codec crypto config
      ⟨afterHello, [.wire (CCS_RECORD.val.map byte)]⟩ .drain seen target) :
    seen = .output (some (.wire (CCS_RECORD.val.map byte))) := by
  cases move
  rfl

/-- With the spec fixture's first ClientHello retained, execute the
translated CCS entry point and FIFO drain. The resulting bytes are also
accepted by the translated raw record decoder. -/
theorem ccs_witness :
    ∃ (initial next drained : Machine) (got : Option (transport.Effect (Output Unit))),
      TransportSessionConnectionPTOutputN.change_cipher_spec initial = ok (true, next) ∧
      Transport.Insts.Fictionet_coreSourceEffect.next next = ok (got, drained) ∧
      got.map (TransportProofs.effect (output fixtureEffect)) =
        some (.wire (CCS_RECORD.val.map byte)) ∧
      TlsEngine.Transition codec crypto config ⟨afterHello, []⟩ (.input .changeCipherSpec)
        .silent ⟨afterHello, [.wire (CCS_RECORD.val.map byte)]⟩ ∧
      (record.decode ccsSlice ⦃ result => frame ccsSlice result = .ok ⟨20, 771, [1]⟩ ⦄) := by
  obtain ⟨t, _, hcache⟩ := setupTickets
  let sess : LiveSession := ⟨⟨⟨.Client, some heldHello, false, false, false⟩, initialExporters, ()⟩, t⟩
  obtain ⟨initial, _, read, clock, held⟩ := queueStart sess
  let rest : Unit → tickets.Tickets Unit 4#usize → TlsEngine.State → Prop :=
    fun _ cache c => cache.len.val = c.tickets.length
  have rep : Related view rest fixtureEffect config initial ⟨afterHello, []⟩ := by
    refine ⟨rfl, by decide, ⟨by rw [clock]; rfl, ?_⟩, [], held, rfl⟩
    rw [read]
    refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, ?_⟩
    · change some (view heldHello) = some _
      rw [hello_view]
      rfl
    · intro finished
      exact Bool.noConfusion finished
    · intro impossible
      exact (impossible rfl).elim
    · change t.len.val = afterHello.tickets.length
      rw [hcache]
      rfl
  have wire := ccs_wire codec crypto services
  have legal : TlsEngine.Transition codec crypto config ⟨afterHello, []⟩
      (.input .changeCipherSpec) .silent ⟨afterHello, [.wire (CCS_RECORD.val.map byte)]⟩ := by
    rw [wire]
    exact TlsEngine.Transition.input afterHello afterHello [] _ .changeCipherSpec
      (.ccs afterHello rfl rfl ⟨rfl, rfl⟩) (by decide)
  rcases change_cipher_spec_step codec crypto services rep with ⟨next, target, taken, step, related⟩ |
    ⟨_, noStep⟩
  · have same : target = ⟨afterHello, [.wire (CCS_RECORD.val.map byte)]⟩ := by
      cases step with
      | input _ _ _ _ _ step _ =>
        cases step with
        | ccs active _ _ => simp [active, wire]
    subst target
    obtain ⟨got, drained, _, pop, move, _⟩ := TransportProofs.drain_step
      (Live view rest config) (output fixtureEffect) codec crypto config next _ related
    have seen : got.map (TransportProofs.effect (output fixtureEffect)) =
        some (.wire (CCS_RECORD.val.map byte)) := TlsEngine.Observation.output.inj (drained_ccs move)
    refine ⟨initial, next, drained, got, taken, pop, seen, legal, ?_⟩
    apply WP.spec_mono (decode_agrees ccsSlice)
    intro parsed agrees
    refine agrees.1.trans ?_
    simp [ccsSlice, CCS_RECORD, bytes, byte, TlsEngine.decodeRecord]
  · exact (noStep _ legal).elim

private def fixtureDigest : exporter.Hash → exporter.Digest
  | .Sha256 => .Sha256 (Array.repeat 32#usize 0#u8)
  | .Sha384 => .Sha384 (Array.repeat 48#usize 0#u8)

private def fixtureHkdf : exporter.Hkdf Unit where
  hash _ h _ := ok (fixtureDigest h)
  expand_digest _ h _ _ _ := ok (fixtureDigest h)
  expand _ _ _ _ _ len := ok (alloc.vec.Vec.from (List.replicate len.val 0#u8) (by
    simp only [List.length_replicate]
    scalar_tac))

private theorem fixtureHkdf_ok (w : TlsEngine.Codec) :
    Exporter.HkdfOk fixtureHkdf () w crypto := by
  constructor
  · intro h _
    exact ⟨_, rfl, by cases h <;> rfl⟩
  · intro h _ _ _ _ _ _ _
    exact ⟨_, rfl, by cases h <;> rfl⟩
  · intro h _ _ _ len _ _ _ _ _
    exact ⟨_, rfl, by simp [vecBytes, TlsEngine.expandLabel, crypto, byte]⟩

private def label : Slice U8 := Slice.from [97#u8, 112#u8, 112#u8] (by scalar_tac)

private def heldPskHello : fictionet_core.byte_stream.octets.Octets Own :=
  holdHello pskHello (by decide +kernel)

private theorem psk_hello_view : view heldPskHello = ticketCodec.encode (.clientHello pskHello) := by
  decide +kernel

private def witnessInput (early : Bool) : TlsEngine.Input :=
  if early then .earlyExporter (bytes label) none 8 else .exporter (bytes label) none 8

private def witnessOutput (early : Bool) : TlsEngine.Effect := .exported (List.replicate 8 0) early

private theorem export_move (w : TlsEngine.Codec) (cfg : TlsEngine.Config)
    (c : TlsEngine.State) (early : Bool) (target : TlsEngine.Endpoint)
    (move : TlsEngine.Transition w crypto cfg ⟨c, []⟩ (.input (witnessInput early)) .silent target) :
    target = ⟨c, [witnessOutput early]⟩ := by
  cases early
  · change TlsEngine.Transition w crypto cfg ⟨c, []⟩
      (.input (.exporter (bytes label) none 8)) .silent target at move
    cases move with
    | input _ _ _ _ _ step _ =>
      cases step
      simp [witnessOutput, TlsEngine.exporter, TlsEngine.expandLabel, crypto]
  · change TlsEngine.Transition w crypto cfg ⟨c, []⟩
      (.input (.earlyExporter (bytes label) none 8)) .silent target at move
    cases move with
    | input _ _ _ _ _ step _ =>
      cases step
      simp [witnessOutput, TlsEngine.exporter, TlsEngine.expandLabel, crypto]

private theorem drain_export (w : TlsEngine.Codec) (cfg : TlsEngine.Config)
    (c : TlsEngine.State) (early : Bool) {o : TlsEngine.Observation} {target : TlsEngine.Endpoint}
    (move : TlsEngine.Transition w crypto cfg ⟨c, [witnessOutput early]⟩ .drain o target) :
    o = .output (some (witnessOutput early)) := by
  cases move
  rfl

private def ExportWitness (w : TlsEngine.Codec) (cfg : TlsEngine.Config)
    (c : TlsEngine.State) (early : Bool) : Prop :=
  ∃ (initial next drained : Machine) (observed : Option (transport.Effect (Output Unit))),
    exporter.TransportSessionConnectionPTOutputN.export_keying_material fixtureHkdf
      initial () early label none 8#usize = ok (true, next) ∧
    TlsEngine.Transition w crypto cfg ⟨c, []⟩ (.input (witnessInput early)) .silent
      ⟨c, [witnessOutput early]⟩ ∧
    Transport.Insts.Fictionet_coreSourceEffect.next next = ok (observed, drained) ∧
    observed.map (TransportProofs.effect (output fixtureEffect)) = some (witnessOutput early)

private theorem run_exporter (w : TlsEngine.Codec) (cfg : TlsEngine.Config)
    (supported : TlsEngine.Supported w crypto cfg) (capacity : cfg.outputLimit = 16)
    (c : TlsEngine.State) (progress : Progress Own) (keys : exporter.Exporters) (early : Bool)
    (clock : c.nowMs = 0) (active : c.failed = false) (open_ : c.readClosed = false)
    (related : ∀ t : tickets.Tickets Unit 4#usize,
      Live view (fun _ _ _ => True) cfg ⟨⟨progress, keys, ()⟩, t⟩ c)
    (legal : TlsEngine.Step w crypto cfg c (witnessInput early) c [witnessOutput early]) :
    ExportWitness w cfg c early := by
  obtain ⟨t, _, _⟩ := setupTickets
  obtain ⟨initial, _, read, time, empty⟩ := queueStart ⟨⟨progress, keys, ()⟩, t⟩
  let rest : Unit → tickets.Tickets Unit 4#usize → TlsEngine.State → Prop := fun _ _ _ => True
  have rep : Related view rest fixtureEffect cfg initial ⟨c, []⟩ := by
    refine ⟨capacity, by decide, ⟨by rw [time]; exact clock, ?_⟩, [], empty, rfl⟩
    rw [read]
    exact ⟨active, open_, related t⟩
  have services : TlsEngine.RecordServicesOk w crypto :=
    supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have specMove : TlsEngine.Transition w crypto cfg ⟨c, []⟩ (.input (witnessInput early)) .silent
        ⟨c, [witnessOutput early]⟩ := by
    simpa [active] using (TlsEngine.Transition.input c c [] _ _ legal (by simp [active, capacity]) :
      TlsEngine.Transition w crypto cfg ⟨c, []⟩ (.input (witnessInput early)) .silent _)
  have run : InputResult (Related view rest fixtureEffect cfg) w crypto cfg initial
      ⟨c, []⟩ (witnessInput early)
      (exporter.TransportSessionConnectionPTOutputN.export_keying_material fixtureHkdf
        initial () early label none 8#usize) := by
    cases early
    · exact Exporter.exporter_step (fixtureHkdf_ok w) services rep label none 8#usize
    · exact Exporter.early_exporter_step (fixtureHkdf_ok w) services rep label none 8#usize
  rcases run with ⟨next, target, took, moved, rep'⟩ | ⟨_, impossible⟩
  · have targetEq := export_move w cfg c early target moved
    subst target
    obtain ⟨value, drained, _, pop, move, _⟩ := TransportProofs.drain_step
      (Live view rest cfg) (output fixtureEffect) w crypto cfg next _ rep'
    exact ⟨initial, next, drained, value, took, moved, pop,
      TlsEngine.Observation.output.inj (drain_export w cfg c early move)⟩
  · exact (impossible _ specMove).elim

/-- The translated normal exporter and drain after the client handshake
fixture, with that fixture's hash and HKDF services. -/
theorem exporter_witness : ExportWitness codec config connected false := by
  let keys : exporter.Exporters := { initialExporters with normal := ⟨.Sha256, some (fixtureDigest .Sha256)⟩ }
  let progress : Progress Own := ⟨.Client, some heldHello, true, true, false⟩
  apply run_exporter codec config supported rfl connected progress keys false rfl rfl rfl
  · intro t
    refine ⟨rfl, ?_, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, trivial⟩
    · exact congrArg some hello_view
    · intro _
      rfl
    · intro none_
      exact (none_ rfl).elim
  · exact .exporter connected _ _ _ rfl rfl (by decide) (by decide) (by decide) (by decide)

/-- The translated early exporter and drain after the server accepts the
PSK ClientHello in the spec's ticket fixture. -/
theorem early_exporter_witness : ExportWitness ticketCodec pskConfig pskHeard true := by
  open TlsEngine TlsEngine.HandshakeExample in
  have installed : pskHeard.nowMs = 0 ∧ pskHeard.failed = false ∧
      pskHeard.readClosed = false ∧ pskHeard.writeClosed = false ∧
      pskHeard.firstHello = some pskHello ∧ pskHeard.clientFinished = false ∧
      pskHeard.serverFinished = false ∧ pskHeard.hash = .sha256 ∧ pskHeard.exporterMaster = [] ∧
      pskHeard.earlyHash = .sha256 ∧ pskHeard.earlyExporterMaster = List.replicate 32 0 := by
    simp +decide [pskHeard, commitMessage, applyMessage, installEarly, earlyPsk, serverStart,
      serverConfig, config, pskByIdentity, selectedIdentity, findExt, pskConfig, pskHello,
      Tls.ClientHello.exts, ticketCodec, ticketExtension, pskCodec, pskExtension, offeredBytes,
      TlsEngine.HandshakeExample.offered, externalPsk, derive, expandLabel, crypto, Tls.HashAlg.length]
  obtain ⟨clock, active, open_, write, first, client, server, hash, secret, earlyHash, earlySecret⟩ :=
    installed
  let keys : exporter.Exporters := { initialExporters with early := ⟨.Sha256, some (fixtureDigest .Sha256)⟩ }
  let progress : Progress Own := ⟨.Server, some heldPskHello, false, false, false⟩
  apply run_exporter ticketCodec pskConfig ticketSupported rfl pskHeard progress keys true clock active open_
  · intro t
    refine ⟨rfl, ?_, client.symm, server.symm, write.symm,
      ⟨hash.symm, secret.symm, earlyHash.symm, earlySecret.symm, ?_, ?_⟩, trivial⟩
    · rw [first]
      exact congrArg some psk_hello_view
    · simp [client]
    · intro _
      simp [earlySecret, earlyHash, Tls.HashAlg.length]
  · exact .earlyExporter pskHeard _ _ _ active (by rw [earlySecret]; decide) (by decide)
      (by decide) (by decide) (by rw [earlyHash]; decide)

end TlsRust.Control
