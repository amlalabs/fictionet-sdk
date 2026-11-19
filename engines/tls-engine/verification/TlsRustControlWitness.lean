import TlsRustExporter
import TlsRustAlerts
import TlsRustOwned
import TlsRustEarlySkip
import TlsRustRecordIntake
import TlsRustCloseReceive
import TlsRustHandshakeReceive
import TlsRustApplicationReceive
import TlsRustApplicationSend
import TlsClientFlightRun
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
      m.read = .Open sess ∧ m.now_ms = 0#u64 ∧ QueueProofs.Holds m.output [] ∧
      m.outgoing = ⟨alloc.vec.Vec.new _, 0#usize⟩ := by
  obtain ⟨q, run, held⟩ := QueueProofs.new_spec (transport.Effect (Output Unit)) 16#usize
  exact ⟨⟨.Open sess, 0#u64, q, ⟨alloc.vec.Vec.new _, 0#usize⟩⟩,
    by simp [Transport.new, SendCursor.new, run], rfl, rfl, held, rfl⟩

private def noInstalledKey : record.Aead Empty where
  expansion key := nomatch key
  «seal» key := nomatch key
  «open» key := nomatch key

private abbrev WriteSession := Session (Connection Own (write.Write Empty Unit)) Unit 4#usize
private abbrev AlertMachine := Alerts.Endpoint Own Empty Unit Unit Unit 4#usize 16#usize

private theorem drain_head {c : TlsEngine.State} {item : TlsEngine.Effect} {pending : List TlsEngine.Effect}
    {obs : TlsEngine.Observation} {after : TlsEngine.Endpoint}
    (step : TlsEngine.Transition codec crypto config ⟨c, item :: pending⟩ .drain obs after) :
    obs = .output (some item) := by
  cases step
  rfl

/-- Start the translated transport on the supported client fixture, take
internal failure with the initial plaintext key, and drain its fatal alert. -/
theorem initial_internal_failure_witness :
    ∃ (sess : WriteSession) (initial next drained : AlertMachine),
      Progress.new Own .Client = ok sess.state.progress ∧
      exporter.Exporters.new = ok sess.state.exporters ∧
      tickets.Tickets.new Unit 4#usize = ok sess.tickets ∧
      Transport.new (Output Unit) 16#usize sess 0#u64 = ok (some initial) ∧
      write.TransportSessionConnectionBWritePTOutputN.internal_failure noInstalledKey initial = ok (true, next) ∧
      (∃ target, TlsEngine.Transition codec crypto config (TlsEngine.initial config)
        (.input .internalFailure) .silent target ∧ target.connection.failed = true) ∧
      ∃ out, Transport.Insts.Fictionet_coreSourceEffect.next next = ok (some out, drained) ∧
        TransportProofs.effect (output fixtureEffect) out = .wire [21, 3, 3, 0, 2, 2, 80] := by
  let rest : write.Write Empty Unit → tickets.Tickets Unit 4#usize → TlsEngine.State → Prop :=
    fun out cache c => out.canceled = c.writeCanceled ∧ cache.len.val = c.tickets.length
  obtain ⟨cache, ticketStart, empty⟩ := setupTickets
  let sess : WriteSession := ⟨⟨⟨.Client, none, false, false, false⟩, initialExporters,
    ⟨.Plaintext, false, (), .Unavailable⟩⟩, cache⟩
  have start : Live view rest config sess (TlsEngine.initial config).connection := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, rfl, empty⟩
    · intro impossible
      cases impossible
    · intro impossible
      exact (impossible rfl).elim
  obtain ⟨initial, built, read, related⟩ := TransportProofs.transport_starts (N := 16#usize)
    (Live view rest config) (output fixtureEffect) config sess 0#u64 rfl rfl (by decide) start
  have plain : Alerts.PlainOrClosed config initial (TlsEngine.initial config).connection := by
    rw [Alerts.PlainOrClosed, read]
    exact fun _ => ⟨rfl, rfl⟩
  let wire := codec.recordBytes ⟨21, 0x0303, Tls.alertG.enc ⟨2, 80⟩⟩
  let target : TlsEngine.Endpoint := ⟨TlsEngine.erase (TlsEngine.initial config).connection,
    [.wire wire, .log 80, .failed 80, .closeWrite]⟩
  have legal : TlsEngine.Transition codec crypto config (TlsEngine.initial config)
      (.input .internalFailure) .silent target := by
    apply TlsEngine.Transition.input _ _ _ _ .internalFailure
    · apply TlsEngine.Step.internalFailure _ _ _ rfl
      apply TlsEngine.Abort.alert _ (TlsEngine.initial config).connection _ _ rfl
      exact TlsEngine.SendRecord.plain _ 21 _ 0x0303 rfl (by decide) (by decide)
        (Or.inl rfl) (by simp [TlsEngine.SendContentOk, Tls.alertG])
    · decide
  rcases Alerts.internal_failure_step_plain_or_closed codec crypto services noInstalledKey related plain with
    ⟨next, found, ran, step, final⟩ | ⟨_, notEnabled⟩
  · have exactTarget : found = target := by
      cases step with
      | input _ _ _ _ _ moved _ =>
        cases moved with
        | internalFailure =>
          rename_i aborted
          cases aborted with
          | alert _ _ _ _ sent =>
            cases sent with
            | plain => simp_all [target, wire, TlsEngine.initial]
            | encrypted => simp_all [TlsEngine.recordTraffic, TlsEngine.initial]
          | closed => simp_all [TlsEngine.initial]
          | exhausted => simp_all [TlsEngine.initial, TlsEngine.recordTraffic]
    subst found
    obtain ⟨out, drained, _, popped, move, _⟩ := TransportProofs.drain_step
      (Live view rest config) (output fixtureEffect) codec crypto config next target final
    have observed : out.map (TransportProofs.effect (output fixtureEffect)) = some (.wire wire) :=
      TlsEngine.Observation.output.inj (drain_head move)
    cases out with
    | none => cases observed
    | some item =>
      refine ⟨sess, initial, next, drained, rfl, rfl, ticketStart, built, ran, ⟨target, legal, rfl⟩,
        item, popped, ?_⟩
      have exactWire : wire = [21, 3, 3, 0, 2, 2, 80] := by decide +kernel
      exact (Option.some.inj observed).trans (congrArg TlsEngine.Effect.wire exactWire)
  · exact (notEnabled target legal).elim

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
  obtain ⟨initial, made, read, clock, held, cursor⟩ := queueStart sess
  refine ⟨sess, initial, rfl, ht, made, ?_, ?_⟩
  · simp [TransportSessionConnectionPTOutputN.change_cipher_spec,
      TransportSessionConnectionPTOutputN.ccs_allowed, Transport.read_state,
      Progress.ccs_allowed, Progress.local_finished, read, sess, p, cursor, SendCursor.is_empty]
  · intro s move
    cases move with
    | input _ _ _ _ _ step _ =>
      cases step with
      | ccs _ _ window _ => exact Bool.noConfusion window.1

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
  obtain ⟨initial, _, read, clock, held, cursor⟩ := queueStart sess
  let rest : Unit → tickets.Tickets Unit 4#usize → TlsEngine.State → Prop :=
    fun _ cache c => cache.len.val = c.tickets.length
  have rep : Related view rest fixtureEffect config initial ⟨afterHello, []⟩ := by
    refine ⟨rfl, by decide, ⟨by rw [clock]; rfl, ?_⟩, [], held, rfl, ?_⟩
    swap
    · rw [cursor]
      exact TransportProofs.cursor_starts _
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
      (.ccs afterHello rfl rfl ⟨rfl, rfl⟩ rfl) (by decide)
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
        some (.wire (CCS_RECORD.val.map byte)) := TlsEngine.Observation.output.inj (drain_head move)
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
    (outgoing : c.outgoing = [])
    (related : ∀ t : tickets.Tickets Unit 4#usize,
      Live view (fun _ _ _ => True) cfg ⟨⟨progress, keys, ()⟩, t⟩ c)
    (legal : TlsEngine.Step w crypto cfg c (witnessInput early) c [witnessOutput early]) :
    ExportWitness w cfg c early := by
  obtain ⟨t, _, _⟩ := setupTickets
  obtain ⟨initial, _, read, time, empty, cursor⟩ := queueStart ⟨⟨progress, keys, ()⟩, t⟩
  let rest : Unit → tickets.Tickets Unit 4#usize → TlsEngine.State → Prop := fun _ _ _ => True
  have rep : Related view rest fixtureEffect cfg initial ⟨c, []⟩ := by
    refine ⟨capacity, by decide, ⟨by rw [time]; exact clock, ?_⟩, [], empty, rfl, ?_⟩
    swap
    · change TransportProofs.CursorRep _ _ c.outgoing
      rw [cursor, outgoing]
      exact TransportProofs.cursor_starts _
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
  apply run_exporter codec config supported rfl connected progress keys false rfl rfl rfl rfl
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
  have vacant : pskHeard.outgoing = [] := by
    simp only [pskHeard, TlsEngine.commitMessage_outgoing]
    rfl
  apply run_exporter ticketCodec pskConfig ticketSupported rfl pskHeard progress keys true clock active open_ vacant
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

private def fixtureRecordLimit : U64 := 16777216#u64

private def fixtureAead : record.Aead Unit where
  expansion _ := ok 0#usize
  «seal» _ _ wire _ := ok wire
  «open» _ _ wire _ := ok (true, wire)

private theorem fixture_seals : Seal.Seals fixtureAead () 0 (fun _ _ bytes => bytes) := by
  intro nonce wire inner extent
  have size : ((bytes wire).drop 5).length = inner.val := by
    simp [bytes, Slice.length] at extent ⊢
    omega
  simp [fixtureAead, List.take_of_length_le size.le]

private theorem fixture_opens : TlsRust.Open.Opens fixtureAead () 0 (fun _ _ wire => some wire) := by
  constructor
  · intro _ wire inner extent
    have size : ((bytes wire).drop 5).length = inner.val := by
      simp [bytes, Slice.length] at extent ⊢
      omega
    simp [fixtureAead, TlsRust.Open.segment, List.take_of_length_le size.le]
  · intro _ _ cipher clear equal
    simp [← Option.some.inj equal]
  · intro nonce wire inner out _ opened
    have same : wire = out := by simpa only [fixtureAead, Result.ok.injEq, Prod.mk.injEq, true_and] using opened
    simpa [fixtureAead] using congrArg Result.ok same.symm

private def paddedApplication : Slice U8 :=
  Slice.from [23#u8, 3#u8, 3#u8, 0#u8, 5#u8, 42#u8, 0#u8, 23#u8, 0#u8, 0#u8]
    (by scalar_tac)

private theorem padded_header : ∃ header,
    record.decode paddedApplication = ok (.Ok header) ∧ header.kind = 23#u8 ∧
      header.length.val + 5 = paddedApplication.length := by
  obtain ⟨parsed, ran, agrees, lengthAgrees⟩ := TableProofs.ok_of_spec (decode_agrees paddedApplication)
  have raw : TlsEngine.decodeRecord (bytes paddedApplication) = .ok ⟨23, 771, [42, 0, 23, 0, 0]⟩ :=
    by decide +kernel
  rw [raw] at agrees
  cases parsed with
  | Err error => cases error <;> simp [frame] at agrees
  | Ok header =>
    have tag := congrArg Tls.TLSPlaintext.ctype (Except.ok.inj agrees)
    have value := congrArg UInt8.toNat tag
    simp only [byte_toNat] at value
    refine ⟨header, ran, UScalar.eq_of_val_eq value, ?_⟩
    have measured := lengthAgrees header rfl
    simp [bytes, paddedApplication] at measured ⊢
    omega

/-- Open a padded application record through the translated traffic routine.
Zero padding is removed while the final zero in the application data stays. -/
theorem padded_application_open_witness :
    let iv := Array.repeat 12#usize 0#u8
    ∃ (dir next : record.Traffic Unit) (opened : record.Opened) (clear : Slice U8),
      record.Traffic.new fixtureAead () iv (.Records fixtureRecordLimit) = ok (some dir) ∧
      record.Traffic.open fixtureAead dir paddedApplication = ok (.Ok opened, next, clear) ∧
      byte opened.kind = 23 ∧ opened.content.val = 2 ∧
      TlsRust.Open.segment clear 5 (5 + opened.content.val) = [42, 0] ∧ Sequence.count next = 1 := by
  let iv := Array.repeat 12#usize 0#u8
  let dir : record.Traffic Unit := ⟨(), iv, 0#u64, .Records fixtureRecordLimit, 0#usize, false⟩
  have built : record.Traffic.new fixtureAead () iv (.Records fixtureRecordLimit) = ok (some dir) := by
    simpa [dir] using Sequence.new_expansion fixtureAead () iv (.Records fixtureRecordLimit) 0#usize rfl
  obtain ⟨header, ran, kind, extent⟩ := padded_header
  obtain ⟨⟨outcome, next, clear⟩, opened, check⟩ := TableProofs.ok_of_spec
    (TlsRust.Open.open_ciphertext fixtureAead dir (fun _ _ wire => some wire) fixture_opens
      paddedApplication header ran kind extent)
  have split : TlsEngine.splitInner ((bytes paddedApplication).drop 5) = some (23, [42, 0]) :=
    by decide +kernel
  have small : ¬ 16385 < ((bytes paddedApplication).drop 5).length := by decide +kernel
  simp only [dir, Sequence.count, Bool.false_eq_true, ↓reduceIte, small, split] at check
  obtain ⟨_, _, result, okResult, resultKind, size, content, advance, _⟩ := check
  subst outcome
  exact ⟨dir, next, result, clear, built, opened, resultKind, size, content,
    by simpa [Sequence.count] using advance⟩

/-- Stage the spec's connected client fixture with a regular write
direction constructed by the translation. Close through the two-sided
theorem and drain its authenticated record before the close marker. -/
theorem protected_close_witness :
    let iv := Array.repeat 12#usize 0#u8
    ∃ (dir : record.Traffic Unit)
      (initial next drained : Alerts.Endpoint Own Unit Unit Unit Unit 4#usize 16#usize)
      (out : transport.Effect (Output Unit)) (wire : Tls.Bytes) (final : TlsEngine.Endpoint),
      record.Traffic.new fixtureAead () iv (.Records fixtureRecordLimit) = ok (some dir) ∧
      write.TransportSessionConnectionBWritePTOutputN.close fixtureAead initial = ok (true, next) ∧
      TlsEngine.Transition codec crypto config ⟨connected, []⟩ (.input .close) .silent final ∧
      final.connection.writeClosed = true ∧ final.connection.readClosed = false ∧
      final.output = [.wire wire, .closeWrite] ∧
      Transport.Insts.Fictionet_coreSourceEffect.next next = ok (some out, drained) ∧
      TransportProofs.effect (output fixtureEffect) out = .wire wire := by
  let iv := Array.repeat 12#usize 0#u8
  let dir : record.Traffic Unit := ⟨(), iv, 0#u64, .Records fixtureRecordLimit, 0#usize, false⟩
  have built : record.Traffic.new fixtureAead () iv (.Records fixtureRecordLimit) = ok (some dir) := by
    simpa [dir] using Sequence.new_expansion fixtureAead () iv (.Records fixtureRecordLimit) 0#usize rfl
  let keys : exporter.Exporters := { initialExporters with normal := ⟨.Sha256, some (fixtureDigest .Sha256)⟩ }
  let progress : Progress Own := ⟨.Client, some heldHello, true, true, false⟩
  let otherState : Unit → tickets.Tickets Unit 4#usize → TlsEngine.State → Prop :=
    fun _ cache c => cache.len.val = c.tickets.length
  let rel := Alerts.WriteRep codec crypto fixtureAead config otherState
  have fits : Alerts.WriteKeyRep codec crypto fixtureAead config (⟨.Protected dir, false, (), .Unavailable⟩ : write.Write Unit Unit) connected := by
    refine ⟨TlsEngine.HandshakeExample.info, by decide, rfl, rfl, rfl, rfl, rfl, fixture_seals⟩
  obtain ⟨cache, _, size⟩ := setupTickets
  let sess : Session (Connection Own (write.Write Unit Unit)) Unit 4#usize :=
    ⟨⟨progress, keys, ⟨.Protected dir, false, (), .Unavailable⟩⟩, cache⟩
  have live : Live view rel config sess connected := by
    refine ⟨rfl, congrArg some hello_view, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun h => (h rfl).elim⟩, fits, rfl, size⟩
  obtain ⟨queue, _, empty⟩ := QueueProofs.new_spec (transport.Effect (Output Unit)) 16#usize
  let initial : Alerts.Endpoint Own Unit Unit Unit Unit 4#usize 16#usize :=
    ⟨.Open sess, 0#u64, queue, ⟨alloc.vec.Vec.new _, 0#usize⟩⟩
  have rep : Related view rel fixtureEffect config initial ⟨connected, []⟩ :=
    ⟨rfl, by decide, ⟨rfl, rfl, rfl, live⟩, [], empty, rfl, TransportProofs.cursor_starts _⟩
  have aead : TlsEngine.AeadServicesOk crypto :=
    supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let d := TlsEngine.bumpWrite config connected 21
  let wire : Tls.Bytes := [23, 3, 3, 0, 3, 1, 0, 21]
  have legalRecord : TlsEngine.SendRecord codec crypto config connected 21 [1, 0] d wire := by
    apply TlsEngine.SendRecord.encrypted connected 21 [1, 0] 0 TlsEngine.HandshakeExample.info [1, 0, 21]
    all_goals first | rfl | decide +kernel | simp [TlsEngine.SendContentOk]
  have legal : TlsEngine.Transition codec crypto config ⟨connected, []⟩ (.input .close) .silent
      ⟨{ d with writeClosed := true }, [.wire wire, .closeWrite]⟩ := by
    exact .input _ _ _ _ .close (.close connected d wire rfl rfl legalRecord rfl) (by decide)
  rcases Alerts.close_step codec crypto services aead fixtureAead rep with
    ⟨next, final, ran, step, relation⟩ | ⟨_, blocked⟩
  · have result : final.connection.writeClosed = true ∧ final.connection.readClosed = false ∧
        ∃ wire, final.output = [.wire wire, .closeWrite] := by
      cases step with
      | input _ _ _ _ _ moved _ =>
        cases moved with
        | close sent frame _ _ protected_ _ =>
          cases protected_ <;> exact ⟨rfl, rfl, _, rfl⟩
    obtain ⟨closed, readOpen, recordBytes, fifo⟩ := result
    obtain ⟨value, drained, _, pop, move, _⟩ := TransportProofs.drain_step
      (Live view rel config) (output fixtureEffect) codec crypto config next final relation
    obtain ⟨connection, pending⟩ := final
    simp only at fifo
    subst pending
    have observed := TlsEngine.Observation.output.inj (drain_head move)
    cases value with
    | none => cases observed
    | some out => exact ⟨dir, initial, next, drained, out, recordBytes, _, built, ran, step,
        closed, readOpen, rfl, pop, Option.some.inj observed⟩
  · exact (blocked _ legal).elim

private def cancelSequence (last : Bool) : U64 :=
  if last then 16777215#u64 else 16777214#u64

/-- Stage the connected client with one or two records left on its application
key. The translated cancel uses the matching alert, leaves the read half open
and refuses a second cancel with the complete endpoint unchanged. -/
theorem protected_cancel_witness (last : Bool) :
    let seq := cancelSequence last
    let c := { connected with write := { connected.write with sequence := seq.val } }
    ∃ (session : Session (Connection Own (write.Write Unit Unit)) Unit 4#usize)
      (initial next : Alerts.Endpoint Own Unit Unit Unit Unit 4#usize 16#usize)
      (final : TlsEngine.Endpoint) (wire : Tls.Bytes),
      Transport.new (Output Unit) 16#usize session 0#u64 = ok (some initial) ∧
      write.TransportSessionConnectionBWritePTOutputN.cancel fixtureAead initial = ok (true, next) ∧
      TlsEngine.Transition codec crypto config ⟨c, []⟩ (.input .cancel) .silent final ∧
      final.connection.writeCanceled = true ∧ final.connection.writeClosed = last ∧
      final.connection.readClosed = false ∧
      final.output = .wire wire :: (if last then [.closeWrite] else []) ∧
      (∃ effects, QueueProofs.Holds next.output effects ∧
        effects.map (TransportProofs.effect (output fixtureEffect)) = final.output) ∧
      write.TransportSessionConnectionBWritePTOutputN.cancel fixtureAead next = ok (false, next) := by
  dsimp only
  let seq := cancelSequence last
  let c := { connected with write := { connected.write with sequence := seq.val } }
  let dir : record.Traffic Unit :=
    ⟨(), Array.repeat 12#usize 0#u8, seq, .Records fixtureRecordLimit, 0#usize, false⟩
  let keys := { initialExporters with normal := ⟨.Sha256, some (fixtureDigest .Sha256)⟩ }
  let rest : Unit → tickets.Tickets Unit 4#usize → TlsEngine.State → Prop :=
    fun _ cache state => cache.len.val = state.tickets.length
  let rel := Alerts.WriteRep codec crypto fixtureAead config rest
  obtain ⟨cache, _, size⟩ := setupTickets
  let session : Session (Connection Own (write.Write Unit Unit)) Unit 4#usize :=
    ⟨⟨⟨.Client, some heldHello, true, true, false⟩, keys, ⟨.Protected dir, false, (), .Unavailable⟩⟩, cache⟩
  have live : Live view rel config session c := by
    refine ⟨rfl, congrArg some hello_view, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun h => (h rfl).elim⟩,
      ⟨TlsEngine.HandshakeExample.info, by change TlsEngine.Epoch.application false ≠ .plaintext; decide,
        rfl, rfl, rfl, rfl, rfl, fixture_seals⟩, rfl, size⟩
  obtain ⟨queue, created, empty⟩ := QueueProofs.new_spec (transport.Effect (Output Unit)) 16#usize
  let initial : Alerts.Endpoint Own Unit Unit Unit Unit 4#usize 16#usize :=
    ⟨.Open session, 0#u64, queue, ⟨alloc.vec.Vec.new _, 0#usize⟩⟩
  have rep : Related view rel fixtureEffect config initial ⟨c, []⟩ :=
    ⟨rfl, by decide, ⟨rfl, rfl, rfl, live⟩, [], empty, rfl, TransportProofs.cursor_starts _⟩
  have room : TlsEngine.AlertRoom crypto config c 2 ↔ last = false := by
    change (_root_.Or (TlsEngine.Epoch.application false = .plaintext)
      (∃ info, some TlsEngine.HandshakeExample.info = some info ∧ seq.val + 2 ≤ info.recordLimit)) ↔ _
    cases last <;> simp [seq, cancelSequence, TlsEngine.HandshakeExample.info]
  let code : UInt8 := if last then 0 else 90
  let d := TlsEngine.bumpWrite config c 21
  let wire := codec.recordBytes ⟨23, 771, [1, code, 21]⟩
  have record : TlsEngine.SendRecord codec crypto config c 21 [1, code] d wire := by
    apply TlsEngine.SendRecord.encrypted c 21 [1, code] 0 TlsEngine.HandshakeExample.info [1, code, 21]
    all_goals first | rfl | (cases last <;> decide +kernel) | simp [TlsEngine.SendContentOk]
  have enabled : ∃ target, TlsEngine.Transition codec crypto config ⟨c, []⟩ (.input .cancel) .silent target := by
    cases last with
    | false => exact ⟨_, .input _ _ [] _ _ (.cancel c d wire rfl rfl rfl (room.mpr rfl) record rfl) (by decide)⟩
    | true => exact ⟨_, .input _ _ [] _ _ (.cancelClose c d wire rfl rfl rfl (fun h => by cases room.mp h)
        record rfl) (by decide)⟩
  have aead : TlsEngine.AeadServicesOk crypto :=
    supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases Alerts.cancel_step codec crypto services aead fixtureAead rep with
    ⟨next, final, ran, step, relation⟩ | ⟨_, blocked⟩
  · have shape : final.connection.writeCanceled = true ∧ final.connection.writeClosed = last ∧
        final.connection.readClosed = false ∧
        ∃ bytes, final.output = .wire bytes :: (if last then [.closeWrite] else []) := by
      cases step with
      | input _ _ _ _ _ moved _ =>
        cases moved with
        | cancel _ _ _ _ _ enough sent _ =>
          cases room.mp enough
          rcases sent.frame with h | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl, _, rfl⟩
        | cancelClose _ _ _ _ _ short sent _ =>
          cases last with
          | false => exact (short (room.mpr rfl)).elim
          | true => rcases sent.frame with h | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl, _, rfl⟩
    obtain ⟨canceled, closed, readOpen, bytes, effects⟩ := shape
    rcases Alerts.cancel_step codec crypto services aead fixtureAead relation with
      ⟨_, _, _, again, _⟩ | ⟨refused, _⟩
    · cases again with
      | input _ _ _ _ _ moved _ =>
        cases moved <;> simp_all
    · obtain ⟨items, held, mapped, _⟩ := relation.2.2.2
      exact ⟨session, initial, next, final, bytes, by simp [initial, Transport.new, SendCursor.new, created],
        ran, step, canceled, closed, readOpen, effects, ⟨items, held, mapped.symm⟩, refused⟩
  · obtain ⟨target, legal⟩ := enabled
    exact (blocked target legal).elim

#print axioms protected_cancel_witness

private def sliceRef : core.convert.AsRef Own (Slice U8) := ⟨fun wire => ok wire⟩

private def sliceMut : core.convert.AsMut Own (Slice U8) := ⟨fun wire => ok (wire, id)⟩

private def backing : Slice U8 :=
  Slice.from ([170#u8] ++ paddedApplication.val ++ [187#u8]) (by simp [paddedApplication]; scalar_tac)

private def ownedApplication : fictionet_core.piece.Piece Own := ⟨backing, 1#usize, 11#usize⟩

/-- Execute the translated owned decryptor on a padded record in the middle
of a backing buffer. The returned range starts at the payload's actual offset
and includes the data's final zero octet before the inner type octet. -/
theorem padded_owned_application_witness :
    let iv := Array.repeat 12#usize 0#u8
    ∃ (dir next : record.Traffic Unit) (tag : U8) (payload : fictionet_core.piece.Piece Own) (v : Slice U8),
      record.Traffic.new fixtureAead () iv (.Records fixtureRecordLimit) = ok (some dir) ∧
      record.Traffic.open_owned fixtureAead sliceRef sliceMut dir ownedApplication = ok (.Ok (tag, payload), next) ∧
      byte tag = 23 ∧ payload.start.val = 6 ∧ payload.end.val = 8 ∧
      fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref sliceRef payload = ok v ∧
      bytes v = [42, 0] ∧ Sequence.count next = 1 := by
  let iv := Array.repeat 12#usize 0#u8
  let dir : record.Traffic Unit := ⟨(), iv, 0#u64, .Records fixtureRecordLimit, 0#usize, false⟩
  have built : record.Traffic.new fixtureAead () iv (.Records fixtureRecordLimit) = ok (some dir) := by
    simpa [dir] using Sequence.new_expansion fixtureAead () iv (.Records fixtureRecordLimit) 0#usize rfl
  let borrow : TlsRust.Owned.BufferBorrow sliceRef sliceMut ownedApplication.bytes :=
    ⟨backing, id, rfl, rfl, fun _ _ => rfl, fun _ _ => ⟨id, rfl, fun _ _ => rfl⟩⟩
  obtain ⟨header, decoded, type, extent⟩ := padded_header
  have visible : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref sliceRef ownedApplication =
      ok paddedApplication := by
    simp [fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref, sliceRef, ownedApplication,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv, backing,
      paddedApplication, List.slice]
  have legal : ownedApplication.end.val ≤ borrow.backing.length := by
    change ownedApplication.end.val ≤ backing.length
    simp [ownedApplication, backing, paddedApplication]
  obtain ⟨⟨result, next⟩, ran, exactContent⟩ := TableProofs.ok_of_spec
    (TlsRust.Owned.open_owned_ciphertext fixtureAead dir sliceRef sliceMut ownedApplication borrow
      (by decide) legal paddedApplication visible header decoded type extent (fun _ _ wire => some wire) fixture_opens)
  have split : TlsEngine.splitInner ((bytes paddedApplication).drop 5) = some (23, [42, 0]) :=
    by decide +kernel
  have small : ¬ 16385 < ((bytes paddedApplication).drop 5).length := by decide +kernel
  simp only [dir, Bool.false_eq_true, ↓reduceIte, small, split] at exactContent
  obtain ⟨tag, payload, advanced, v, actual, typed, bytesRead, content, offset, stop, sequence, _⟩ := exactContent
  rw [actual] at ran
  have start : payload.start.val = 6 := offset
  refine ⟨dir, advanced, tag, payload, v, built, ran, typed, start, ?_, bytesRead, content, ?_⟩
  · simp [start] at stop
    exact stop
  · simpa [dir, Sequence.count] using sequence

private abbrev HeaderState := write.Write Empty (read.Read Empty Unit)
private abbrev HeaderSession := Session (Connection Own HeaderState) Unit 4#usize
private abbrev HeaderMachine := ReadHeader.Endpoint Own Empty Unit Unit Unit 4#usize 16#usize

/-- An initial client rejects a framed but unprotected application record
through the translated record header entry point. -/
theorem unprotected_application_witness :
    ∃ (session : HeaderSession) (start next : HeaderMachine) (target : TlsEngine.Endpoint),
      Transport.new (Output Unit) 16#usize session 0#u64 = ok (some start) ∧
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_header noInstalledKey sliceRef
        start ⟨applicationWire, 0#usize, 6#usize⟩ = ok (.Taken, next) ∧
      TlsEngine.Transition codec crypto config (TlsEngine.initial config)
        (.input (.record (bytes applicationWire))) .silent target := by
  obtain ⟨ticketCache, _, empty⟩ := setupTickets
  let rest : HeaderState → tickets.Tickets Unit 4#usize → TlsEngine.State → Prop :=
    fun _ cache c => cache.len.val = c.tickets.length
  let session : HeaderSession := ⟨⟨⟨.Client, none, false, false, false⟩, initialExporters,
    ⟨.Plaintext, false, ⟨.Plaintext, none, .Regular, 0#u64, 0#u64, ()⟩, .Unavailable⟩⟩, ticketCache⟩
  let c := (TlsEngine.initial config).connection
  have projection : ReadHeader.ReadProjection config session.state.state.state c := by
    refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · intro _ _ equal; cases equal
    · intro _ exists_; cases exists_
    · constructor
      · intro h; cases h
      · intro h; cases h.1
    · constructor
      · intro h; cases h
      · intro h; cases h.1.1
    · constructor
      · intro h; cases h
      · intro h; cases h.1.1
  have live : Live view (ReadHeader.ReadRest config rest) config session c := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, projection, empty⟩
    · intro h; cases h
    · intro h; exact (h rfl).elim
  obtain ⟨start, started, readState, rep⟩ := TransportProofs.transport_starts (N := 16#usize)
    (Live view (ReadHeader.ReadRest config rest) config) (output fixtureEffect) config session
    0#u64 rfl rfl (by decide) live
  let wire : fictionet_core.piece.Piece Own := ⟨applicationWire, 0#usize, 6#usize⟩
  have visible : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref sliceRef wire =
      ok applicationWire := by
    simp [fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref, sliceRef, wire,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv, applicationWire]
  let raw : Tls.TLSPlaintext := ⟨23, 771, [42]⟩
  have decoded : TlsEngine.decodeRecord (bytes applicationWire) = .ok raw := by decide +kernel
  have fault : TlsEngine.fault (TlsEngine.recordChecks config c raw) = some 10 := by
    simp [TlsEngine.recordChecks, TlsEngine.fault, TlsEngine.readTraffic, c, TlsEngine.initial, config, raw]
  have notEarly : ¬ TlsEngine.Skippable config c raw := fun h => by cases h.1
  let alert := codec.recordBytes ⟨21, 771, Tls.alertG.enc ⟨2, 10⟩⟩
  have abort : TlsEngine.Abort codec crypto config c 10 (TlsEngine.erase c)
      [.wire alert, .log 10, .failed 10, .closeWrite] := by
    apply TlsEngine.Abort.alert c _ _ _ rfl
    exact .plain c 21 _ 0x0303 rfl (by decide) (by decide) (Or.inl rfl)
      (by simp [TlsEngine.SendContentOk, Tls.alertG])
  have bad : TlsEngine.ReceiveRecord codec crypto config c raw (TlsEngine.erase c)
      [.wire alert, .log 10, .failed 10, .closeWrite] := .badHeader _ _ _ _ _ fault (.inl notEarly) abort
  have reads : TlsEngine.ReadsRecords config c := fun h => by cases h.2.1
  have legal := Receive.received (spec := TlsEngine.initial config) rfl rfl reads decoded bad (by decide)
  have aead : TlsEngine.AeadServicesOk crypto :=
    supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨result, next, ran, checked⟩ := ReadHeader.receive_record_header_step codec crypto services aead
    noInstalledKey rep (by rw [readState]; rfl) sliceRef wire applicationWire visible
  cases result with
  | Taken =>
    obtain ⟨target, moved, _⟩ := checked
    exact ⟨session, start, next, target, started, ran, moved⟩
  | Blocked => exact (checked.2.2 _ legal).elim
  | Body header _ =>
    obtain ⟨_, _, _, _, _, _, _, parsed, checks⟩ := checked
    have same := Except.ok.inj (parsed.symm.trans decoded)
    rw [same] at checks
    cases checks with
    | inl valid =>
      have none := (TlsEngine.fault_eq_none _).mpr valid
      rw [fault] at none
      cases none
    | inr early => exact (notEarly early).elim

/-- Exercise the public record intake from the translated constructor. An
unprotected application record takes the fatal transition before borrowing
mutable ciphertext storage. -/
theorem record_for_delivery_unprotected_witness :
    ∃ (session : HeaderSession) (start next : HeaderMachine) (target : TlsEngine.Endpoint),
      Transport.new (Output Unit) 16#usize session 0#u64 = ok (some start) ∧
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery noInstalledKey
        sliceRef sliceMut start ⟨applicationWire, 0#usize, 6#usize⟩ = ok (.Taken, next) ∧
      TlsEngine.Transition codec crypto config (TlsEngine.initial config)
        (.input (.record (bytes applicationWire))) .silent target := by
  obtain ⟨session, start, next, target, built, intake, step⟩ := unprotected_application_witness
  exact ⟨session, start, next, target, built, by simp [
    read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery,
    read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open, intake], step⟩

/-- The public intake consumes an unprotected application record through
its fatal transition from the supported initial client. -/
theorem intake_unprotected_witness :
    ∃ (session : HeaderSession) (start next : HeaderMachine) (target : TlsEngine.Endpoint),
      Transport.new (Output Unit) 16#usize session 0#u64 = ok (some start) ∧
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery noInstalledKey
        sliceRef sliceMut start ⟨applicationWire, 0#usize, 6#usize⟩ = ok (.Taken, next) ∧
      TlsEngine.Transition codec crypto config (TlsEngine.initial config)
        (.input (.record (bytes applicationWire))) .silent target := by
  exact record_for_delivery_unprotected_witness

private abbrev CloseSession :=
  Session (Connection Own (write.Write Empty (read.Read Empty (delivery.Receive Unit)))) Unit 4#usize

private abbrev CloseMachine := Delivery.Endpoint Own Empty Unit Unit 4#usize 16#usize

private def closeWire : Slice U8 :=
  Slice.from [21#u8, 3#u8, 3#u8, 0#u8, 2#u8, 1#u8, 0#u8] (by scalar_tac)

private theorem closeWire_header (decoded : TlsEngine.decodeRecord (bytes closeWire) = .ok ⟨21, 771, [1, 0]⟩) :
    record.decode closeWire = ok (.Ok ⟨21#u8, 771#u16, 2#usize⟩) := by
  obtain ⟨parsed, ran, agrees, width⟩ := TableProofs.ok_of_spec (decode_agrees closeWire)
  rw [decoded] at agrees
  cases parsed with
  | Err error => cases error <;> simp [frame] at agrees
  | Ok result =>
    have exactFrame := Except.ok.inj agrees
    have kind := (ReadHeader.kind_eq result 21#u8).mp (congrArg Tls.TLSPlaintext.ctype exactFrame)
    have v := congrArg (fun frame : Tls.TLSPlaintext => frame.legacyRecordVersion.toNat) exactFrame
    change (UInt16.ofNat result.version.val).toNat = 771 at v
    have bound : result.version.val < 65536 := result.version.lt_succ_max
    have version : result.version = 771#u16 := UScalar.eq_of_val_eq
      (by simpa [UInt16.toNat_ofNat, Nat.mod_eq_of_lt bound] using v)
    have size : result.length = 2#usize := UScalar.eq_of_val_eq (width result rfl)
    have equal : result = ⟨21#u8, 771#u16, 2#usize⟩ := by cases result; simp_all
    simpa only [equal] using ran

private def seePayload (p : fictionet_core.piece.Piece Own) : Tls.Bytes :=
  ((p.bytes.val.drop p.start.val).take (p.end.val - p.start.val)).map byte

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
      ready = ⟨content, held.commit edited⟩ := by
  obtain ⟨owned, part, extract, _, _, _, actual, data, peeked⟩ :=
    Owned.ready_record_content held edited width content fits
  refine ⟨⟨content, held.commit edited⟩, part, owned, ?_, rfl, peeked, data, extract, actual, rfl⟩
  simp [read.TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body,
    Transport.read_state, opened, held.borrowed, checked]

private theorem slice_borrow (wire : fictionet_core.piece.Piece Own)
    (ordered : wire.start.val ≤ wire.end.val) (inside : wire.end.val ≤ wire.bytes.length) :
    Nonempty (Owned.RangeBorrow sliceRef sliceMut wire) :=
  Owned.borrow_range sliceRef sliceMut wire
    ⟨wire.bytes, id, rfl, rfl, fun _ _ => rfl, fun _ _ => ⟨id, rfl, fun _ _ => rfl⟩⟩ ordered inside

/-- Start the translated client with empty reassembly and queue. Receive a
real framed close_notify and take its closure transition on the supported
initial spec configuration. No handshake key is installed in this witness. -/
theorem plaintext_close_witness :
    let wire : fictionet_core.piece.Piece Own := ⟨closeWire, 0#usize, 7#usize⟩
    ∃ (session : CloseSession) (start next : CloseMachine)
      (target : TlsEngine.Endpoint),
      Transport.new (Output (delivery.Received Own)) 16#usize session 0#u64 = ok (some start) ∧
      delivery.TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content
        sliceRef sliceMut noInstalledKey start wire = ok (.Taken, next) ∧
      TlsEngine.Transition codec crypto config (TlsEngine.initial config)
        (.input (.record (bytes closeWire))) .silent target := by
  dsimp only
  let spec := TlsEngine.initial config
  let wire : fictionet_core.piece.Piece Own := ⟨closeWire, 0#usize, 7#usize⟩
  let header : record.Header := ⟨21#u8, 771#u16, 2#usize⟩
  let content : read.RecordContent := ⟨21#u8, 2#usize, .Plaintext, .Plaintext⟩
  obtain ⟨cache, _, empty⟩ := setupTickets
  obtain ⟨fragments, _, held⟩ := TableProofs.ok_of_spec (Reassembly.starts (alloc.vec.Vec.new U8))
  let rx : read.Read Empty (delivery.Receive Unit) :=
    ⟨.Plaintext, none, .Regular, 0#u64, 0#u64,
      ⟨⟨fragments, .Plaintext⟩, false, false, false, 0#u64, 0#u64, ()⟩⟩
  let session : CloseSession := ⟨⟨⟨.Client, none, false, false, false⟩, initialExporters,
    ⟨.Plaintext, false, rx, .Unavailable⟩⟩, cache⟩
  let rest : write.Write Empty (read.Read Empty (delivery.Receive Unit)) →
      tickets.Tickets Unit 4#usize → TlsEngine.State → Prop :=
    fun state cache c =>
      Reassembly.Held state.state.state.receiver.fragments c.incomingFragment ∧
      state.state.state.read_canceled = c.readCanceled ∧ cache.len.val = c.tickets.length
  have related : Live view rest config session spec.connection := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, held, rfl, empty⟩
    · intro h; cases h
    · exact fun h => (h rfl).elim
  obtain ⟨start, built, opened, rep⟩ := TransportProofs.transport_starts (N := 16#usize)
    (Live view rest config) (output (CloseReceive.effect seePayload)) config session 0#u64
    rfl rfl (by decide) related
  have visible : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref sliceRef wire =
      ok closeWire := by
    simp [fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref, sliceRef, wire,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv, closeWire]
  have decoded : TlsEngine.decodeRecord (bytes closeWire) = .ok ⟨21, 771, [1, 0]⟩ := by decide +kernel
  have framed : record.decode closeWire = ok (.Ok header) := closeWire_header decoded
  have unchanged : { start with read := .Open session } = start := by
    cases start
    cases opened
    rfl
  have plain : read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open
        noInstalledKey sliceRef start wire = ok (.Body header wire, start) := by
    simp [read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open,
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_before_server_hello,
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_header,
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_content_header,
      read.TransportSessionConnectionBWriteAReadPTOutputN.content_header_fault,
      write.TransportSessionConnectionBWritePTOutputN.receive_record_prefix,
      write.TransportSessionConnectionBWritePTOutputN.receive_compatibility,
      write.TransportSessionConnectionBWritePTOutputN.receive_envelope,
      control.TransportSessionConnectionPTOutputN.frame_record,
      control.TransportSessionConnectionPTOutputN.admit_record, Progress.reads_records,
      Transport.read_state, Transport.live_mut, opened, session, rx, visible, framed, header,
      read.Read.header_fault, read.Read.protection, read.header_fault, read.Read.skip_before_server_hello,
      record.PLAINTEXT_LIMIT]
    exact unchanged
  have checked : read.Read.inspect_body noInstalledKey session.state.state.state header closeWire =
      ok (.Ready content, closeWire) := by
    simp [read.Read.inspect_body, read.Read.inspect_regular, session, rx, content, header]
  obtain ⟨borrow⟩ := slice_borrow wire (by decide) (by decide +kernel)
  have range : borrow.wire = closeWire := by
    simpa only [Result.ok.injEq] using borrow.viewed.symm.trans visible
  obtain ⟨ready, part, _, checkedBody, chosen, peeked, exactData, _, _, readyEq⟩ := stage_owned
    noInstalledKey start session opened header wire borrow content closeWire (by rw [range])
    (by rw [range]; decide +kernel) (by rwa [range])
  have staged : read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery noInstalledKey
        sliceRef sliceMut start wire = ok (.Ready ready, start) := by
    simp [read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery, plain, checkedBody]
  have deferred : read.TransportSessionConnectionBWriteAReadPTOutputN.defer_record noInstalledKey
      sliceRef sliceMut start ready = ok wire := by
    rw [readyEq]
    exact ReadBody.defer_checked noInstalledKey sliceRef sliceMut start session opened wire borrow
      content closeWire (by rw [range]) (by simp [read.Read.reseal, content, range])
  have shape : part.val = [1#u8, 0#u8] := by
    have data : bytes part = [1, 0] := by
      rw [exactData]
      decide +kernel
    exact (List.map_inj_right fun _ _ eq => UScalar.eq_of_val_eq
      (by simpa only [byte_toNat] using congrArg UInt8.toNat eq)).mp data
  have noFragment : (alloc.vec.Vec.deref session.state.state.state.state.receiver.fragments.buffer).val = [] := by
    have represented := (Reassembly.pending _ held).2
    exact List.map_eq_nil_iff.mp represented
  have reading : TlsEngine.ReadsRecords config spec.connection := fun h => by cases h.2.1
  obtain ⟨result, next, ran, outcome⟩ := CloseReceive.plaintext_close_step codec crypto noInstalledKey
    sliceRef sliceMut rep session opened reading wire closeWire ready staged
    deferred 771 1#u8 part decoded peeked shape
    (chosen ▸ rfl) (chosen ▸ rfl) rfl (by decide) rfl noFragment (fun h => h)
  cases result with
  | Taken =>
    obtain ⟨target, move, _⟩ := outcome
    exact ⟨session, start, next, target, built, ran, move⟩
  | Handshake => exact outcome.elim
  | Blocked =>
    have good : TlsEngine.Good (TlsEngine.contentChecks codec config spec.connection 21 [1, 0]) := by
      simp [TlsEngine.Good, TlsEngine.contentChecks, spec, TlsEngine.initial, TlsEngine.decodeAlert]
    have delivery : TlsEngine.Deliver codec crypto config spec.connection 21 [1, 0]
        (CloseReceive.closed spec.connection) CloseReceive.effects :=
      .closure _ _ ⟨1, 0⟩ good rfl rfl
    have goodRecord : TlsEngine.Good
        (TlsEngine.recordChecks config spec.connection ⟨21, 771, [1, 0]⟩) := by
      simp [TlsEngine.Good, TlsEngine.recordChecks, TlsEngine.readTraffic, spec, TlsEngine.initial, config]
    have legal := TlsEngine.Step.receive spec.connection _ (bytes closeWire) _ _ rfl rfl reading decoded
      (.plain _ _ _ _ (by decide) goodRecord rfl delivery)
    exact (outcome.2.2 _ (.input _ _ [] _ _ legal (by decide +kernel))).elim

#print axioms plaintext_close_witness

private def handshakePrefixWire : Slice U8 :=
  Slice.from [22#u8, 3#u8, 3#u8, 0#u8, 1#u8, 2#u8] (by scalar_tac)

private def initialHandshakeRest (state : write.Write Empty (read.Read Empty (delivery.Receive Unit)))
    (cache : tickets.Tickets Unit 4#usize) (c : TlsEngine.State) : Prop :=
  Reassembly.Held state.state.state.receiver.fragments c.incomingFragment ∧
  Reassembly.Epoch.spec state.state.state.receiver.epoch = c.incomingEpoch ∧
  cache.len.val = c.tickets.length ∧ state.state.state.read_canceled = c.readCanceled ∧
  state.state.early = .Regular ∧ state.state.key = .Plaintext ∧
  state.key = .Plaintext ∧ state.early = .Unavailable

/-- Run a plaintext ServerHello prefix through the translated constructor,
in-place public receive. The byte is retained in the initial
epoch, the clock and queues are unchanged, and the spec takes the prefix. -/
theorem handshake_prefix_witness :
    let wire : fictionet_core.piece.Piece Own := ⟨handshakePrefixWire, 0#usize, 6#usize⟩
    let target : TlsEngine.Endpoint :=
      ⟨HandshakeReceive.retained config (TlsEngine.initial config).connection [2], []⟩
    ∃ (session : CloseSession) (start next : CloseMachine)
      (after : CloseSession),
      handshake.Receiver.new (alloc.vec.Vec.new U8) = ok session.state.state.state.state.receiver ∧
      Transport.new (Output (delivery.Received Own)) 16#usize session 0#u64 = ok (some start) ∧
      delivery.TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content
        sliceRef sliceMut noInstalledKey start wire = ok (.Taken, next) ∧
      TlsEngine.Transition codec crypto config (TlsEngine.initial config)
        (.input (.record (bytes handshakePrefixWire))) .silent target ∧
      next.read = .Open after ∧ next.now_ms = 0#u64 ∧ QueueProofs.Holds next.output [] ∧
      Reassembly.Held after.state.state.state.state.receiver.fragments [2] ∧
      Reassembly.Epoch.spec after.state.state.state.state.receiver.epoch = .plaintext ∧
      Related view initialHandshakeRest (CloseReceive.effect seePayload) config next target := by
  dsimp only
  let spec := TlsEngine.initial config
  let c := spec.connection
  let wire : fictionet_core.piece.Piece Own := ⟨handshakePrefixWire, 0#usize, 6#usize⟩
  let raw : Tls.TLSPlaintext := ⟨22, 771, [2]⟩
  let header : record.Header := ⟨22#u8, 771#u16, 1#usize⟩
  let content : read.RecordContent := ⟨22#u8, 1#usize, .Plaintext, .Plaintext⟩
  obtain ⟨cache, _, empty⟩ := setupTickets
  obtain ⟨fragments, initialized, held⟩ :=
    TableProofs.ok_of_spec (Reassembly.starts (alloc.vec.Vec.new U8))
  let rx : read.Read Empty (delivery.Receive Unit) :=
    ⟨.Plaintext, none, .Regular, 0#u64, 0#u64,
      ⟨⟨fragments, .Plaintext⟩, false, false, false, 0#u64, 0#u64, ()⟩⟩
  let session : CloseSession := ⟨⟨⟨.Client, none, false, false, false⟩, initialExporters,
    ⟨.Plaintext, false, rx, .Unavailable⟩⟩, cache⟩
  have related : Live view initialHandshakeRest config session c := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩,
      held, rfl, empty, rfl, rfl, rfl, rfl, rfl⟩
    · intro h; cases h
    · exact fun h => (h rfl).elim
  obtain ⟨start, built, opened, rep⟩ := TransportProofs.transport_starts (N := 16#usize)
    (Live view initialHandshakeRest config) (output (CloseReceive.effect seePayload)) config session 0#u64
    rfl rfl (by decide) related
  have visible : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref sliceRef wire =
      ok handshakePrefixWire := by
    simp [fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref, sliceRef, wire,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get,
      UScalar.le_equiv, handshakePrefixWire]
  have decoded : TlsEngine.decodeRecord (bytes handshakePrefixWire) = .ok raw := by decide +kernel
  have framed : record.decode handshakePrefixWire = ok (.Ok header) := by
    obtain ⟨parsed, ran, agrees, width⟩ := TableProofs.ok_of_spec (decode_agrees handshakePrefixWire)
    rw [decoded] at agrees
    cases parsed with
    | Err error => cases error <;> simp [frame] at agrees
    | Ok result =>
      have exactFrame := Except.ok.inj agrees
      have kind := (ReadHeader.kind_eq result 22#u8).mp (congrArg Tls.TLSPlaintext.ctype exactFrame)
      have v := congrArg (fun frame : Tls.TLSPlaintext => frame.legacyRecordVersion.toNat) exactFrame
      change (UInt16.ofNat result.version.val).toNat = 771 at v
      have version : result.version = 771#u16 := UScalar.eq_of_val_eq
        (by simpa [UInt16.toNat_ofNat, Nat.mod_eq_of_lt result.version.lt_succ_max] using v)
      have size : result.length = 1#usize := UScalar.eq_of_val_eq (width result rfl)
      have equal : result = header := by cases result; simp_all [header]
      simpa only [equal] using ran
  have unchanged : { start with read := .Open session } = start := by
    cases start
    cases opened
    rfl
  have plain : read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open
      noInstalledKey sliceRef start wire = ok (.Body header wire, start) := by
    simp [read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open,
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_before_server_hello,
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_header,
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_content_header,
      read.TransportSessionConnectionBWriteAReadPTOutputN.content_header_fault,
      write.TransportSessionConnectionBWritePTOutputN.receive_record_prefix,
      write.TransportSessionConnectionBWritePTOutputN.receive_compatibility,
      write.TransportSessionConnectionBWritePTOutputN.receive_envelope,
      control.TransportSessionConnectionPTOutputN.frame_record,
      control.TransportSessionConnectionPTOutputN.admit_record, Progress.reads_records,
      Transport.read_state, Transport.live_mut, opened, session, rx, visible, framed, header,
      read.Read.header_fault, read.Read.protection, read.header_fault, read.Read.skip_before_server_hello,
      record.PLAINTEXT_LIMIT]
    exact unchanged
  have checked : read.Read.inspect_body noInstalledKey session.state.state.state header handshakePrefixWire =
      ok (.Ready content, handshakePrefixWire) := by
    simp [read.Read.inspect_body, read.Read.inspect_regular, session, rx, content, header]
  obtain ⟨borrow⟩ := slice_borrow wire (by decide) (by decide +kernel)
  have range : borrow.wire = handshakePrefixWire := by
    simpa only [Result.ok.injEq] using borrow.viewed.symm.trans visible
  obtain ⟨ready, part, _, checkedBody, chosen, peeked, exactData, _, _, _⟩ := stage_owned
    noInstalledKey start session opened header wire borrow content handshakePrefixWire (by rw [range])
    (by rw [range]; decide +kernel) (by rwa [range])
  have staged : read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery noInstalledKey
      sliceRef sliceMut start wire = ok (.Ready ready, start) := by
    simp [read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery, plain, checkedBody]
  have data : bytes part = [2] := by
    rw [exactData]
    decide +kernel
  have partNonempty : part.val ≠ [] := by
    intro nil
    simp [bytes, nil] at data
  have classified : delivery.Receive.classify session.state.state.state.state session.state.progress
      ready.content.opened_with ready.content.kind part = ok .Handshake := by
    simp [delivery.Receive.classify, session, rx, chosen, content, core.slice.Slice.is_empty,
      Slice.length, partNonempty]
  have reads : TlsEngine.ReadsRecords config c := fun h => by cases h.2.1
  have checks : TlsEngine.Good (TlsEngine.contentChecks codec config c 22 (bytes part)) := by
    simp [TlsEngine.Good, TlsEngine.contentChecks, c, spec, TlsEngine.initial, data]
  have valid : TlsEngine.Good (TlsEngine.recordChecks config c raw) := by
    simp [TlsEngine.Good, TlsEngine.recordChecks, TlsEngine.readTraffic, raw, c, spec,
      TlsEngine.initial, config]
  have receives : ∀ d effects, TlsEngine.Deliver codec crypto config c 22 (bytes part) d effects →
      TlsEngine.ReceiveRecord codec crypto config c raw d effects := by
    intro d effects delivered
    apply TlsEngine.ReceiveRecord.plain c d raw effects (by decide) valid rfl
    simpa [raw, data] using delivered
  have commit : ∀ receiver : handshake.Receiver,
      Reassembly.Held receiver.fragments (c.incomingFragment ++ bytes part) →
      receiver.epoch = ready.content.epoch →
      ∃ updated, delivery.ReadAReceive.commit noInstalledKey
          { session.state.state.state with state := { session.state.state.state.state with receiver } }
          ready.content.opened_with = ok updated ∧
        (initialHandshakeRest session.state.state session.tickets c →
          initialHandshakeRest { session.state.state with state := updated } session.tickets
            (HandshakeReceive.retained config c (bytes part))) := by
    intro receiver stored epoch
    refine ⟨{ rx with state := { rx.state with receiver } }, ?_, ?_⟩
    · simp [delivery.ReadAReceive.commit, chosen, content, session]
    · intro live
      exact ⟨stored, by rw [epoch, chosen]; rfl, live.2.2⟩
  have short : TlsEngine.Incomplete (c.incomingFragment ++ bytes part) := by
    simp [c, spec, TlsEngine.initial, data, TlsEngine.Incomplete, TlsEngine.frameLength]
  have prepared : RecordIntake.deliveryState config c ready.content.opened_with = c := by
    rw [chosen]
    rfl
  obtain ⟨next, ran, step, afterRep⟩ := HandshakeReceive.receive_prefix_step codec crypto
    (writer := sliceMut) rep session opened reads wire handshakePrefixWire ready staged raw
    decoded part peeked classified held (.inl rfl) short (by rw [data]; decide)
    (by rw [prepared]; rfl) (by rwa [prepared]) (by rwa [prepared]) (by rwa [prepared])
  change RecordIntake.deliveryState config (TlsEngine.initial config).connection
    ready.content.opened_with = (TlsEngine.initial config).connection at prepared
  simp only [prepared, data] at step afterRep
  have active := afterRep.2.2.1.2
  cases openedAfter : next.read with
  | Closed after =>
    simp only [openedAfter] at active
    exact Bool.noConfusion active.2.1
  | Failed =>
    simp only [openedAfter] at active
    exact Bool.noConfusion (congrArg TlsEngine.State.failed active)
  | Open after =>
    simp only [openedAfter] at active
    have relatedAfter := afterRep
    obtain ⟨_, _, ⟨clock, _⟩, effects, queue, effectView, _⟩ := afterRep
    have noEffects : effects = [] := List.map_eq_nil_iff.mp effectView.symm
    have nowZero : next.now_ms = 0#u64 := UScalar.eq_of_val_eq clock.symm
    have state := active.2.2.2.2.2.2.2.2
    exact ⟨session, start, next, after,
      by simp [handshake.Receiver.new, initialized, session, rx], built, ran, step,
      openedAfter, nowZero, noEffects ▸ queue, state.1, state.2.1, relatedAfter⟩

#print axioms handshake_prefix_witness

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
  obtain ⟨side, _, _, serverFinished, _, _, rest⟩ := live.2.2
  obtain ⟨_, _, _, canceled, mode, readKey, writeKey, earlyWrite⟩ := rest
  have client : after.state.progress.side = .Client := by
    cases h : after.state.progress.side <;> simp_all [Side.spec, config]
  have notFinished : after.state.progress.server_finished = false := serverFinished
  have notCanceled : after.state.state.state.state.read_canceled = false := canceled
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
      control.TransportSessionConnectionPTOutputN.admit_record, Progress.reads_records,
      Transport.read_state, Transport.live_mut, opened, visible, framed, header, client, notFinished,
      read.Read.header_fault, read.Read.protection, read.header_fault, read.Read.skip_before_server_hello,
      mode, readKey, record.PLAINTEXT_LIMIT, unchanged]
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
    | exhausted _ protected_ _ => exact (protected_ rfl).elim
    | alert _ _ _ _ sent =>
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

section HeldAlert

open TlsEngine TlsEngine.HandshakeExample

attribute [local simp] postConfig config start shared pAfterHello
  pAfterServerHello pAfterExtensions readTraffic writeTraffic
attribute [local simp]
  recordTraffic trafficSuite helloOf serverOf earlyPsk selectedIdentity
  selectedIndex selectedShare selectedPsk agreement extract derive expandLabel
attribute [local simp]
  zeros finished finishedBase authenticationTranscript authenticationCertificate
  certificateType certificateExtensions certificateFailure requestFor
  authenticationKey certificateKey peerKeyOf
attribute [local simp]
  publicValid spkiValid postCodec postExtension crypto info clientHello postHello serverHello
  encryptedExtensions certificate verify finishedBytes mainRequest mainCertificate
  Tls.ClientHello.exts Tls.ServerHello.exts Side.peer
attribute [local simp]
  findExt Has ExtIs extension sigs certSigs TlsEngine.offered grouped modes
attribute [local simp] Tls.HashAlg.length Tls.suiteHash
attribute [local simp] placeVersions placeGroups placeSchemes placeShares
  placeCertificateTypes placeVersion placeShare placeCertificateType
attribute [local simp] goodNil goodCons handshakeChecks messageChecks quicChecks Tls.QuicExt helloChecks
  commonHelloChecks ServerChecks eeChecks certificateChecks cvChecks requestChecks
attribute [local simp] extChecks extTypes placements interpreted
attribute [local simp]
  Responses nextPhase SenderChecks SentHello SentCertificate legacySignature
  unallocatedSignature sha1 recordChecks contentChecks boundaryMessage compatibilityEffects
  messageEffects nameOf
attribute [local simp] mRecv mRequested mCertified mVerified mFinished mResponding mPlanned
  commitMessage applyMessage append bumpRead bump installApplication setTraffic

attribute [local simp] mHeld mReleased heldEffects


private def heldAbortWire : Tls.Bytes := postCodec.recordBytes ⟨23, 771,
  TlsEngine.inner 21 (Tls.alertG.enc ⟨2, 80⟩) 0⟩

attribute [local simp] heldAbortWire Tls.alertG SendContentOk

/-- The current engine spec permits a fatal alert at handshake sequence one
while dropping the sealed record at sequence zero. The alert is observable
before or after a flush of that record, as long as it has not been drained. -/
theorem spec_abort_drops_undrained_ciphertext :
    let effects := [TlsEngine.Effect.wire heldAbortWire, .log 80, .failed 80, .closeWrite]
    let held : TlsEngine.Endpoint := ⟨mHeld, []⟩
    let flushed : TlsEngine.Endpoint := ⟨mReleased, heldEffects⟩
    let next : TlsEngine.Endpoint := ⟨TlsEngine.erase mHeld, effects⟩
    TlsEngine.Reachable postCodec crypto postConfig held ∧
    heldEffects.head? = some (.wire heldWire) ∧
    (TlsEngine.recordTraffic postConfig mFinished 22).epoch = .handshake ∧
    (TlsEngine.recordTraffic postConfig mFinished 22).sequence = 0 ∧
    (TlsEngine.recordTraffic postConfig mReleased 21).epoch = .handshake ∧
    (TlsEngine.recordTraffic postConfig mReleased 21).sequence = 1 ∧
    (TlsEngine.recordTraffic postConfig mReleased 21).secret =
      (TlsEngine.recordTraffic postConfig mFinished 22).secret ∧
    TlsEngine.nonce postCodec crypto mReleased (TlsEngine.recordTraffic postConfig mReleased 21) info ≠
      TlsEngine.nonce postCodec crypto mFinished (TlsEngine.recordTraffic postConfig mFinished 22) info ∧
    TlsEngine.Transition postCodec crypto postConfig held (.input .flush) .silent flushed ∧
    TlsEngine.Transition postCodec crypto postConfig held (.input .internalFailure) .silent next ∧
    TlsEngine.Transition postCodec crypto postConfig flushed (.input .internalFailure) .silent next ∧
    TlsEngine.Transition postCodec crypto postConfig next .drain (.output (some (.wire heldAbortWire)))
      ⟨TlsEngine.erase mHeld, [.log 80, .failed 80, .closeWrite]⟩ := by
  dsimp only
  have beforeEpoch : (TlsEngine.recordTraffic postConfig mFinished 22).epoch = .handshake := by simp
  have beforeSeq : (TlsEngine.recordTraffic postConfig mFinished 22).sequence = 0 := by simp
  have afterEpoch : (TlsEngine.recordTraffic postConfig mReleased 21).epoch = .handshake := by simp [bumpWrite]
  have afterSeq : (TlsEngine.recordTraffic postConfig mReleased 21).sequence = 1 := by simp [bumpWrite]
  have different : TlsEngine.nonce postCodec crypto mReleased
      (TlsEngine.recordTraffic postConfig mReleased 21) info ≠ TlsEngine.nonce postCodec crypto mFinished
      (TlsEngine.recordTraffic postConfig mFinished 22) info := by
    simp only [TlsEngine.nonce, beforeEpoch, afterEpoch, beforeSeq, afterSeq]
    change Tls.recordNonce (List.replicate 12 0) 1 ≠ Tls.recordNonce (List.replicate 12 0) 0
    decide +kernel
  have sent : TlsEngine.SendRecord postCodec crypto postConfig mReleased 21
      (Tls.alertG.enc ⟨2, 80⟩) (TlsEngine.bumpWrite postConfig mReleased 21) heldAbortWire := by
    apply TlsEngine.SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [bumpWrite]
  have emptyCursor : { mReleased with outgoing := [] } = mReleased := rfl
  have heldOpen : mHeld.failed = false := by simp [bumpWrite]
  have flushedOpen : mReleased.failed = false := heldOpen
  have sameErased : TlsEngine.erase mReleased = TlsEngine.erase mHeld := rfl
  have heldAbort := TlsEngine.Abort.alert mHeld _ 80 heldAbortWire (by simp [bumpWrite]) sent
  have flushedAbort := TlsEngine.Abort.alert mReleased _ 80 heldAbortWire (by simp [bumpWrite]) (emptyCursor ▸ sent)
  have flushing : TlsEngine.Step postCodec crypto postConfig mHeld .flush mReleased heldEffects :=
    .flush mHeld heldEffects [] heldOpen (by simp) (by simp)
  refine ⟨TlsEngine.HandshakeExample.mHeld_reachable, rfl, beforeEpoch, beforeSeq,
    afterEpoch, afterSeq, ?_, different, ?_, ?_, ?_, .drain _ _ _⟩
  · simp [bumpWrite]
  · simpa only [flushedOpen, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append] using
      (TlsEngine.Transition.input _ _ [] _ _ flushing (by simp +decide [bumpWrite]))
  · simpa only [heldOpen, show (TlsEngine.erase mHeld).failed = true from rfl, Bool.not_false,
      Bool.and_self, ↓reduceIte] using
      (TlsEngine.Transition.input _ _ [] _ _ (.internalFailure _ _ _ heldOpen heldAbort)
        (by simp only [heldOpen, show (TlsEngine.erase mHeld).failed = true from rfl, Bool.not_false,
          Bool.and_self, ↓reduceIte]; decide +kernel))
  · simpa only [sameErased, flushedOpen, show (TlsEngine.erase mHeld).failed = true from rfl,
      Bool.not_false, Bool.and_self, ↓reduceIte] using
      (TlsEngine.Transition.input _ _ heldEffects _ _ (.internalFailure _ _ _ flushedOpen flushedAbort)
        (by simp only [flushedOpen, show (TlsEngine.erase mReleased).failed = true from rfl, Bool.not_false,
          Bool.and_self, ↓reduceIte]; decide +kernel))

#print axioms spec_abort_drops_undrained_ciphertext

end HeldAlert

private def receivedBytes (p : fictionet_core.piece.Piece Own) : Tls.Bytes :=
  if p.start.val ≤ p.end.val ∧ p.end.val ≤ p.bytes.length then seePayload p else []

private theorem receivedBytes_agree (p : fictionet_core.piece.Piece Own) (value : Slice U8)
    (ran : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref sliceRef p = ok value) :
    receivedBytes p = bytes value := by
  by_cases fits : p.start.val ≤ p.end.val ∧ p.end.val ≤ p.bytes.length
  · have exactRange : value.val = p.bytes.val.slice p.start.val p.end.val := by
      simp [fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref, sliceRef,
        core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv,
        fits.1, fits.2] at ran
      rw [← ran]
      exact Slice.from_val ..
    simp [receivedBytes, fits, seePayload, bytes, exactRange, List.slice]
  · have empty : value.val = [] := by
      simp [fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref, sliceRef,
        core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv, fits] at ran
      rw [← ran]
      rfl
    simp [receivedBytes, fits, bytes, empty]

private abbrev AppReader := read.Read Unit (delivery.Receive Unit)
private abbrev AppSession := Session (Connection Own (write.Write Unit AppReader)) Unit 4#usize
private abbrev AppMachine := Delivery.Endpoint Own Unit Unit Unit 4#usize 16#usize

/-- The supported connected client fixture receives a protected padded record
through public receive, advances its installed read sequence and drains the
exact unpadded application bytes. The wire starts inside an owned backing. -/
theorem protected_application_receive_witness :
    let after := RecordIntake.deliveryState config connected .Regular
    ∃ (session : AppSession) (origin next drained : AppMachine)
      (out : transport.Effect (Output (delivery.Received Own))),
      Transport.new (Output (delivery.Received Own)) 16#usize session 0#u64 = ok (some origin) ∧
      delivery.TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content
        sliceRef sliceMut fixtureAead origin ownedApplication = ok (.Taken, next) ∧
      TlsEngine.Transition codec crypto config ⟨connected, []⟩ (.input (.record (bytes paddedApplication)))
        .silent ⟨after, [.application [42, 0] false]⟩ ∧
      Transport.Insts.Fictionet_coreSourceEffect.next next = ok (some out, drained) ∧
      TransportProofs.effect (output (CloseReceive.effect receivedBytes)) out = .application [42, 0] false ∧
      ∃ retained : AppSession, ∃ traffic : record.Traffic Unit,
        next.read = .Open retained ∧ retained.state.state.state.key = .Protected (.Application false) traffic ∧
        Sequence.count traffic = 1 ∧ after.read.sequence = connected.read.sequence + 1 := by
  dsimp only
  let iv := Array.repeat 12#usize 0#u8
  let key : record.Traffic Unit := ⟨(), iv, 0#u64, .Records fixtureRecordLimit, 0#usize, false⟩
  let input := ownedApplication
  let c := connected
  let after := RecordIntake.deliveryState config c .Regular
  let raw : Tls.TLSPlaintext := ⟨23, 771, [42, 0, 23, 0, 0]⟩
  have decoded : TlsEngine.decodeRecord (bytes paddedApplication) = .ok raw := by decide +kernel
  have authKey : ReadBody.KeyAgreement codec crypto fixtureAead c c.read TlsEngine.HandshakeExample.info key :=
    ⟨rfl, rfl, rfl, rfl, fixture_opens⟩
  obtain ⟨cache, _, ticketsEmpty⟩ := setupTickets
  obtain ⟨fragments, _, fragmentEmpty⟩ := TableProofs.ok_of_spec (Reassembly.starts (alloc.vec.Vec.new U8))
  let rx : AppReader := ⟨.Protected (.Application false) key, none, .Regular, 0#u64, 0#u64,
    ⟨⟨fragments, .Plaintext⟩, false, false, false, 0#u64, 0#u64, ()⟩⟩
  let keys : exporter.Exporters := { initialExporters with normal := ⟨.Sha256, some (fixtureDigest .Sha256)⟩ }
  let session : AppSession := ⟨⟨⟨.Client, some heldHello, true, true, false⟩, keys,
    ⟨.Plaintext, false, rx, .Unavailable⟩⟩, cache⟩
  let rest : write.Write Unit AppReader → tickets.Tickets Unit 4#usize → TlsEngine.State → Prop :=
    fun direction cache state =>
      Reassembly.Held direction.state.state.receiver.fragments state.incomingFragment ∧
      cache.len.val = state.tickets.length ∧
      ∃ traffic, direction.state.key = .Protected (.Application false) traffic ∧
        Sequence.count traffic = state.read.sequence
  have live : Live view rest config session c := by
    exact ⟨rfl, congrArg some hello_view, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun h => (h rfl).elim⟩,
      fragmentEmpty, ticketsEmpty, key, rfl, authKey.count⟩
  obtain ⟨queue, queueCreated, empty⟩ := QueueProofs.new_spec
    (transport.Effect (Output (delivery.Received Own))) 16#usize
  let start : AppMachine := ⟨.Open session, 0#u64, queue, ⟨alloc.vec.Vec.new _, 0#usize⟩⟩
  have built : Transport.new (Output (delivery.Received Own)) 16#usize session 0#u64 = ok (some start) := by
    simp [Transport.new, SendCursor.new, queueCreated, start]
  have initial : Related view rest (CloseReceive.effect receivedBytes) config start ⟨c, []⟩ :=
    ⟨rfl, by decide, ⟨rfl, rfl, rfl, live⟩, [], empty, rfl, TransportProofs.cursor_starts _⟩
  obtain ⟨held⟩ := slice_borrow input (by decide) (by decide +kernel)
  have visible : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref sliceRef input =
      ok paddedApplication := by
    simp [fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref, sliceRef, input, ownedApplication,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv, backing,
      paddedApplication, List.slice]
  have range : held.wire = paddedApplication := by simpa only [Result.ok.injEq] using held.viewed.symm.trans visible
  obtain ⟨header, framed, tag, extent⟩ := padded_header
  have framedInput : read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open
      fixtureAead sliceRef start input = ok (.Body header input, start) := by
    have width : header.length.val = 5 := by have small : paddedApplication.length = 10 := rfl; omega
    simp [read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open,
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_before_server_hello,
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_header,
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_content_header,
      read.TransportSessionConnectionBWriteAReadPTOutputN.content_header_fault,
      write.TransportSessionConnectionBWritePTOutputN.receive_record_prefix,
      write.TransportSessionConnectionBWritePTOutputN.receive_compatibility,
      write.TransportSessionConnectionBWritePTOutputN.receive_envelope,
      control.TransportSessionConnectionPTOutputN.frame_record,
      control.TransportSessionConnectionPTOutputN.admit_record, Progress.reads_records,
      Transport.read_state, Transport.live_mut, start, session, rx, visible, framed,
      read.Read.header_fault, read.Read.protection, read.header_fault, read.Read.skip_before_server_hello,
      record.CIPHERTEXT_LIMIT, tag, UScalar.lt_equiv, width]
  obtain ⟨⟨verdict, edited⟩, inspected, disposition⟩ := TableProofs.ok_of_spec
    (ReadBody.inspect_regular fixtureAead rx key (.Application false) rfl _ authKey.opens paddedApplication header extent)
  have clear : ReadBody.cleartext key (ReadBody.DecryptFor codec crypto c c.read TlsEngine.HandshakeExample.info)
      paddedApplication = some [42, 0, 23, 0, 0] := rfl
  have inner : TlsEngine.splitInner [42, 0, 23, 0, 0] = some (23, [42, 0]) := by decide +kernel
  have successful : ReadBody.Ready .Regular (.Application false) 23 [42, 0] paddedApplication (verdict, edited) := by
    simpa [ReadBody.Primary, key, clear, inner] using disposition
  obtain ⟨content, rfl, selected, _, kind, size, editedSize, data⟩ := successful
  have contentFits : 5 + content.content_bytes.val ≤ edited.length := by
    change content.content_bytes.val = 2 at size
    change edited.length = 10 at editedSize
    omega
  have inspection : read.Read.inspect_body fixtureAead rx header paddedApplication = ok (.Ready content, edited) := by
    simpa only [read.Read.inspect_body, rx] using inspected
  obtain ⟨ready, payload, owned, stage, metadata, peek, payloadBytes, extracted, ownedView, readyEq⟩ := stage_owned
    fixtureAead start session rfl header input held content edited (by rw [range]; exact editedSize)
    (by rw [range, ← editedSize]; exact contentFits) (by rwa [range])
  rw [data] at payloadBytes
  have handled : read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery fixtureAead sliceRef
      sliceMut start input = ok (.Ready ready, start) := by
    simp [read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery, framedInput, stage]
  have resealed : read.Read.reseal fixtureAead rx content.opened_with edited = ok paddedApplication :=
    (ReadBody.inspect_regular_reseal fixtureAead rx _
      (by intro e t same; obtain ⟨rfl, rfl⟩ := read.ReadKey.Protected.inj same; exact authKey.opens)
      paddedApplication header extent content edited inspected).1
  have deferred : read.TransportSessionConnectionBWriteAReadPTOutputN.defer_record fixtureAead sliceRef
      sliceMut start ready = ok input := by
    rw [readyEq]
    exact ReadBody.defer_checked fixtureAead sliceRef sliceMut start session rfl input held content edited
      (by rw [range]; exact editedSize) (by simpa only [range] using resealed)
  have nativeKind : content.kind = 23#u8 := by
    change byte content.kind = byte 23#u8 at kind
    apply UScalar.eq_of_val_eq
    simpa only [byte_toNat] using congrArg UInt8.toNat kind
  have noFragment : (alloc.vec.Vec.deref fragments.buffer).val = [] :=
    List.map_eq_nil_iff.mp ((Reassembly.pending _ fragmentEmpty).2)
  have classified : delivery.Receive.classify rx.state session.state.progress ready.content.opened_with
      ready.content.kind payload = ok .Application := by
    simp [delivery.Receive.classify, handshake.Receiver.pending, handshake.Reassembly.pending,
      core.slice.Slice.is_empty, Slice.length, rx, session, metadata, nativeKind, noFragment,
      selected, delivery.Receive.classify_application, delivery.Receive.application_allowed]
    rfl
  have goodHeader : TlsEngine.Good (TlsEngine.recordChecks config c raw) := by
    simp [TlsEngine.Good, TlsEngine.recordChecks, TlsEngine.readTraffic, config, raw, show c.read.epoch = .application false from rfl]
  have regular : ¬ (config.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false) := by decide
  obtain ⟨body, checked, authenticated⟩ := ApplicationReceive.regular_record_of_inspection codec crypto config c
    fixtureAead rx key (.Application false) rfl _ authKey services paddedApplication header extent raw decoded
    goodHeader rfl (by decide +kernel) regular (fun h => (by decide : config.side ≠ .server) h.1 |>.elim)
    content edited inspected
  have authenticated : ApplicationReceive.RegularRecord codec crypto config c raw 23 [42, 0] := by
    obtain ⟨_, same, _, _, _, _, _, bytesMatch⟩ := checked
    cases read.BodyCheck.Ready.inj same
    simpa only [← bytesMatch, data, kind] using authenticated
  obtain ⟨advanced, commit, count, _, _, _, _⟩ := Delivery.commit_regular fixtureAead rx (.Application false) key rfl rfl
  let advancedRead := Delivery.endSkip { rx with key := .Protected (.Application false) advanced }
  have advance : after.read.sequence = c.read.sequence + 1 := rfl
  have storing : rest session.state.state session.tickets c →
      rest { session.state.state with state := advancedRead } session.tickets after := by
    rintro ⟨fragment, cached, _⟩
    exact ⟨fragment, cached, advanced, rfl, count.trans (by rw [advance, authKey.count])⟩
  have keySelected : ready.content.opened_with = .Regular := metadata ▸ selected
  have passing : TlsEngine.Good (TlsEngine.contentChecks codec config after 23 (bytes payload)) := by
    rw [payloadBytes]
    simp [TlsEngine.Good, TlsEngine.contentChecks, TlsEngine.appAllowed, TlsEngine.earlyAllowed, config,
      show after.incomingFragment = [] from rfl, show after.serverFinished = true from rfl]
  have auth : ApplicationReceive.RegularRecord codec crypto config c raw 23 (bytes payload) := by
    rwa [payloadBytes]
  have visibleDecoded : TlsEngine.decodeRecord (bytes held.wire) = .ok raw := range ▸ decoded
  have reading : TlsEngine.ReadsRecords config c := by
    simp [TlsEngine.ReadsRecords, show c.clientFinished = true from rfl]
  obtain ⟨result, next, ran, outcome⟩ := ApplicationReceive.regular_application_step
    (reader := sliceRef) (writer := sliceMut) (inst := fixtureAead) codec crypto
    initial session rfl reading input ready handled deferred held payload peek owned extracted ownedView
    receivedBytes_agree classified keySelected raw visibleDecoded auth passing rfl advancedRead commit storing
  cases result with
  | Taken =>
    obtain ⟨taken, final⟩ := outcome
    rw [range, payloadBytes] at taken
    rw [payloadBytes] at final
    have chosen : ∃ retained : AppSession, ∃ traffic : record.Traffic Unit,
        next.read = .Open retained ∧ retained.state.state.state.key = .Protected (.Application false) traffic ∧
        Sequence.count traffic = 1 ∧ after.read.sequence = connected.read.sequence + 1 := by
      have invariant := final.2.2.1.2
      cases status : next.read with
      | Open retained =>
        simp only [status] at invariant
        obtain ⟨_, _, _, _, _, _, tracked⟩ := invariant.2.2
        obtain ⟨_, _, traffic, installed, counted⟩ := tracked
        exact ⟨retained, traffic, rfl, installed, counted, advance⟩
      | Closed =>
        simp only [status] at invariant
        exact ((by decide : false ≠ true) invariant.2.1).elim
      | Failed =>
        simp only [status] at invariant
        exact ((by decide : false ≠ true) (congrArg TlsEngine.State.failed invariant)).elim
    obtain ⟨head, drained, _, drainedCall, move, _⟩ := TransportProofs.drain_step
      (Live view rest config) (output (CloseReceive.effect receivedBytes)) codec crypto config _ _ final
    have found := TlsEngine.Observation.output.inj (drain_head move)
    cases head with
    | none => cases found
    | some out => exact ⟨session, start, next, drained, out, built, ran,
        taken, drainedCall, Option.some.inj found, chosen⟩
  | Blocked =>
    have ordinary : TlsEngine.Deliver codec crypto config after 23 (bytes payload) after [.application (bytes payload) false] := by
      simpa [TlsEngine.earlyAllowed, config] using TlsEngine.Deliver.application (k := crypto) after (bytes payload) passing rfl
    have receive := (ApplicationReceive.regular_receive_iff codec crypto config c after raw 23 _ _ auth).mpr ordinary
    have step := TlsEngine.Step.receive c after (bytes held.wire) raw _ rfl rfl reading visibleDecoded receive
    exact (outcome.2.2 _ (.input _ _ [] _ _ step (by change 1 ≤ 16; decide))).elim
  | Handshake => exact outcome.elim

#print axioms protected_application_receive_witness

private abbrev AppSendMachine := ApplicationSend.Endpoint Own Unit Unit Unit Unit 4#usize 16#usize

private def outgoingApplication : Slice U8 := Slice.from [42#u8, 0#u8] (by scalar_tac)

/-- Run a local application send through the translated constructor, the
public application entry point and drain on the connected client fixture. -/
theorem application_send_witness :
    let owner : fictionet_core.piece.Piece Own := ⟨outgoingApplication, 0#usize, 2#usize⟩
    ∃ (session : Session (Connection Own (ApplicationSend.Directions Unit Unit)) Unit 4#usize)
      (start next drained : AppSendMachine) (buffer : record.SendBuffer) (wire : Tls.Bytes)
      (out : transport.Effect (Output Unit)),
      Transport.new (Output Unit) 16#usize session 0#u64 = ok (some start) ∧
      record.SendBuffer.new = ok buffer ∧
      send.TransportSessionConnectionBWriteAReadAReceiveSendStatePTOutputN.application
        sliceRef fixtureAead start owner buffer = ok (.Ok (), next) ∧
      TlsEngine.Transition codec crypto config ⟨connected, []⟩ (.input (.application [42, 0])) .silent
        ⟨TlsEngine.bumpWrite config connected 23, [.wire wire]⟩ ∧
      Transport.Insts.Fictionet_coreSourceEffect.next next = ok (some out, drained) ∧
      TransportProofs.effect (output fixtureEffect) out = .wire wire := by
  dsimp only
  let owner : fictionet_core.piece.Piece Own := ⟨outgoingApplication, 0#usize, 2#usize⟩
  have visible : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref sliceRef owner =
      ok outgoingApplication := by
    simp [fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref, sliceRef, owner,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv, outgoingApplication]
  let key : record.Traffic Unit := ⟨(), Array.repeat 12#usize 0#u8, 0#u64, .Records fixtureRecordLimit, 0#usize, false⟩
  obtain ⟨cache, _, size⟩ := setupTickets
  obtain ⟨fragments, _, _⟩ := TableProofs.ok_of_spec (Reassembly.starts (alloc.vec.Vec.new U8))
  let rx : read.Read Unit (delivery.Receive (send.SendState Unit)) :=
    ⟨.Plaintext, none, .Regular, 0#u64, 0#u64,
      ⟨⟨fragments, .Plaintext⟩, false, false, false, 0#u64, 0#u64, ⟨false, 0#u64, ()⟩⟩⟩
  let keys : exporter.Exporters := { initialExporters with normal := ⟨.Sha256, some (fixtureDigest .Sha256)⟩ }
  let session : Session (Connection Own (ApplicationSend.Directions Unit Unit)) Unit 4#usize :=
    ⟨⟨⟨.Client, some heldHello, true, true, false⟩, keys, ⟨.Protected key, false, rx, .Unavailable⟩⟩, cache⟩
  let rest : ApplicationSend.Directions Unit Unit → tickets.Tickets Unit 4#usize → TlsEngine.State → Prop :=
    fun tx table c => table.len.val = c.tickets.length ∧ tx.early = .Unavailable ∧
      ∃ installed, tx.key = .Protected installed ∧ Sequence.count installed = c.write.sequence
  have live : Live view rest config session connected := by
    exact ⟨rfl, congrArg some hello_view, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun h => (h rfl).elim⟩, size, rfl, key, rfl, rfl⟩
  obtain ⟨queue, made, held⟩ := QueueProofs.new_spec (transport.Effect (Output Unit)) 16#usize
  let start : AppSendMachine := ⟨.Open session, 0#u64, queue, ⟨alloc.vec.Vec.new _, 0#usize⟩⟩
  have built : Transport.new (Output Unit) 16#usize session 0#u64 = ok (some start) := by
    simp [Transport.new, made, SendCursor.new, start]
  have rep : Related view rest fixtureEffect config start ⟨connected, []⟩ :=
    ⟨rfl, by decide, ⟨rfl, rfl, rfl, live⟩, [], held, rfl, TransportProofs.cursor_starts _⟩
  have admit : ApplicationSend.Admission codec config session.state connected := by
    refine ⟨rfl, rfl, rfl, ?_, rfl, ?_⟩
    · simp [session, show connected.earlyOffered = false from rfl]
    · rfl
  have cipher : Alerts.DirectionRep codec crypto fixtureAead
      (ApplicationSend.selectedKey session.state.state) connected (TlsEngine.recordTraffic config connected 23) :=
    ⟨TlsEngine.HandshakeExample.info, by decide, rfl, rfl, rfl, rfl, rfl, fixture_seals⟩
  have keeps : ∀ prior after table, rest prior table connected →
      ApplicationSend.Advanced .Regular (bytes outgoingApplication) connected prior after →
      rest after table (ApplicationSend.target config connected .Regular (bytes outgoingApplication)) := by
    rintro prior after table ⟨cache, early, installed, regular, counted⟩
      ⟨old, next, selected, nonce, _, _, _, _, rfl⟩
    have same : old = installed := by simpa [ApplicationSend.selectedKey, early, regular] using selected.symm
    subst old
    refine ⟨cache, by simp [ApplicationSend.replaceKey, early], next, by simp [ApplicationSend.replaceKey, early], ?_⟩
    exact nonce.trans (by rw [counted]; rfl)
  have oneLive (s : Session (Connection Own (ApplicationSend.Directions Unit Unit)) Unit 4#usize)
      (status : start.read = .Open s ∨ start.read = .Closed s) : s = session := by
    rcases status with same | impossible
    · exact (ReadState.Open.inj same).symm
    · cases impossible
  have aead : TlsEngine.AeadServicesOk crypto := supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨buffer, created, room⟩ := TableProofs.ok_of_spec ApplicationSend.buffer_starts
  have verified := ApplicationSend.send_step codec crypto fixtureAead services aead rep .Regular
    (fun s h => by rw [oneLive s h]; exact admit) (fun s h => by rw [oneLive s h]; exact cipher)
    sliceRef owner outgoingApplication visible buffer room keeps
  let d := TlsEngine.bumpWrite config connected 23
  let wire : Tls.Bytes := [23, 3, 3, 0, 3, 42, 0, 23]
  have recordLegal : TlsEngine.SendRecord codec crypto config connected 23 [42, 0] d wire := by
    apply TlsEngine.SendRecord.encrypted connected 23 [42, 0] 0 TlsEngine.HandshakeExample.info [42, 0, 23]
    all_goals first | rfl | decide +kernel | simp [TlsEngine.SendContentOk]
  have appLegal : TlsEngine.appAllowed config connected true := by
    exact ⟨fun _ => rfl, rfl, rfl⟩
  have legal : TlsEngine.Transition codec crypto config ⟨connected, []⟩ (.input (.application [42, 0])) .silent
      ⟨d, [.wire wire]⟩ := by
    exact .input _ _ _ _ _ (.application _ _ _ _ rfl rfl rfl appLegal recordLegal rfl) (by decide)
  rcases verified with ⟨next, final, ran, step, related⟩ | ⟨_, refused⟩
  · have shape : ∃ wire, final = ⟨d, [.wire wire]⟩ := by
      cases step with
      | input _ _ _ _ _ moved _ =>
        cases moved with
        | application _ _ _ _ _ _ _ record _ =>
          cases record with
          | plain _ _ bad _ _ _ => exact (bad rfl).elim
          | encrypted => exact ⟨_, rfl⟩
    obtain ⟨actualWire, rfl⟩ := shape
    obtain ⟨value, drained, _, drainedCall, observed, _⟩ := TransportProofs.drain_step
      (Live view rest config) (output fixtureEffect) codec crypto config next _ related
    have observedWire := TlsEngine.Observation.output.inj (drain_head observed)
    cases value with
    | none => cases observedWire
    | some out => exact ⟨session, start, next, drained, buffer, actualWire, out,
        built, created, ran, step, drainedCall, Option.some.inj observedWire⟩
  · exact (refused _ legal).elim

#print axioms application_send_witness

private def earlySendConfig : TlsEngine.Config :=
  { config with psks := [{ TlsEngine.HandshakeExample.externalPsk with earlyLimit := 2 }] }

private def earlySendHello : Tls.ClientHello :=
  { pskHello with extensions := some [⟨43, [2, 3, 4]⟩, ⟨45, [1, 0]⟩, ⟨42, []⟩,
      ⟨41, TlsEngine.HandshakeExample.offeredBytes⟩] }

private abbrev earlySendCodec := TlsEngine.HandshakeExample.pskCodec

private def earlySendState : TlsEngine.State :=
  { phase := .answerHello, hello := some earlySendHello, firstHello := some earlySendHello,
    earlyOffered := true, earlySuite := 0x1301, earlyWrite := some ⟨.early, List.replicate 32 0, 0⟩,
    earlyExporterMaster := List.replicate 32 0, randomCounter := 2,
    transcript := earlySendCodec.encode (.clientHello earlySendHello) }

private def largerApplication : Slice U8 := Slice.from [42#u8, 0#u8, 1#u8] (by scalar_tac)

private abbrev AppSendSession := Session (Connection Own (ApplicationSend.Directions Unit Unit)) Unit 4#usize

/-- At two octets of remaining PSK allowance, an over-budget send returns both
owners and preserves the endpoint. The same endpoint takes a two-octet send
and consumes one early nonce while leaving its regular write key untouched. -/
theorem early_application_send_witness :
    let fits : fictionet_core.piece.Piece Own := ⟨outgoingApplication, 0#usize, 2#usize⟩
    let large : fictionet_core.piece.Piece Own := ⟨largerApplication, 0#usize, 3#usize⟩
    ∃ (session : AppSendSession) (start next : AppSendMachine) (buffer : record.SendBuffer)
      (target : TlsEngine.Endpoint),
      Transport.new (Output Unit) 16#usize session 0#u64 = ok (some start) ∧
      record.SendBuffer.new = ok buffer ∧
      send.TransportSessionConnectionBWriteAReadAReceiveSendStatePTOutputN.early_application
        sliceRef fixtureAead start large buffer = ok (.Err (large, buffer), start) ∧
      (∀ d, ¬ TlsEngine.Transition earlySendCodec crypto earlySendConfig ⟨earlySendState, []⟩
        (.input (.earlyApplication [42, 0, 1])) .silent d) ∧
      send.TransportSessionConnectionBWriteAReadAReceiveSendStatePTOutputN.early_application
        sliceRef fixtureAead start fits buffer = ok (.Ok (), next) ∧
      TlsEngine.Transition earlySendCodec crypto earlySendConfig ⟨earlySendState, []⟩
        (.input (.earlyApplication [42, 0])) .silent target ∧
      ∃ (live : AppSendSession) (key : record.Traffic Unit), next.read = .Open live ∧
        live.state.state.key = .Plaintext ∧ live.state.state.early = .Offered key ∧ Sequence.count key = 1 ∧
        live.state.state.state.state.handshake.early_sent_bytes.val = 2 := by
  dsimp only
  let c := earlySendState
  let cfg := earlySendConfig
  let w := earlySendCodec
  let owner : fictionet_core.piece.Piece Own := ⟨outgoingApplication, 0#usize, 2#usize⟩
  let large : fictionet_core.piece.Piece Own := ⟨largerApplication, 0#usize, 3#usize⟩
  have seesSmall : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref sliceRef owner =
      ok outgoingApplication := by
    simp [fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref, sliceRef, owner,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv, outgoingApplication]
  have seesLarge : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref sliceRef large =
      ok largerApplication := by
    simp [fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref, sliceRef, large,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv, largerApplication]
  let key : record.Traffic Unit := ⟨(), Array.repeat 12#usize 0#u8, 0#u64, .Records fixtureRecordLimit, 0#usize, false⟩
  let hello := holdHello earlySendHello (by decide +kernel)
  have first : view hello = w.encode (.clientHello earlySendHello) := by decide +kernel
  obtain ⟨cache, _, _⟩ := setupTickets
  obtain ⟨fragments, _, _⟩ := TableProofs.ok_of_spec (Reassembly.starts (alloc.vec.Vec.new U8))
  let rx : read.Read Unit (delivery.Receive (send.SendState Unit)) :=
    ⟨.Plaintext, none, .Regular, 0#u64, 0#u64,
      ⟨⟨fragments, .Plaintext⟩, false, false, false, 0#u64, 2#u64, ⟨false, 0#u64, ()⟩⟩⟩
  let keys : exporter.Exporters := { initialExporters with early := ⟨.Sha256, some (fixtureDigest .Sha256)⟩ }
  let session : AppSendSession := ⟨⟨⟨.Client, some hello, false, false, false⟩, keys,
    ⟨.Plaintext, false, rx, .Offered key⟩⟩, cache⟩
  let rest : ApplicationSend.Directions Unit Unit → tickets.Tickets Unit 4#usize → TlsEngine.State → Prop :=
    fun tx _ s => tx.key = .Plaintext ∧ tx.state.state.handshake.early_sent_bytes.val = s.earlySent ∧
      ∃ key, tx.early = .Offered key ∧ some (Sequence.count key) = s.earlyWrite.map TlsEngine.Traffic.sequence
  have live : Live view rest cfg session c := by
    exact ⟨rfl, congrArg some first, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, fun h => Bool.noConfusion h, fun _ => rfl⟩, rfl, rfl, key, rfl, rfl⟩
  obtain ⟨queue, made, held⟩ := QueueProofs.new_spec (transport.Effect (Output Unit)) 16#usize
  let start : AppSendMachine := ⟨.Open session, 0#u64, queue, ⟨alloc.vec.Vec.new _, 0#usize⟩⟩
  have built : Transport.new (Output Unit) 16#usize session 0#u64 = ok (some start) := by
    simp [Transport.new, made, SendCursor.new, start]
  have rel : Related view rest fixtureEffect cfg start ⟨c, []⟩ :=
    ⟨rfl, by decide, ⟨rfl, rfl, rfl, live⟩, [], held, rfl, TransportProofs.cursor_starts _⟩
  have allowed : TlsEngine.earlyAllowed cfg c true := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have budget : TlsEngine.earlyLimit w cfg c = 2 := rfl
  have base : ApplicationSend.Admission w cfg session.state c := by
    refine ⟨rfl, rfl, rfl, ?_, rfl, budget.symm⟩
    exact ⟨fun _ => ⟨allowed.2.1, allowed.2.2.1, allowed.2.2.2.1, allowed.2.2.2.2.1⟩, fun _ no => by cases no⟩
  have cipher : Alerts.DirectionRep w crypto fixtureAead
      (ApplicationSend.selectedKey session.state.state) c (TlsEngine.recordTraffic cfg c 23) :=
    ⟨TlsEngine.HandshakeExample.info, by decide, rfl, rfl, rfl, rfl, rfl, fixture_seals⟩
  have oneLive (s : AppSendSession) (seen : start.read = .Open s ∨ start.read = .Closed s) : s = session := by
    rcases seen with same | impossible
    · exact (ReadState.Open.inj same).symm
    · cases impossible
  have keeps (data : Tls.Bytes) : ∀ before after cache, rest before cache c →
      ApplicationSend.Advanced .Early data c before after → rest after cache (ApplicationSend.target cfg c .Early data) := by
    rintro before after cache ⟨regular, priorCount, installed, offered, counted⟩
      ⟨old, updated, selected, bumped, _, _, _, _, sent, size, rfl⟩
    have same : old = installed := by simpa only [ApplicationSend.selectedKey, offered, record.WriteKey.Protected.injEq] using selected.symm
    subst old
    have count : Sequence.count installed = 0 := Option.some.inj counted
    refine ⟨?_, size, updated, ?_, ?_⟩
    · simpa only [ApplicationSend.counted, ApplicationSend.replaceKey, offered] using regular
    · simp only [ApplicationSend.counted, ApplicationSend.replaceKey, offered]
    · exact congrArg some (bumped.trans (by rw [count]; rfl))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, aead, _, records, _, _⟩ :=
    TlsEngine.HandshakeExample.pskSupported
  obtain ⟨buffer, created, room⟩ := TableProofs.ok_of_spec ApplicationSend.buffer_starts
  have checked (owner : fictionet_core.piece.Piece Own) (payload : Slice U8)
      (seen : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref sliceRef owner = ok payload) :=
    ApplicationSend.send_step w crypto fixtureAead records aead rel .Early
      (fun s h => by rw [oneLive s h]; exact base) (fun s h => by rw [oneLive s h]; exact cipher)
      sliceRef owner payload seen buffer room (keeps (bytes payload))
  have refuse d : ¬ TlsEngine.Transition w crypto cfg ⟨c, []⟩
      (.input (.earlyApplication [42, 0, 1])) .silent d := by
    intro move
    cases move with
    | input _ _ _ _ _ step _ =>
      cases step with
      | earlyApplication _ _ _ _ _ _ _ count _ _ =>
        rw [budget] at count
        exact (by decide : ¬ 3 ≤ 2) count
  have rejected := checked large largerApplication seesLarge
  have callRefused : _ := match rejected with
    | Or.inl ⟨_, _, _, move, _⟩ => (refuse _ move).elim
    | Or.inr ⟨call, _⟩ => call
  let d := ApplicationSend.target cfg c .Early [42, 0]
  let wire : Tls.Bytes := [23, 3, 3, 0, 3, 42, 0, 23]
  have sealed : TlsEngine.SendRecord w crypto cfg c 23 [42, 0] (TlsEngine.bumpWrite cfg c 23) wire := by
    apply TlsEngine.SendRecord.encrypted c 23 [42, 0] 0 TlsEngine.HandshakeExample.info [42, 0, 23]
    all_goals first | rfl | decide +kernel | simp [TlsEngine.SendContentOk]
  have legal : TlsEngine.Transition w crypto cfg ⟨c, []⟩ (.input (.earlyApplication [42, 0])) .silent
      ⟨d, [.wire wire]⟩ :=
    .input _ _ [] _ _ (.earlyApplication _ _ _ _ rfl rfl rfl allowed (by rw [budget]; decide) sealed rfl) (by decide)
  rcases checked owner outgoingApplication seesSmall with ⟨next, target, ran, step, related⟩ | ⟨_, refused⟩
  · have targetState : target.connection = d := by
      cases step with
      | input _ _ _ _ _ moved _ =>
        cases moved with
        | earlyApplication _ _ _ _ _ _ _ _ sent _ =>
          cases sent with
          | plain _ _ invalid _ _ _ => exact (invalid rfl).elim
          | encrypted => rfl
    have retained : ∃ (live : AppSendSession) (key : record.Traffic Unit), next.read = .Open live ∧
        live.state.state.key = .Plaintext ∧ live.state.state.early = .Offered key ∧ Sequence.count key = 1 ∧
        live.state.state.state.state.handshake.early_sent_bytes.val = 2 := by
      have live := related.2.2.1.2
      cases status : next.read with
      | Open session =>
        simp only [status, targetState] at live
        obtain ⟨_, _, _, _, _, _, _, _, regular, size, installed, early, count⟩ := live
        exact ⟨session, installed, rfl, regular, early, Option.some.inj count, size⟩
      | Closed =>
        simp only [status, targetState] at live
        exact Bool.noConfusion live.2.1
      | Failed =>
        have erased : d = TlsEngine.erase d := by simpa only [status, targetState] using live
        exact Bool.noConfusion (congrArg TlsEngine.State.failed erased)
    exact ⟨session, start, next, buffer, target, built, created, callRefused, refuse, ran, step, retained⟩
  · exact (refused _ legal).elim

#print axioms early_application_send_witness

/-- A provisioned external PSK has no ticket field imposing a 32-bit byte
bound. The raw spec can enable an early send that crosses the Rust counter's
representable range, so raw refusal requires an explicit engine limit. -/
theorem spec_early_application_at_counter_limit (sent : Nat) (next : sent + 1 = 2 ^ 64) :
    let cfg : TlsEngine.Config :=
      { config with psks := [{ TlsEngine.HandshakeExample.externalPsk with earlyLimit := sent + 1 }] }
    let c := { earlySendState with earlySent := sent }
    ∃ d, TlsEngine.Transition earlySendCodec crypto cfg ⟨c, []⟩
      (.input (.earlyApplication [42])) .silent d ∧ d.connection.earlySent = 2 ^ 64 := by
  dsimp only
  let cfg : TlsEngine.Config :=
    { config with psks := [{ TlsEngine.HandshakeExample.externalPsk with earlyLimit := sent + 1 }] }
  let c := { earlySendState with earlySent := sent }
  let wire : Tls.Bytes := [23, 3, 3, 0, 2, 42, 23]
  have sealed : TlsEngine.SendRecord earlySendCodec crypto cfg c 23 [42]
      (TlsEngine.bumpWrite cfg c 23) wire := by
    refine .encrypted c 23 [42] 0 TlsEngine.HandshakeExample.info [42, 23] rfl ?_ (by decide)
      ?_ ?_ (by decide) (by decide) rfl (by decide) (by simp [TlsEngine.SendContentOk])
    · change TlsEngine.Epoch.early ≠ .plaintext
      decide
    · change 0 < (2 : Nat) ^ 64
      decide
    · change 2 < 16777216
      decide
  have permission : TlsEngine.earlyAllowed cfg c true := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have budget : c.earlySent + [42].length ≤ TlsEngine.earlyLimit earlySendCodec cfg c := by
    exact Nat.le_refl (sent + 1)
  let d := ApplicationSend.target cfg c .Early [42]
  have legal : TlsEngine.Transition earlySendCodec crypto cfg ⟨c, []⟩
      (.input (.earlyApplication [42])) .silent ⟨d, [.wire wire]⟩ := by
    refine .input _ _ [] _ _ (.earlyApplication _ _ _ _ rfl rfl rfl permission budget sealed rfl) ?_
    change 1 ≤ 16
    decide
  exact ⟨_, legal, next⟩

#print axioms spec_early_application_at_counter_limit

private def protectedCloseWire : Slice U8 :=
  Slice.from [23#u8, 3#u8, 3#u8, 0#u8, 4#u8, 1#u8, 0#u8, 21#u8, 0#u8] (by scalar_tac)

/-- Authenticate a padded close_notify with the connected client's read key.
The translated call consumes the nonce, closes the read half and leaves both
notifications in order. -/
theorem protected_close_receive_witness :
    let wire : fictionet_core.piece.Piece Own := ⟨protectedCloseWire, 0#usize, 9#usize⟩
    let target : TlsEngine.Endpoint :=
      ⟨CloseReceive.closed (RecordIntake.deliveryState config connected .Regular), CloseReceive.effects⟩
    ∃ (session retained : AppSession) (start next : AppMachine)
      (traffic : record.Traffic Unit),
      Transport.new (Output (delivery.Received Own)) 16#usize session 0#u64 = ok (some start) ∧
      delivery.TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content
        sliceRef sliceMut fixtureAead start wire = ok (.Taken, next) ∧
      TlsEngine.Transition codec crypto config ⟨connected, []⟩
        (.input (.record (bytes protectedCloseWire))) .silent target ∧
      QueueProofs.Holds next.output [.Protocol (.Protocol (.PeerAlert 0#u8)), .Protocol (.Protocol .CleanEnd)] ∧
      next.read = .Closed retained ∧ retained.state.state.state.key = .Protected (.Application false) traffic ∧
      Sequence.count traffic = 1 := by
  dsimp only
  let wire : fictionet_core.piece.Piece Own := ⟨protectedCloseWire, 0#usize, 9#usize⟩
  let raw : Tls.TLSPlaintext := ⟨23, 771, [1, 0, 21, 0]⟩
  let header : record.Header := ⟨23#u8, 771#u16, 4#usize⟩
  let content : read.RecordContent := ⟨21#u8, 2#usize, .Application false, .Regular⟩
  let iv := Array.repeat 12#usize 0#u8
  let key : record.Traffic Unit := ⟨(), iv, 0#u64, .Records fixtureRecordLimit, 0#usize, false⟩
  let after := RecordIntake.deliveryState config connected .Regular
  obtain ⟨cache, _, ticketsEmpty⟩ := setupTickets
  obtain ⟨fragments, _, fragmentEmpty⟩ := TableProofs.ok_of_spec (Reassembly.starts (alloc.vec.Vec.new U8))
  let rx : AppReader := ⟨.Protected (.Application false) key, none, .Regular, 0#u64, 0#u64,
    ⟨⟨fragments, .Plaintext⟩, false, false, false, 0#u64, 0#u64, ()⟩⟩
  let keys : exporter.Exporters := { initialExporters with normal := ⟨.Sha256, some (fixtureDigest .Sha256)⟩ }
  let session : AppSession := ⟨⟨⟨.Client, some heldHello, true, true, false⟩, keys,
    ⟨.Plaintext, false, rx, .Unavailable⟩⟩, cache⟩
  let rest : write.Write Unit AppReader → tickets.Tickets Unit 4#usize → TlsEngine.State → Prop :=
    fun dir cache c => Reassembly.Held dir.state.state.receiver.fragments c.incomingFragment ∧
      cache.len.val = c.tickets.length ∧ ∃ traffic,
        dir.state.key = .Protected (.Application false) traffic ∧ Sequence.count traffic = c.read.sequence
  have rel : Live view rest config session connected := by
    exact ⟨rfl, congrArg some hello_view, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun h => (h rfl).elim⟩,
      fragmentEmpty, ticketsEmpty, key, rfl, rfl⟩
  obtain ⟨queue, queueCreated, holds⟩ := QueueProofs.new_spec
    (transport.Effect (Output (delivery.Received Own))) 16#usize
  let start : AppMachine := ⟨.Open session, 0#u64, queue, ⟨alloc.vec.Vec.new _, 0#usize⟩⟩
  have built : Transport.new (Output (delivery.Received Own)) 16#usize session 0#u64 = ok (some start) := by
    simp [Transport.new, SendCursor.new, queueCreated, start]
  have opened : start.read = .Open session := rfl
  have rep : Related view rest (CloseReceive.effect receivedBytes) config start ⟨connected, []⟩ :=
    ⟨rfl, by decide, ⟨rfl, rfl, rfl, rel⟩, [], holds, rfl, TransportProofs.cursor_starts _⟩
  have visible : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref sliceRef wire =
      ok protectedCloseWire := by
    simp [fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref, sliceRef, wire,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv, protectedCloseWire]
  have decoded : TlsEngine.decodeRecord (bytes protectedCloseWire) = .ok raw := by decide +kernel
  have framed : record.decode protectedCloseWire = ok (.Ok header) := by
    obtain ⟨parsed, ran, agrees, width⟩ := TableProofs.ok_of_spec (decode_agrees protectedCloseWire)
    rw [decoded] at agrees
    cases parsed with
    | Err error => cases error <;> simp [frame] at agrees
    | Ok result =>
      have fields := Except.ok.inj agrees
      have kind := (ReadHeader.kind_eq result 23#u8).mp (congrArg Tls.TLSPlaintext.ctype fields)
      have v := congrArg (fun frame : Tls.TLSPlaintext => frame.legacyRecordVersion.toNat) fields
      change (UInt16.ofNat result.version.val).toNat = 771 at v
      have version : result.version = 771#u16 := UScalar.eq_of_val_eq
        (by simpa [UInt16.toNat_ofNat, Nat.mod_eq_of_lt result.version.lt_succ_max] using v)
      have size : result.length = 4#usize := UScalar.eq_of_val_eq (width result rfl)
      have equal : result = header := by cases result; simp_all [header]
      simpa only [equal] using ran
  have framedInput : read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open
      fixtureAead sliceRef start wire = ok (.Body header wire, start) := by
    simp [read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open,
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_before_server_hello,
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_header,
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_content_header,
      read.TransportSessionConnectionBWriteAReadPTOutputN.content_header_fault,
      write.TransportSessionConnectionBWritePTOutputN.receive_record_prefix,
      write.TransportSessionConnectionBWritePTOutputN.receive_compatibility,
      write.TransportSessionConnectionBWritePTOutputN.receive_envelope,
      control.TransportSessionConnectionPTOutputN.frame_record,
      control.TransportSessionConnectionPTOutputN.admit_record, Progress.reads_records,
      Transport.read_state, Transport.live_mut, start, session, rx, visible, framed, header,
      read.Read.header_fault, read.Read.protection, read.header_fault, read.Read.skip_before_server_hello,
      record.CIPHERTEXT_LIMIT]
  obtain ⟨⟨verdict, edited⟩, openedBody, disposition⟩ := TableProofs.ok_of_spec
    (ReadBody.inspect_regular fixtureAead rx key (.Application false) rfl _ fixture_opens protectedCloseWire header rfl)
  have openedBytes : ReadBody.cleartext key (fun _ _ wire => some wire) protectedCloseWire = some [1, 0, 21, 0] := rfl
  have inner : TlsEngine.splitInner [1, 0, 21, 0] = some (21, [1, 0]) := by decide +kernel
  have success : ReadBody.Ready .Regular (.Application false) 21 [1, 0] protectedCloseWire (verdict, edited) := by
    simpa [ReadBody.Primary, key, openedBytes, inner] using disposition
  obtain ⟨seen, rfl, selection, epoch, tag, size, editedSize, contents⟩ := success
  have exactContent : seen = content := by
    have kind := (ReadHeader.kind_eq ⟨seen.kind, 771#u16, 2#usize⟩ 21#u8).mp tag
    have width : seen.content_bytes = 2#usize := UScalar.eq_of_val_eq size
    cases seen
    simp_all only [content]
  subst seen
  have checked : read.Read.inspect_body fixtureAead rx header protectedCloseWire = ok (.Ready content, edited) := by
    simpa only [read.Read.inspect_body, rx] using openedBody
  obtain ⟨borrow⟩ := slice_borrow wire (by decide) (by decide +kernel)
  have range : borrow.wire = protectedCloseWire := by
    simpa only [Result.ok.injEq] using borrow.viewed.symm.trans visible
  obtain ⟨ready, payload, _, prepared, metadata, peeked, data, _, _, readyEq⟩ := stage_owned
    fixtureAead start session opened header wire borrow content edited (by rw [range]; exact editedSize)
    (by rw [range]; decide +kernel) (by rwa [range])
  have staged : read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery fixtureAead
      sliceRef sliceMut start wire = ok (.Ready ready, start) := by
    simp [read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery, framedInput, prepared]
  have resealed : read.Read.reseal fixtureAead rx content.opened_with edited = ok protectedCloseWire :=
    (ReadBody.inspect_regular_reseal fixtureAead rx _
      (by intro e t same; obtain ⟨rfl, rfl⟩ := read.ReadKey.Protected.inj same; exact fixture_opens)
      protectedCloseWire header rfl content edited openedBody).1
  have deferred : read.TransportSessionConnectionBWriteAReadPTOutputN.defer_record fixtureAead sliceRef
      sliceMut start ready = ok wire := by
    rw [readyEq]
    exact ReadBody.defer_checked fixtureAead sliceRef sliceMut start session opened wire borrow content edited
      (by rw [range]; exact editedSize) (by simpa only [range] using resealed)
  have shape : payload.val = [1#u8, 0#u8] := by
    have octets : bytes payload = [1, 0] := data.trans contents
    exact (List.map_inj_right fun _ _ eq => UScalar.eq_of_val_eq
      (by simpa only [byte_toNat] using congrArg UInt8.toNat eq)).mp octets
  have reading : TlsEngine.ReadsRecords config connected := by
    simp [TlsEngine.ReadsRecords, show connected.clientFinished = true from rfl]
  have authenticated : ApplicationReceive.RegularRecord codec crypto config connected raw 21 [1, 0] := by
    refine ⟨rfl, ?_, by decide +kernel, by decide +kernel, by decide,
      fun h => (by decide : config.side ≠ .server) h.1 |>.elim,
      TlsEngine.HandshakeExample.info, [1, 0, 21, 0], rfl, rfl, by decide, by decide +kernel⟩
    simp [TlsEngine.Good, TlsEngine.recordChecks, TlsEngine.readTraffic, config, raw,
      show connected.read.epoch = .application false from rfl]
  obtain ⟨advanced, commit, count, _, _, _, _⟩ := Delivery.commit_regular fixtureAead rx (.Application false) key rfl rfl
  let nextRx := Delivery.endSkip { rx with key := .Protected (.Application false) advanced }
  have keep : rest session.state.state session.tickets connected →
      rest { session.state.state with state := nextRx } session.tickets (CloseReceive.closed after) := by
    rintro ⟨fragment, cached, _⟩
    exact ⟨fragment, cached, advanced, rfl, count⟩
  have empty : (alloc.vec.Vec.deref fragments.buffer).val = [] :=
    List.map_eq_nil_iff.mp ((Reassembly.pending _ fragmentEmpty).2)
  have classified := Delivery.classify_close rx.state session.state.progress ready.content.opened_with payload 1#u8 shape empty
  have kind : ready.content.kind = 21#u8 := metadata ▸ rfl
  rw [← kind] at classified
  obtain ⟨next, delivered, closed, _, _, queued⟩ := Delivery.deliver_close (reader := sliceRef) (writer := sliceMut)
    ready session opened payload peeked classified nextRx (by simpa only [metadata] using commit)
    [] holds (by decide) (Control.output_room rep 2#usize)
  obtain ⟨result, next', ran, outcome⟩ := ApplicationReceive.regular_close_step
    (reader := sliceRef) (writer := sliceMut) (inst := fixtureAead) codec crypto rep session opened reading
    wire protectedCloseWire ready staged deferred
    raw 1#u8 payload decoded peeked shape kind (metadata ▸ rfl) authenticated nextRx commit rfl empty keep
  have exactRun : delivery.TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content
      sliceRef sliceMut fixtureAead start wire = ok (.Taken, next) := by
    simp [delivery.TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content, staged, delivered]
  have equal : result = .Taken ∧ next' = next := by
    simpa only [Result.ok.injEq, Prod.mk.injEq] using ran.symm.trans exactRun
  rw [equal.1, equal.2] at outcome
  obtain ⟨target, takes, _⟩ := outcome
  have unique : target = ⟨CloseReceive.closed after, CloseReceive.effects⟩ := by
    cases takes with
    | input _ _ _ _ _ moved _ =>
      cases moved with
      | ignored _ invalid =>
        have active : connected.failed = false ∧ connected.readClosed = false := ⟨rfl, rfl⟩
        simp [active.1, active.2] at invalid
      | malformedRecord _ _ _ _ _ _ _ bad _ => rw [decoded] at bad; contradiction
      | receive _ _ observed _ _ _ _ parsed received =>
        cases Except.ok.inj (parsed.symm.trans decoded)
        have deliver := (ApplicationReceive.regular_receive_iff codec crypto config _ _ _ _ _ _ authenticated).mp received
        obtain ⟨rfl, rfl⟩ := CloseReceive.close_delivery_exact codec crypto config after _ 1 _ rfl deliver
        rfl
  subst target
  let retained : AppSession := { session with state := { session.state with state :=
    { session.state.state with state := nextRx } } }
  exact ⟨session, retained, start, next, advanced, built, exactRun, takes,
    queued, closed, rfl, count⟩

#print axioms protected_close_receive_witness

private abbrev EarlyAlertSession := Session (Connection Own (write.Write Bool (read.Read Bool Unit))) Unit 4#usize
private abbrev EarlyAlertMachine := ReadHeader.Endpoint Own Bool Unit Unit Unit 4#usize 16#usize
private def earlyAlertConfig : TlsEngine.Config := { config with side := .server }
private def earlyAlertState : TlsEngine.State :=
  let initial := (TlsEngine.initial earlyAlertConfig).connection
  { initial with
    phase := .serverAuth
    suite := 0x1301
    earlyOffered := true
    earlyAccepted := true
    earlyRead := some ⟨.early, [], 0⟩ }
private noncomputable def earlyAlertCrypto : TlsEngine.Crypto :=
  { crypto with aeadOpen := fun _ _ _ _ _ => none }

/-- A staged server with accepted early data processes a padded alert
rejected by its installed early key. Public translated intake takes the
bad_record_mac termination. -/
theorem early_bad_mac_receive_witness :
    let wire : fictionet_core.piece.Piece Own := ⟨ReadBody.alertWire, 0#usize, 9#usize⟩
    ∃ (session : EarlyAlertSession) (start next : EarlyAlertMachine)
      (frame : Tls.Bytes),
      Transport.new (Output Unit) 16#usize session 0#u64 = ok (some start) ∧
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery ReadBody.trialAead
        sliceRef sliceMut start wire = ok (.Taken, next) ∧
      next.read = .Failed ∧
      TlsEngine.Transition codec earlyAlertCrypto earlyAlertConfig ⟨earlyAlertState, []⟩
        (.input (.record (bytes ReadBody.alertWire))) .silent
        ⟨TlsEngine.erase earlyAlertState, [.wire frame, .log 20, .failed 20, .closeWrite]⟩ := by
  dsimp only
  let wire : fictionet_core.piece.Piece Own := ⟨ReadBody.alertWire, 0#usize, 9#usize⟩
  let raw : Tls.TLSPlaintext := ⟨23, 771, [1, 0, 21, 0]⟩
  let spec : TlsEngine.Endpoint := ⟨earlyAlertState, []⟩
  obtain ⟨rx, header, result, accepts, earlyKey, framed, inspected, fatal, _⟩ := ReadBody.early_bad_mac_witness
  obtain ⟨cache, _, empty⟩ := setupTickets
  let session : EarlyAlertSession := ⟨⟨⟨.Server, none, false, false, false⟩, initialExporters,
    ⟨.Plaintext, false, rx, .Unavailable⟩⟩, cache⟩
  let rest : write.Write Bool (read.Read Bool Unit) → tickets.Tickets Unit 4#usize → TlsEngine.State → Prop :=
    fun state cache c => cache.len.val = c.tickets.length ∧
      (state.state.early = .Accepted ↔ c.earlyAccepted = true) ∧ state.state.early_key.isSome = c.earlyRead.isSome
  obtain ⟨queue, createdQueue, holds⟩ := QueueProofs.new_spec (transport.Effect (Output Unit)) 16#usize
  let start : EarlyAlertMachine := ⟨.Open session, 0#u64, queue, ⟨alloc.vec.Vec.new _, 0#usize⟩⟩
  have built : Transport.new (Output Unit) 16#usize session 0#u64 = ok (some start) := by
    simp [Transport.new, SendCursor.new, createdQueue, start]
  have rep : Related view rest fixtureEffect earlyAlertConfig start spec :=
    ⟨rfl, by decide, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, fun h => (Bool.noConfusion h), fun h => (h rfl).elim⟩,
      empty, ⟨fun _ => rfl, fun _ => accepts⟩, earlyKey⟩, [], holds, rfl, TransportProofs.cursor_starts _⟩
  have viewed : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref sliceRef wire =
      ok ReadBody.alertWire := by
    simp [fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref, sliceRef, wire,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv, ReadBody.alertWire]
  have decoded : TlsEngine.decodeRecord (bytes ReadBody.alertWire) = .ok raw := by decide +kernel
  obtain ⟨observed, ran, agrees, measured⟩ := TableProofs.ok_of_spec (decode_agrees ReadBody.alertWire)
  have parsed : observed = .Ok header := by simpa only [Result.ok.injEq] using ran.symm.trans framed
  subst observed
  have kind : header.kind = 23#u8 := (ReadHeader.kind_eq _ _).mp
    (congrArg Tls.TLSPlaintext.ctype (Except.ok.inj (agrees.trans decoded)))
  have width : header.length = 4#usize := UScalar.eq_of_val_eq (measured _ rfl)
  have intake : read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open
      ReadBody.trialAead sliceRef start wire = ok (.Body header wire, start) := by
    simp [read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open,
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_before_server_hello,
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_header,
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_content_header,
      read.TransportSessionConnectionBWriteAReadPTOutputN.content_header_fault,
      write.TransportSessionConnectionBWritePTOutputN.receive_record_prefix,
      write.TransportSessionConnectionBWritePTOutputN.receive_compatibility,
      write.TransportSessionConnectionBWritePTOutputN.receive_envelope,
      control.TransportSessionConnectionPTOutputN.frame_record,
      control.TransportSessionConnectionPTOutputN.admit_record, Progress.reads_records,
      Transport.read_state, Transport.live_mut, start, session, viewed, framed,
      read.Read.header_fault, read.Read.protection, read.header_fault, read.Read.skip_before_server_hello,
      accepts, earlyKey, kind, width, record.CIPHERTEXT_LIMIT]
  have aead : TlsEngine.AeadServicesOk earlyAlertCrypto :=
    supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have recordServices : TlsEngine.RecordServicesOk codec earlyAlertCrypto :=
    ⟨services.recordBytes, services.header, services.expandLength, services.hashLength,
      services.hmacLength, services.nonceParameters, services.suiteHash⟩
  obtain ⟨next, out, abort, transition, related⟩ := Alerts.abort_agrees codec earlyAlertCrypto
    recordServices aead ReadBody.trialAead 20#u8 rep rfl (by rfl)
  have effects : ∃ frame, out = [.wire frame, .log 20, .failed 20, .closeWrite] := by
    cases transition with
    | alert _ _ frame _ _ => exact ⟨frame, rfl⟩
    | closed _ closed => exact (Bool.noConfusion closed)
    | exhausted _ protected_ _ => exact (protected_ rfl).elim
  obtain ⟨sent, rfl⟩ := effects
  have failed : next.read = .Failed := by
    have phase := related.2.2.1.2
    cases status : next.read with
    | Failed => rfl
    | Open | Closed => simp only [status] at phase; cases phase.1
  have checks : TlsEngine.Good (TlsEngine.recordChecks earlyAlertConfig earlyAlertState raw) := by
    simp [TlsEngine.Good, TlsEngine.recordChecks, TlsEngine.readTraffic, earlyAlertConfig, earlyAlertState,
      TlsEngine.initial, raw]
  have neverSkip : ¬ TlsEngine.Skippable earlyAlertConfig earlyAlertState raw := fun possible =>
    Bool.noConfusion possible.2.2.1
  have received := TlsEngine.ReceiveRecord.badMac (w := codec) (k := earlyAlertCrypto) (cfg := earlyAlertConfig)
    earlyAlertState _ raw TlsEngine.HandshakeExample.info _ checks rfl rfl (by decide) neverSkip rfl transition
  have step := TlsEngine.Step.receive earlyAlertState _ (bytes ReadBody.alertWire) raw _ rfl rfl
    (by intro h; cases h.1) decoded received
  have moved : TlsEngine.Transition codec earlyAlertCrypto earlyAlertConfig spec
      (.input (.record (bytes ReadBody.alertWire))) .silent
      ⟨TlsEngine.erase earlyAlertState, [.wire sent, .log 20, .failed 20, .closeWrite]⟩ :=
    .input _ _ [] _ _ step (by change 4 ≤ 16; decide)
  obtain ⟨borrow⟩ := slice_borrow wire (by decide) (by decide +kernel)
  have range : borrow.wire = ReadBody.alertWire := by
    simpa only [Result.ok.injEq] using borrow.viewed.symm.trans viewed
  refine ⟨session, start, next, sent, built, ?_, failed, moved⟩
  change read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery
    ReadBody.trialAead sliceRef sliceMut start wire = _
  rw [read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery, intake]
  simp only [bind_ok]
  change read.TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body
    ReadBody.trialAead sliceRef sliceMut start header wire = _
  simp only [read.TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body,
    Transport.read_state, bind_ok]
  rw [show start.read = .Open session from rfl]
  rw [borrow.borrowed]
  simp only [bind_ok]
  rw [range]
  cases result with
  | mk verdict edited =>
    dsimp only at fatal
    subst verdict
    change read.Read.inspect_body ReadBody.trialAead session.state.state.state header ReadBody.alertWire = _ at inspected
    simp (config := { zeta := true }) [inspected,
      read.TransportSessionConnectionBWriteAReadPTOutputN.reject_checked_body, abort]

#print axioms early_bad_mac_receive_witness

/-- The engine checks still permit a reserved CertificateVerify algorithm
when its symbolic crypto provider accepts it. RFC 8701 section 3.1 forbids
that selection independently of the verification provider. -/
theorem grease_certificate_verify_passes_engine_checks :
    Tls.IsGrease 0x0a0a ∧
    TlsEngine.Good (TlsEngine.handshakeChecks codec crypto config
      TlsEngine.HandshakeExample.afterCertificate .server (.certificateVerify ⟨0x0a0a, [1]⟩)) := by
  refine ⟨by decide +kernel, ?_⟩
  have legal := TlsEngine.HandshakeExample.receiveChecks.2.2.2.1
  simpa [TlsEngine.handshakeChecks, TlsEngine.nextPhase, TlsEngine.HandshakeExample.afterCertificate,
    TlsEngine.messageChecks, TlsEngine.cvChecks,
    TlsEngine.HandshakeExample.verify, TlsEngine.HandshakeExample.crypto,
    TlsEngine.legacySignature, TlsEngine.unallocatedSignature] using legal

private def skipConfig : TlsEngine.Config := { config with side := .server, earlySkipLimit := 1 }

private def skipping : TlsEngine.State := { phase := .answerHello, earlyOffered := true }

/-- Exercise the translated early-data rule at the exact skip budget. The
staged server has rejected early data and has yet to send ServerHello. -/
theorem rejected_early_record_witness :
    ∃ (start next : HeaderMachine) (target : TlsEngine.Endpoint),
      read.TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open noInstalledKey sliceRef
        start ⟨applicationWire, 0#usize, 6#usize⟩ = ok (.Taken, next) ∧
      TlsEngine.Transition codec crypto skipConfig ⟨skipping, []⟩
        (.input (.record (bytes applicationWire))) .silent target := by
  obtain ⟨tickets, _, _⟩ := setupTickets
  let rest : HeaderState → fictionet_engine_tls.tickets.Tickets Unit 4#usize → TlsEngine.State → Prop :=
    fun _ _ c => c.nowMs = 0
  let session : HeaderSession := ⟨⟨⟨.Server, none, false, false, false⟩, initialExporters,
    ⟨.Plaintext, false, ⟨.Plaintext, none, .SkipBeforeServerHello, 0#u64, 1#u64, ()⟩, .Unavailable⟩⟩, tickets⟩
  let tracked := ReadHeader.ReadRest skipConfig (EarlySkip.SkipRest skipConfig rest)
  have projection : ReadHeader.ReadProjection skipConfig session.state.state.state skipping := by
    refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · intro _ _ equal; cases equal
    · intro _ exists_; cases exists_
    · constructor
      · intro h; cases h
      · intro h; cases h.2.1
    · constructor
      · intro _
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl, .inl rfl⟩, rfl⟩
      · intro _; rfl
    · constructor
      · intro h; cases h
      · intro h; cases h.2
  have live : Live view tracked skipConfig session skipping := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, projection, rfl, rfl, rfl⟩
    · intro h; cases h
    · intro h; exact (h rfl).elim
  obtain ⟨queue, _, empty⟩ := QueueProofs.new_spec (transport.Effect (Output Unit)) 16#usize
  let start : HeaderMachine := ⟨.Open session, 0#u64, queue, ⟨alloc.vec.Vec.new _, 0#usize⟩⟩
  have rep : Related view tracked fixtureEffect skipConfig start ⟨skipping, []⟩ :=
    ⟨rfl, by decide, ⟨rfl, rfl, rfl, live⟩, [], empty, rfl, TransportProofs.cursor_starts _⟩
  let wire : fictionet_core.piece.Piece Own := ⟨applicationWire, 0#usize, 6#usize⟩
  have visible : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref sliceRef wire =
      ok applicationWire := by
    simp [fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref, sliceRef, wire,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv, applicationWire]
  let raw : Tls.TLSPlaintext := ⟨23, 771, [42]⟩
  have decoded : TlsEngine.decodeRecord (bytes applicationWire) = .ok raw := by decide +kernel
  have reads : TlsEngine.ReadsRecords skipConfig skipping := fun h => by cases h.1
  have eligible : TlsEngine.Skippable skipConfig skipping raw := ⟨rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩
  have discards : TlsEngine.ReceiveRecord codec crypto skipConfig skipping raw
      { skipping with earlySkipped := 1 } [] := .skip _ _ eligible (by decide) (.inl rfl) (by decide)
  have legal := Receive.received (spec := ⟨skipping, []⟩) rfl rfl reads decoded discards (by decide)
  have aead : TlsEngine.AeadServicesOk crypto :=
    supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨result, next, ran, checked⟩ := EarlySkip.receive_before_open_step codec crypto services aead
    noInstalledKey rep (fun _ _ _ _ same => same) (by rfl) sliceRef wire applicationWire visible
  cases result with
  | Taken =>
    obtain ⟨target, moved, _⟩ := checked
    exact ⟨start, next, target, ran, moved⟩
  | Blocked => exact (checked.2.2 _ legal).elim
  | Body header _ =>
    obtain ⟨_, _, _, _, _, _, _, parsed, _, later⟩ := checked
    have same := Except.ok.inj (parsed.symm.trans decoded)
    rw [same] at later
    exact (later ⟨eligible, rfl⟩).elim

/-- Feed the compatibility record through the translated prefix after the
fixture's first ClientHello. The Rust transport is unchanged. -/
theorem incoming_ccs_witness :
    ∃ (sess : WriteSession) (start : AlertMachine) (input : fictionet_core.piece.Piece Own)
      (target : TlsEngine.Endpoint),
      Transport.new (Output Unit) 16#usize sess 0#u64 = ok (some start) ∧
      fictionet_core.piece.Piece.new sliceRef ccsSlice = ok input ∧
      write.TransportSessionConnectionBWritePTOutputN.receive_record_prefix noInstalledKey sliceRef start input =
        ok (.Taken, start) ∧
      TlsEngine.Transition codec crypto config ⟨afterHello, []⟩ (.input (.record (bytes ccsSlice)))
        .silent target := by
  let rest : write.Write Empty Unit → tickets.Tickets Unit 4#usize → TlsEngine.State → Prop :=
    fun _ cache c => cache.len.val = c.tickets.length
  obtain ⟨cache, _, empty⟩ := setupTickets
  obtain ⟨queue, built, pending⟩ := QueueProofs.new_spec (transport.Effect (Output Unit)) 16#usize
  let sess : WriteSession := ⟨⟨⟨.Client, some heldHello, false, false, false⟩, initialExporters,
    ⟨.Plaintext, false, (), .Unavailable⟩⟩, cache⟩
  let start : AlertMachine := ⟨.Open sess, 0#u64, queue, ⟨alloc.vec.Vec.new _, 0#usize⟩⟩
  have live : Live view rest config sess afterHello := by
    refine ⟨rfl, congrArg some hello_view, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, empty⟩
    · intro impossible; cases impossible
    · intro impossible; exact (impossible rfl).elim
  have rep : Related view rest fixtureEffect config start ⟨afterHello, []⟩ :=
    ⟨rfl, by decide, ⟨rfl, rfl, rfl, live⟩, [], pending, rfl, TransportProofs.cursor_starts _⟩
  let input : fictionet_core.piece.Piece Own := ⟨ccsSlice, 0#usize, 6#usize⟩
  have size : Slice.len ccsSlice = 6#usize := by decide +kernel
  have inputRan : fictionet_core.piece.Piece.new sliceRef ccsSlice = ok input := by
    simp [fictionet_core.piece.Piece.new, sliceRef, input, size]
  have held : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref sliceRef input =
      ok ccsSlice := by
    simp [fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref, sliceRef, input,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv,
      ccsSlice, CCS_RECORD]
  have decoded : ∃ header, record.decode ccsSlice = ok (.Ok header) ∧ header.kind = 20#u8 := by
    obtain ⟨parsed, ran, agrees, _⟩ := TableProofs.ok_of_spec (decode_agrees ccsSlice)
    have raw : TlsEngine.decodeRecord (bytes ccsSlice) = .ok ⟨20, 771, [1]⟩ := by decide +kernel
    rw [raw] at agrees
    cases parsed with
    | Err problem => cases problem <;> simp [frame] at agrees
    | Ok header =>
      have kind := congrArg Tls.TLSPlaintext.ctype (Except.ok.inj agrees)
      have value := congrArg UInt8.toNat kind
      simp only [byte_toNat] at value
      exact ⟨header, ran, UScalar.eq_of_val_eq value⟩
  obtain ⟨header, decoded, ccs⟩ := decoded
  have valid : write.TransportSessionConnectionBWritePTOutputN.valid_peer_ccs noInstalledKey start ccsSlice =
      ok true := by
    obtain ⟨flag, ran, check⟩ := TableProofs.ok_of_spec (Receive.checks_ccs noInstalledKey ccsSlice rep rfl rfl)
    rw [ran, check.mpr ⟨⟨rfl, rfl⟩, by decide +kernel⟩]
  have taken : write.TransportSessionConnectionBWritePTOutputN.receive_record_prefix noInstalledKey sliceRef start input =
      ok (.Taken, start) := by
    simp [write.TransportSessionConnectionBWritePTOutputN.receive_record_prefix,
      write.TransportSessionConnectionBWritePTOutputN.receive_envelope,
      write.TransportSessionConnectionBWritePTOutputN.receive_compatibility,
      TransportSessionConnectionPTOutputN.frame_record, TransportSessionConnectionPTOutputN.admit_record,
      Transport.read_state, Progress.reads_records, start, sess, held, decoded, ccs, valid]
  have aead : TlsEngine.AeadServicesOk crypto :=
    supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨result, next, ran, checked⟩ := Receive.receive_record_prefix_step codec crypto services aead
    noInstalledKey rep (by rfl) sliceRef input ccsSlice held
  rw [taken] at ran
  simp only [Result.ok.injEq, Prod.mk.injEq] at ran
  obtain ⟨resultEq, nextEq⟩ := ran
  subst result
  subst next
  have capacity : ¬ 16#usize < 6#usize := by decide
  exact ⟨sess, start, input, _, by simp [Transport.new, capacity, start, built, SendCursor.new],
    inputRan, taken, checked.choose_spec.1⟩

/-- From the translated constructors, an oversized record takes the fatal
transition. Draining exposes the record_overflow alert before termination
and the write-close marker. -/
theorem initial_overflow_record_witness :
    ∃ (sess : WriteSession) (initial next drained : AlertMachine)
      (input : fictionet_core.piece.Piece Own) (out : transport.Effect (Output Unit)),
      Transport.new (Output Unit) 16#usize sess 0#u64 = ok (some initial) ∧
      fictionet_core.piece.Piece.new sliceRef overflowWire = ok input ∧
      write.TransportSessionConnectionBWritePTOutputN.receive_envelope noInstalledKey sliceRef initial input =
        ok (.Taken, next) ∧
      Transport.Insts.Fictionet_coreSourceEffect.next next = ok (some out, drained) ∧
      TransportProofs.effect (output fixtureEffect) out = .wire [21, 3, 3, 0, 2, 2, 22] := by
  let rest : write.Write Empty Unit → tickets.Tickets Unit 4#usize → TlsEngine.State → Prop :=
    fun out cache c => out.canceled = c.writeCanceled ∧ cache.len.val = c.tickets.length
  obtain ⟨cache, _, empty⟩ := setupTickets
  let sess : WriteSession := ⟨⟨⟨.Client, none, false, false, false⟩, initialExporters,
    ⟨.Plaintext, false, (), .Unavailable⟩⟩, cache⟩
  let c := (TlsEngine.initial config).connection
  have live : Live view rest config sess c := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, rfl, empty⟩
    · intro impossible; cases impossible
    · intro impossible; exact (impossible rfl).elim
  obtain ⟨initial, built, initialRead, related⟩ := TransportProofs.transport_starts (N := 16#usize)
    (Live view rest config) (output fixtureEffect) config sess 0#u64 rfl rfl (by decide) live
  let wire : Tls.Bytes := [21, 3, 3, 0, 2, 2, 22]
  let target : TlsEngine.Endpoint := ⟨TlsEngine.erase c, [.wire wire, .log 22, .failed 22, .closeWrite]⟩
  have decoded : TlsEngine.decodeRecord (bytes overflowWire) = .error 22 := by decide +kernel
  have legal : TlsEngine.Transition codec crypto config (TlsEngine.initial config)
      (.input (.record (bytes overflowWire))) .silent target := by
    apply TlsEngine.Transition.input _ _ _ _ (.record (bytes overflowWire))
    · have reads : TlsEngine.ReadsRecords config c := by
        intro impossible
        cases impossible.2.1
      have sent : TlsEngine.SendRecord codec crypto config { c with outgoing := [] } 21
            (Tls.alertG.enc ⟨2, 22⟩) c wire :=
        .plain c 21 _ 0x0303 rfl (by decide) (by decide) (Or.inl rfl)
          (by simp [TlsEngine.SendContentOk, Tls.alertG])
      exact .malformedRecord c _ _ 22 _ rfl rfl reads decoded (.alert c c 22 wire rfl sent)
    · decide
  let input : fictionet_core.piece.Piece Own := ⟨overflowWire, 0#usize, 5#usize⟩
  have inputRan : fictionet_core.piece.Piece.new sliceRef overflowWire = ok input := by
    have size : Slice.len overflowWire = 5#usize := by
      apply UScalar.eq_of_val_eq
      simp [overflowWire]
    simp [fictionet_core.piece.Piece.new, sliceRef, input, size]
  have visible : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref sliceRef input =
      ok overflowWire := by
    simp [fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref, sliceRef, input,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv, overflowWire]
  have aead : TlsEngine.AeadServicesOk crypto :=
    supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨result, next, ran, checked⟩ := Alerts.receive_envelope_step codec crypto services aead
    noInstalledKey related (by rw [initialRead]; rfl) sliceRef input overflowWire visible
  cases result with
  | Blocked => exact (checked.2.2 _ legal).elim
  | Body =>
    have contradiction := checked.2.2.2.2.2.2
    rw [decoded] at contradiction
    cases contradiction
  | Taken =>
    obtain ⟨final, moved, relatedNext⟩ := checked
    have exactTarget : final = target := by
      cases moved with
      | input _ _ _ _ _ step _ =>
        cases step with
        | receive _ _ _ _ _ _ _ success _ => rw [decoded] at success; contradiction
        | ignored _ dead => simp at dead
        | malformedRecord _ _ code _ _ _ _ failed aborting =>
          have eq : code = 22 := Except.error.inj (failed.symm.trans decoded)
          subst code
          cases aborting with
          | alert _ _ _ _ sent =>
            cases sent with
            | plain version _ _ _ validVersion _ =>
              rcases validVersion with same | ⟨_, _, badType, _⟩
              · subst version
                rfl
              · cases badType
            | encrypted => contradiction
          | closed => contradiction
          | exhausted =>
            have protected_ : (TlsEngine.recordTraffic config c 21).epoch ≠ .plaintext := by assumption
            exact (protected_ rfl).elim
    subst final
    obtain ⟨value, drained, _, pop, step, _⟩ := TransportProofs.drain_step
      (Live view rest config) (output fixtureEffect) codec crypto config next target relatedNext
    have observed := TlsEngine.Observation.output.inj (drain_head step)
    cases value with
    | none => cases observed
    | some out => exact ⟨sess, initial, next, drained, input, out, built, inputRan, ran, pop,
        Option.some.inj observed⟩

end TlsRust.Control
