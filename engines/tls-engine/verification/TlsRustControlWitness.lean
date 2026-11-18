import TlsRustControl
import Timers

open Aeneas Aeneas.Std Result
open fictionet_engine_tls control transport
open TlsEngine.HandshakeExample (afterHello clientHello codec config crypto supported)

namespace TlsRust.Control

private abbrev Own := Slice U8
private abbrev LiveSession := Session (Connection Own Unit) Unit 4#usize
private abbrev Machine := Transport LiveSession (Output Unit) 16#usize

private def view : fictionet_core.byte_stream.octets.Octets Own → Tls.Bytes
  | .Range p => ((p.bytes.val.drop p.start.val).take (p.end.val - p.start.val)).map byte
  | .Short p => (p.octets.val.take p.len.val).map byte

private def fixtureEffect (_ : Unit) : TlsEngine.Effect := .closeWrite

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
  let sess : LiveSession := ⟨⟨p, ()⟩, t⟩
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

private def helloWire : Own :=
  Slice.from ((codec.encode (.clientHello clientHello)).map
    (fun x => U8.ofNat x.toNat (by have := x.toBitVec.isLt; exact Nat.le_of_lt_succ this)))
    (by
      rw [List.length_map, TlsEngine.HandshakeExample.codec_encode]
      have hs : (TlsEngine.HandshakeExample.encode (.clientHello clientHello)).length ≤ 16384 :=
        by decide +kernel
      exact hs.trans (by scalar_tac))

private def heldHello : fictionet_core.byte_stream.octets.Octets Own :=
  .Range ⟨helloWire, 0#usize, Slice.len helloWire⟩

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
  let sess : LiveSession := ⟨⟨⟨.Client, some heldHello, false, false, false⟩, ()⟩, t⟩
  obtain ⟨initial, _, read, clock, held⟩ := queueStart sess
  let rest : Unit → tickets.Tickets Unit 4#usize → TlsEngine.State → Prop :=
    fun _ cache c => cache.len.val = c.tickets.length
  have rep : Related view rest fixtureEffect config initial ⟨afterHello, []⟩ := by
    refine ⟨rfl, by decide, ⟨by rw [clock]; rfl, ?_⟩, [], held, rfl⟩
    rw [read]
    refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_⟩
    · change some (view heldHello) = some _
      rw [hello_view]
      rfl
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

end TlsRust.Control
