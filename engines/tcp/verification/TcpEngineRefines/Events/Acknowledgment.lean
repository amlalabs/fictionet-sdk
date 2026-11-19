import TcpEngineRefines.Events.Keeps
import TcpEngineRefines.Decorate

/-! # The bare ACK (RFC 9293 section 3.10.7.4)

`acknowledgment_spec`: the translated `acknowledgment` builds the spec's
`acknowledgment t`: `<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>` with the
advertised window, no options and no text. `emit_acknowledgment_mid`
stages it in the middle of an event. The delayed-ACK timer (`poll`), the
challenge ACK of RFC 5961 (`challenge`) and the ACK of an unacceptable
segment (`acknowledge`) all send it.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

theorem flags_ack : flags (0#u8 ||| fictionet_proto_tcp.tcp.flags.ACK) =
    { syn := false, fin := false, rst := false, psh := false, ack := true, urg := false } := by
  unfold fictionet_proto_tcp.tcp.flags.ACK
  decide

theorem lift_or_ack : (lift (0#u8 ||| fictionet_proto_tcp.tcp.flags.ACK) : Result U8) =
    ok (0#u8 ||| fictionet_proto_tcp.tcp.flags.ACK) := rfl

/-- RFC 9293 section 3.10.7.4: the translated bare ACK is the spec's. -/
theorem acknowledgment_spec (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (scale : t.receiveScale ≤ 14) :
    ∃ seg, rules.Tcp.acknowledgment W.asRef W.asMut W.clone W.services s = ok seg ∧
      effect W.view (.Segment seg) = TcpSpec.acknowledgment t := by
  obtain ⟨i, hi, hiv⟩ := wire_spos _ _ r.sndNext
  obtain ⟨i1, hi1, hi1v⟩ := wire_rpos _ _ r.rcvNext
  obtain ⟨i2, hi2, hi2v⟩ := advertised_spec r scale
  have le : i2.val ≤ 65535 := by
    rw [hi2v]; unfold TcpSpec.advertised; omega
  have hw : (i2 &&& 65535#u64).val = i2.val := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 16) (by omega)
  let blank : types.SackBlock := { left := 0#u32, right := 0#u32 }
  let sk := Array.repeat 4#usize blank
  let o : types.Options :=
    { mss := none
      window_scale := none
      timestamps := none
      sack_permitted := false
      sack := sk
      sack_len := 0#u8 }
  let short : byte_stream.octets.Short := { len := 0#usize, octets := Array.repeat 64#usize 0#u8 }
  let e : byte_stream.octets.Octets B := .Short short
  let pl : types.Payload B := { first := e, second := e }
  let fl := 0#u8 ||| fictionet_proto_tcp.tcp.flags.ACK
  let wn : U16 := UScalar.cast .U16 (i2 &&& 65535#u64)
  let seg : types.Segment B :=
    { seq := i
      ack := i1
      flags := fl
      window := wn
      urgent := 0#u16
      options := o
      payload := pl }
  refine ⟨seg, ?_, ?_⟩
  · unfold rules.Tcp.acknowledgment rules.message types.Options.absent types.Payload.empty
      byte_stream.octets.Short.new
    simp only [hi, hi1, hi2, bind_ok, lift]
    rfl
  · have hwn : half wn = UInt16.ofNat (TcpSpec.advertised t) := by
      rw [cast16 _ (by rw [hw]; exact le), hw, hi2v]
    simp only [effect, segment, seg, o, pl, e, short, fl, hwn, TcpSpec.acknowledgment,
      TcpSpec.message, flags_ack, hiv, hi1v, options, payload, octets]
    simp [half]

theorem acknowledgment_built (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (scale : t.receiveScale ≤ 14) (seg : types.Segment B)
    (h : rules.Tcp.acknowledgment W.asRef W.asMut W.clone W.services s = ok seg) :
    Built W.view seg := by
  obtain ⟨i, hi, _⟩ := wire_spos _ _ r.sndNext
  obtain ⟨a, ha, _⟩ := wire_rpos _ _ r.rcvNext
  obtain ⟨w, hw, _⟩ := advertised_spec r scale
  simp only [rules.Tcp.acknowledgment, hi, ha, hw, bind_ok, types.Options.absent,
    types.Payload.empty, byte_stream.octets.Short.new, rules.message, lift] at h
  have hs := Result.ok_injective h
  cases hs
  simp [Built, Raw, PayloadExact, OctetsProofs.length, payload, octets]

/-- The bare ACK, staged in the middle of an event. -/
theorem emit_acknowledgment_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (scale : t.receiveScale ≤ 14) (room : fx.length < 24) :
    ∃ s', rules.Tcp.emit_acknowledgment W.asRef W.asMut W.clone W.services s = ok s' ∧
      s'.tcb = s.tcb ∧ Mid W s' a t rel (fx ++ [TcpSpec.acknowledgment t]) := by
  obtain ⟨seg, hseg, hv⟩ := acknowledgment_spec W s mid.body.tcb scale
  obtain ⟨s', hp, ht, m⟩ := push_fx_mid W mid (.Segment seg) room
    (by intro p h; cases h; exact acknowledgment_built W s mid.body.tcb scale seg hseg)
  refine ⟨s', ?_, ht, ?_⟩
  · unfold rules.Tcp.emit_acknowledgment rules.Tcp.emit
    rw [hseg, bind_ok]
    exact hp
  · rw [← hv]; exact m

#print axioms acknowledgment_spec
#print axioms emit_acknowledgment_mid

end TcpEngineRefines
