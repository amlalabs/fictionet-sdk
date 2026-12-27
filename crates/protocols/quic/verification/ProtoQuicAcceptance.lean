import RfcAcceptance
import QuicProofs.Lemmas.CodecRfc
import QuicProofs.Top.FrameRfc
import QuicProofs.Lemmas.WriterRfc
import QuicProofs.Top.ParamRfc
import QuicProofs.Top.FrameReject
import QuicProofs.Top.IntegerRfc
import QuicProofs.Top.PacketRfc
import QuicProofs.Lemmas.PacketSplit
import QuicProofs.Top.PacketBits
import QuicProofs.Top.FrameFields
import QuicProofs.Top.FrameWriteRfc
import QuicProofs.Top.IntegerMeaning
import QuicProofs.Top.ParamWriteRfc
import Quic.Facts.Wire
import Quic.Facts.PacketWire
import QuicProofs.Top.RttRfc
import Quic.Spec.Recovery
import Quic.Facts.Core

/-! # RFC acceptance: the QUIC codec

The top theorems of `crates/protocols/quic` (`QuicCodecRfc`), each checked by
`#rfc_acceptance` against the QUIC RFC spec (`rfc/quic`: `Quic.Spec.Core`,
and the shared integer of `WireVarint` it uses): a witness that meets its
hypotheses, and a refutation with one translated function broken, on one
concrete input the RFC spec decides. The coverage list at the end names
the rules of the spec, each with the theorem that covers it or
"not covered". The crate's RFC 9002 RTT estimator and probe timers
(`src/rtt.rs`, `QuicRttRfc`) are checked the same way against the recovery
rules of the spec (`Quic.Spec.Recovery`). See `core/verification/README.md`, "The
RFC acceptance test". -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic

namespace QuicAcceptance

/-- A slice of octets. -/
def sl (l : List U8) (h : l.length ≤ 4294967295 := by decide) : Slice U8 :=
  Slice.from l (by have := h; scalar_tac)

/-- A reader over the one octet 0x25, the one-octet encoding of 37
(RFC 9000 Appendix A.1). -/
def r37 : quic.wire.Reader := quic.wire.Reader.mk (sl [37#u8]) 0#usize 1#usize

/-- A reader over nothing. -/
def r0 : quic.wire.Reader := quic.wire.Reader.mk (sl []) 0#usize 0#usize

#rfc_acceptance QuicCodecRfc.varint_read_rfc
  (witness := ⟨r0, by simp [r0], by simp [r0, sl, Slice.length], trivial⟩)
  (mutant quic.wire.Reader.varint := fun r => ok (.Err .Cut, r))
  (refutes := fun claim => by
    have h := claim r37 (by simp [r37]) (by simp [r37, sl, Slice.length])
    rw [spec_ok] at h
    obtain ⟨_, hd⟩ := h.2.2.2
    simp [r37, sl, Wire.Varint.decode, Wire.Varint.width, Wire.Octet.toByte] at hd
    revert hd
    decide)
  (pin := 16882315597870546971)

#rfc_acceptance QuicCodecRfc.varint_new_rfc
  (witness := ⟨0#u64, trivial⟩)
  (mutant quic.varint.VarInt.new := fun x => ok (.Ok (quic.varint.VarInt.mk x 8#u8)))
  (refutes := fun claim => by
    have h := claim 0#u64
    rw [spec_ok] at h
    simp [QuicSpec.varintMinLen, Wire.Varint.minWidth, Wire.Varint.minTag] at h)
  (pin := 581162272836414223)

/-- A reader over the one octet 0x01, a PING frame (RFC 9000 section 19.2). -/
def rPing : quic.wire.Reader := quic.wire.Reader.mk (sl [1#u8]) 0#usize 1#usize

#rfc_acceptance QuicFrameRfc.frame_read_rfc
  (witness := ⟨r0, by simp [r0], by simp [r0, sl, Slice.length], trivial⟩)
  (mutant quic.Frame.Insts.Fictionet_proto_quicQuicWireWire.read_from :=
    fun r => ok (.Ok .Ping, r))
  (refutes := fun claim => by
    have h := claim rPing (by simp [rPing]) (by simp [rPing, sl, Slice.length])
    rw [spec_ok] at h
    obtain ⟨_, F, hfw, -⟩ := h.2.2.2
    obtain ⟨t, tb, body, hrest⟩ := hfw
    have hbs := hrest.1
    obtain ⟨k, hk, -⟩ := hrest.2.1
    simp at hbs
    rw [hbs.1] at hk
    simp at hk)
  (pin := 11421629764890653298)

/-- A writer with room for one octet. -/
def w1 : quic.wire.Writer := quic.wire.Writer.mk (sl [0#u8]) 0#usize

/-- A writer with no room. -/
def w0 : quic.wire.Writer := quic.wire.Writer.mk (sl []) 0#usize

#rfc_acceptance QuicWriterRfc.varint_write_rfc
  (witness := ⟨w0, quic.varint.VarInt.mk 0#u64 1#u8, by simp [w0, sl, Slice.length], trivial⟩)
  (mutant quic.wire.Writer.varint := fun w _ => ok (.Err (.Shape .Size), w, fun x => x))
  (refutes := fun claim => by
    have h := claim w1 (quic.varint.VarInt.mk 37#u64 1#u8) (by simp [w1, sl, Slice.length])
    rw [spec_ok] at h
    obtain ⟨-, -, hor⟩ := h
    rcases hor with h | h
    · exact h ⟨[37], by decide, by decide⟩
    · simp [w1, sl, Slice.length] at h)
  (pin := 1045364412746167130)

#rfc_acceptance QuicParamRfc.param_read_rfc
  (witness := ⟨r0, by simp [r0], by simp [r0, sl, Slice.length], trivial⟩)
  (mutant quic.TransportParameter.Insts.Fictionet_proto_quicQuicWireWire.read_from :=
    fun r => ok (.Ok (quic.TransportParameter.mk (quic.varint.VarInt.mk 0#u64 1#u8) 1#u8
      (.Bytes (fictionet_codec.parse.Span.mk 0#usize 0#usize))), r))
  (refutes := fun claim => by
    have h := claim r0 (by simp [r0]) (by simp [r0, sl, Slice.length])
    rw [spec_ok] at h
    obtain ⟨_, V, hd, -⟩ := h.2.2.2
    have := QuicSpec.parameter_nonempty hd
    simp at this)
  (pin := 11807520005327423471)

/-- A reader over the one octet 0x1f, a Frame Type RFC 9000 does not define
(12.4, Table 3: types 0x00 to 0x1e). -/
def r31 : quic.wire.Reader := quic.wire.Reader.mk (sl [31#u8]) 0#usize 1#usize

/-- Named unpacking of a frame prefix on the wire (`NoFrameAt` negation). -/
private structure FrameAtHead (bs : QuicSpec.Bytes) where
  f : QuicSpec.Frame
  enc : QuicSpec.Bytes
  rest : QuicSpec.Bytes
  eq : bs = enc ++ rest
  t : Nat
  tb : QuicSpec.Bytes
  body : QuicSpec.Bytes
  encEq : enc = tb ++ body
  tEnc : QuicSpec.VarintEnc t tb
  bodyEnc : QuicSpec.BodyEnc (rest = []) f t body

private theorem frameAtHead_of {bs : QuicSpec.Bytes}
    (h : ∃ f m enc rest, bs = enc ++ rest ∧ QuicSpec.FrameWire (rest = []) f m enc) :
    Nonempty (FrameAtHead bs) := by
  unfold QuicSpec.FrameWire at h
  casesm* ∃ _, _
  casesm* _ ∧ _
  casesm* ∃ _, _
  casesm* _ ∧ _
  exact ⟨{
    f := _, enc := _, rest := _, eq := (by assumption), t := _, tb := _, body := _,
    encEq := (by assumption), tEnc := (by assumption), bodyEnc := (by assumption)
  }⟩

/-- No frame starts with the type 0x1f. -/
theorem none31 : QuicSpec.NoFrameAt
    (List.map (fun b : U8 => (⟨b.bv⟩ : UInt8))
      ((r31.bytes.val.drop r31.at.val).take (r31.end.val - r31.at.val))) := by
  have hw : List.map (fun b : U8 => (⟨b.bv⟩ : UInt8))
      ((r31.bytes.val.drop r31.at.val).take (r31.end.val - r31.at.val)) = [31] := by
    simp [r31, sl]
  rw [hw]
  refine ⟨by simp, ?_⟩
  intro houter
  obtain ⟨fh⟩ := frameAtHead_of houter
  have heq := fh.eq
  rw [fh.encEq] at heq
  obtain ⟨k, hk, hv, hval⟩ := fh.tEnc
  have hb := fh.bodyEnc
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hk1 : 2 ^ k.val ≥ 1 := Nat.one_le_two_pow
  have htb : fh.tb.length = 1 := by omega
  obtain ⟨x, htb_eq⟩ : ∃ x, fh.tb = [x] := List.length_eq_one_iff.mp htb
  rw [htb_eq] at heq hk hval
  simp only [List.cons_append, List.nil_append] at heq
  have hx : x = 31 := (List.cons.inj heq).1.symm
  have hk0 : k.val = 0 := by
    have : 2 ^ k.val = 1 := by rw [← hk]; rfl
    exact Nat.pow_eq_one.mp this |>.resolve_left (by decide)
  subst hx
  have h31 : Wire.Varint.value ([31] : List UInt8) = 31 := by decide
  have ht : fh.t = 31 := by
    rw [h31, hk0] at hval
    simpa using hval.symm
  rw [ht] at hb
  have := QuicSpec.WireProofs.body_kind hb
  generalize fh.f = f at this
  cases f <;> simp [QuicSpec.WireProofs.frameKind, QuicSpec.WireProofs.kindOfType] at this

#rfc_acceptance QuicFrameReject.frame_read_rejects_rfc
  (witness := by exists r31, (by simp [r31]), (by simp [r31, sl, Slice.length]), none31)
  (mutant quic.Frame.Insts.Fictionet_proto_quicQuicWireWire.read_from :=
    fun r => ok (.Ok .Ping, r))
  (refutes := fun claim => by
    have h := claim r31 (by simp [r31]) (by simp [r31, sl, Slice.length]) none31
    rw [spec_ok] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 4538002731697699706)

#rfc_acceptance QuicIntegerRfc.integer_feed_rfc
  (witness := ⟨[], trivial⟩)
  (mutant quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    have h := claim [37#u8]
    simp only [List.foldlM, pure_tc_eq, bind_tc_ok, spec_ok] at h
    have hf : Wire.Varint.Partial.feed Wire.Varint.Partial.first [37#u8] = .value 37 [] := by
      decide
    rw [hf] at h
    obtain ⟨x, hx, -⟩ := h
    rw [QuicIntegerEffect.integer_empty_out] at hx
    cases hx)
  (pin := 1138058621440680165)

#rfc_acceptance QuicPacketRfc.packet_read_rfc
  (witness := ⟨sl [], 0#usize, trivial⟩)
  (mutant quic.Packet.read := fun _ _ =>
    ok (.Ok (.Short false false (fictionet_codec.parse.Span.mk 0#usize 0#usize)
      (quic.PacketNumber.mk 0#u32 1#u8) (fictionet_codec.parse.Span.mk 0#usize 0#usize), 0#usize)))
  (refutes := fun claim => by
    have h := claim (sl []) 0#usize
    rw [spec_ok] at h
    obtain ⟨-, pnOff, himg⟩ := h
    have hp := (QuicPacketSplit.unpack_shortImg himg).hpl
    simp at hp)
  (pin := 12772724553784889702)

#rfc_acceptance QuicPacketSplit.packet_split_rfc
  (witness := ⟨sl [], 0#usize, trivial⟩)
  (mutant quic.Packet.read := fun _ _ =>
    ok (.Ok (.Short false false (fictionet_codec.parse.Span.mk 0#usize 0#usize)
      (quic.PacketNumber.mk 0#u32 1#u8) (fictionet_codec.parse.Span.mk 0#usize 0#usize), 0#usize)))
  (refutes := fun claim => by
    have h := claim (sl [64#u8]) 0#usize
    rw [spec_ok] at h
    obtain ⟨hf, -⟩ := h
    have hb : QuicSpec.byte0 (List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) (sl [64#u8]).val) = 64 := by
      decide
    have hnl : ¬ QuicSpec.IsLong (List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) (sl [64#u8]).val) := by
      unfold QuicSpec.IsLong; rw [hb]; decide
    rcases hf with ⟨-, hp, -⟩ | ⟨hl, -⟩ | hlong
    · simp [sl] at hp
    · exact hnl hl
    · casesm* ∃ _, _
      casesm* _ ∧ _
      exact hnl (by assumption))
  (pin := 9556669033496316071)

#rfc_acceptance QuicPacketSplit.vn_decode_rfc
  (witness := ⟨sl [], 0#usize, trivial⟩)
  (mutant quic.Packet.read := fun _ _ =>
    ok (.Ok (.VersionNegotiation 0#u8
      (quic.LongFields.mk 0#u32 (fictionet_codec.parse.Span.mk 0#usize 0#usize)
        (fictionet_codec.parse.Span.mk 0#usize 0#usize))
      (quic.wire.List.mk (fictionet_codec.parse.Span.mk 0#usize 0#usize) 0#usize ()), 0#usize)))
  (refutes := fun claim => by
    have h := claim (sl []) 0#usize
    rw [spec_ok] at h
    obtain ⟨vs, -, hl, -⟩ := h
    unfold QuicSpec.IsLong QuicSpec.byte0 at hl
    simp [sl] at hl)
  (pin := 6228482765226858090)

#rfc_acceptance QuicPacketBits.packet_bits_rfc
  (witness := ⟨sl [], 0#usize, trivial⟩)
  (mutant quic.Packet.read := fun _ _ =>
    ok (.Ok (.Short false false (fictionet_codec.parse.Span.mk 0#usize 0#usize)
      (quic.PacketNumber.mk 0#u32 1#u8) (fictionet_codec.parse.Span.mk 0#usize 0#usize), 0#usize)))
  (refutes := fun claim => by
    have h := claim (sl []) 0#usize
    rw [spec_ok] at h
    obtain ⟨-, hf⟩ := h
    unfold QuicSpec.FixedBit QuicSpec.byte0 at hf
    simp [sl] at hf)
  (pin := 102664800657223480)

#rfc_acceptance QuicPacketBits.packet_pn_rfc
  (witness := ⟨sl [], 0#usize, trivial⟩)
  (mutant quic.Packet.read := fun _ _ =>
    ok (.Ok (.Short false false (fictionet_codec.parse.Span.mk 0#usize 0#usize)
      (quic.PacketNumber.mk 0#u32 1#u8) (fictionet_codec.parse.Span.mk 0#usize 0#usize), 0#usize)))
  (refutes := fun claim => by
    have h := claim (sl []) 0#usize
    rw [spec_ok] at h
    obtain ⟨pnOff, -, ht, -⟩ := h
    have hl := congrArg List.length ht
    simp [sl] at hl)
  (pin := 12635010232962847711)

#rfc_acceptance QuicFrameFields.frame_fields_rfc
  (witness := ⟨r0, by simp [r0], by simp [r0, sl, Slice.length], trivial⟩)
  (mutant quic.Frame.Insts.Fictionet_proto_quicQuicWireWire.read_from :=
    fun r => ok (.Ok .Ping, r))
  (refutes := fun claim => by
    have h := claim rPing (by simp [rPing]) (by simp [rPing, sl, Slice.length])
    rw [spec_ok] at h
    obtain ⟨F, hfw, -⟩ := h
    obtain ⟨t, tb, body, hrest⟩ := hfw
    have hbs := hrest.1
    obtain ⟨k, hk, -⟩ := hrest.2.1
    simp at hbs
    rw [hbs.1] at hk
    simp at hk)
  (pin := 8681154505455628622)

#rfc_acceptance QuicFrameWriteRfc.frame_write_rfc
  (witness := by exists .Ping, sl [], w0, (by simp [w0, sl, Slice.length]))
  (mutant quic.Frame.Insts.Fictionet_proto_quicQuicWireWire.write_to :=
    fun _ _ w => ok (.Ok (), w, fun x => x))
  (refutes := fun claim => by
    have h := claim .Ping (sl []) w1 (by simp [w1, sl, Slice.length])
    rw [spec_ok] at h
    obtain ⟨_, F, hF, -⟩ := h.2.2.2
    have he := hF True trivial
    unfold QuicSpec.FrameEnc QuicSpec.FrameWire at he
    obtain ⟨t, tb, body, hrest⟩ := he
    have hbs := hrest.1
    obtain ⟨k, hk, -⟩ := hrest.2.1
    simp at hbs
    rw [hbs.1] at hk
    simp at hk)
  (pin := 7937213366626018301)

#rfc_acceptance QuicIntegerMeaning.integer_meaning_rfc
  (witness := ⟨[], trivial⟩)
  (mutant quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    have h := claim [37#u8]
    simp only [List.foldlM, pure_tc_eq, bind_tc_ok, spec_ok] at h
    rw [QuicIntegerEffect.integer_empty_out] at h
    exact absurd h.1 (by decide))
  (pin := 7772335363602710675)

#rfc_acceptance QuicPacketBits.packet_version_rfc
  (witness := ⟨sl [], 0#usize, trivial⟩)
  (mutant quic.Packet.read := fun _ _ =>
    ok (.Ok (.OtherVersion 0#u8
      (quic.LongFields.mk 0#u32 (fictionet_codec.parse.Span.mk 0#usize 0#usize)
        (fictionet_codec.parse.Span.mk 0#usize 0#usize))
      (fictionet_codec.parse.Span.mk 0#usize 0#usize), 0#usize)))
  (refutes := fun claim => by
    have h := claim (sl []) 0#usize
    rw [spec_ok] at h
    obtain ⟨hne, -⟩ := h
    exact hne (by simp [sl, QuicSpec.longVersion, QuicSpec.beNat, QuicSpec.toWire, Wire.beNat]))
  (pin := 18364570853689630826)

/-- A run of one or more integers takes at least one octet. -/
theorem varints_ne {vs : List Nat} {bs : QuicSpec.Bytes} (h : QuicSpec.VarintsEnc vs bs)
    (hv : vs ≠ []) : bs ≠ [] := by
  cases h with
  | nil => exact absurd rfl hv
  | cons e _ =>
    obtain ⟨k, hk, -⟩ := e
    intro hb
    have hl := congrArg List.length hb
    simp only [List.length_append, List.length_nil] at hl
    have : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
    omega

/-- An opaque transport parameter with ID 0 and nothing in its value. -/
def p0 : quic.TransportParameter :=
  quic.TransportParameter.mk (quic.varint.VarInt.mk 0#u64 1#u8) 1#u8
    (.Bytes (fictionet_codec.parse.Span.mk 0#usize 0#usize))

#rfc_acceptance QuicParamWriteRfc.param_write_rfc
  (witness := by exists p0, sl [], w0, (by simp [w0, sl, Slice.length]))
  (mutant quic.TransportParameter.Insts.Fictionet_proto_quicQuicWireWire.write_to :=
    fun _ _ w => ok (.Ok (), w, fun x => x))
  (refutes := fun claim => by
    have h := claim p0 (sl []) w1 (by simp [w1, sl, Slice.length])
    rw [spec_ok] at h
    obtain ⟨_, V, hp, -⟩ := h.2.2.2
    obtain ⟨hd, hvs, heq⟩ := hp
    have hn := varints_ne hvs (by simp)
    simp at heq
    exact hn heq.1)
  (pin := 12791297296212978391)

/-! ## RFC 9002: the RTT estimator and probe timers (`src/rtt.rs`) -/

open QuicSpec.Recovery

/-- A path with no sample and no backoff. -/
def q0 : rtt.Quic := rtt.Quic.mk false 0#u64 0#u64 0#u64 0#u64 0#u8

/-- 333 ms initial RTT, 1 ms granularity (RFC 9002 6.2.2 and 6.1.2). -/
def c0 : rtt.Config := rtt.Config.mk 333#u64 1#u64

/-- Neither optional ACK-delay policy. -/
def pol0 : rtt.Choice := rtt.Choice.mk false false

/-- No sent packets. -/
def newly0 : fictionet_core.table.Table U64 rtt.Packet 0#usize :=
  fictionet_core.table.Table.mk (Array.from [] (by simp))

/-- An ACK that newly acknowledges nothing. -/
def ack0 : rtt.Ack 0#usize :=
  rtt.Ack.mk .Handshake 0#u64 0#u64 newly0 0#u64 0#u64 .Available .Unconfirmed 0#u128 0#u64
    .Server .Pending

/-- No space with ack-eliciting packets in flight. -/
def cand0 : fictionet_core.table.Table rtt.Space U64 3#usize :=
  fictionet_core.table.Table.mk (Array.from [none, none, none] (by simp))

#rfc_acceptance QuicRttRfc.rtt_sample_rfc
  (witness := by
    obtain ⟨v, hv, -⟩ := TableProofs.ok_of_spec (QuicRttAck.stats_spec ack0)
    exists 0#usize, ack0, v, hv)
  (mutant rtt.sample := fun _ _ => ok (some 0#u64))
  (refutes := fun claim => by
    obtain ⟨v, hv, -⟩ := TableProofs.ok_of_spec (QuicRttAck.stats_spec ack0)
    have h := claim ack0 v hv
    rw [spec_ok] at h
    have eliciting := (h 0#u64 rfl).1 rfl
    simp [ack0, newly0] at eliciting)
  (pin := 8297315900108292814)

#rfc_acceptance QuicRttRfc.rtt_min_rfc
  (witness := by exists q0, pol0, .Initial, false, 0#u64, 0#u128, 0#u64)
  (mutant rtt.Quic.update := fun b _ _ _ s _ _ => ok { b with latest := s, sampled := true })
  (refutes := fun claim => by
    have h := claim q0 pol0 .Initial false 5#u64 0#u128 0#u64
    rw [spec_ok] at h
    have m := h.1
    simp [MinRttAfterSample, q0] at m)
  (pin := 11473314171751176772)

#rfc_acceptance QuicRttRfc.adjusted_rtt_rfc
  (witness := by exists 0#u64, 0#u64, 0#u128, Nat.le_refl _)
  (mutant rtt.adjusted_value := fun v _ _ => ok v)
  (refutes := fun claim => by
    have h := claim 5#u64 5#u64 1#u128 (Nat.le_refl _)
    rw [spec_ok] at h
    simp [adjustedRtt] at h
    norm_num at h)
  (pin := 1215418565014061119)

#rfc_acceptance QuicRttRfc.ack_delay_used_rfc
  (witness := by exists pol0, .Initial, false, 0#u128, 0#u64)
  (mutant rtt.used_delay := fun _ _ _ _ _ => ok 1#u128)
  (refutes := fun claim => by
    have h := claim pol0 .Handshake true 0#u128 0#u64
    rw [spec_ok] at h
    have m := h.1
    simp [AckDelayUsedOk] at m)
  (pin := 5625475598209768202)

#rfc_acceptance QuicRttRfc.min_rtt_reset_rfc
  (witness := ⟨q0, 0#u64, trivial⟩)
  (mutant rtt.Quic.refresh_minimum := fun b _ => ok b)
  (refutes := fun claim => by
    have h := claim q0 5#u64
    rw [spec_ok] at h
    simp [MinRttAfterPersistentCongestion, q0] at h)
  (pin := 14637098381679244292)

#rfc_acceptance QuicRttRfc.pto_rfc
  (witness := by
    exists q0, c0, .Initial, false, 0#u64, 10#u64, 0#u64, (by simp [c0]), (fun h => by cases h))
  (mutant rtt.Quic.pto := fun _ _ _ _ _ _ s => ok (.Deadline s))
  (refutes := fun claim => by
    have h := claim q0 c0 .Initial false 0#u64 10#u64 0#u64 (by simp [c0]) (fun h => by cases h)
    rw [spec_ok] at h
    have m := (h 0#u64 rfl).1
    simp [ptoPeriod, q0, c0] at m)
  (pin := 2555941859916814198)

#rfc_acceptance QuicRttRfc.pto_backoff_rfc
  (witness := trivial)
  (mutant rtt.Quic.expire := fun b => ok b)
  (refutes := fun claim => by
    have h := claim.1 q0 (by simp [q0])
    rw [spec_ok] at h
    have m := h.2 1 0 ⟨0, 0, 0⟩ .initial
    simp [ptoPeriod, q0] at m)
  (pin := 17220713521017768310)

#rfc_acceptance QuicRttRfc.pto_arm_rfc
  (witness := by exists q0, c0, false, 0#u64, none, cand0, 10#u64, (by simp [c0]))
  (mutant rtt.Quic.arm := fun _ _ _ _ _ _ _ => ok (some (.Lifetime 0#u64)))
  (refutes := fun claim => by
    have h := claim q0 c0 false 0#u64 (some 0#u64) cand0 10#u64 (by simp [c0])
    rw [spec_ok] at h
    have m := h.1 rfl
    simp at m)
  (pin := 1675649411557703271)

#rfc_acceptance QuicRttRfc.initial_rtt_rfc
  (witness := trivial)
  (mutant rtt.Config.new := fun _ g => ok (some (rtt.Config.mk 100#u64 g)))
  (refutes := fun claim => by
    have h := claim.2 5#u64 1#u64
    rw [spec_ok] at h
    have m := h (rtt.Config.mk 100#u64 1#u64) rfl
    simp [InitialRttRecommended] at m)
  (pin := 16617928760309893019)

end QuicAcceptance

#rfc_coverage (spec := Quic.Spec.Core, WireVarint, Quic.Spec.Wire, Quic.Spec.PacketWire, Quic.Spec.Recovery)
  -- RFC 9000 section 16: the integer.
  QuicSpec.VarintEnc => QuicCodecRfc.varint_read_rfc
  Wire.Varint.Encodes => QuicCodecRfc.varint_read_rfc
  Wire.Varint.decode => QuicCodecRfc.varint_read_rfc
  QuicSpec.varintMinLen => QuicCodecRfc.varint_new_rfc
  QuicSpec.varintMax => QuicCodecRfc.varint_new_rfc
  QuicSpec.VarintMinEnc => QuicWriterRfc.varint_write_rfc
  QuicSpec.VarintsEnc => QuicFrameRfc.frame_read_rfc
  Wire.Varint.write => QuicWriterRfc.varint_write_rfc
  Wire.Varint.Partial.Valid => QuicIntegerMeaning.integer_meaning_rfc
  Wire.Varint.Partial.feed => QuicIntegerRfc.integer_feed_rfc
  Wire.Varint.Result.Meaning => QuicIntegerMeaning.integer_meaning_rfc
  Wire.Varint.Result.Suffix => QuicIntegerMeaning.integer_meaning_rfc
  -- RFC 9000 sections 12.4 and 19: frames.
  QuicSpec.BodyEnc => QuicFrameRfc.frame_read_rfc
  QuicSpec.FrameWire => QuicFrameRfc.frame_read_rfc
  QuicSpec.FrameEnc => QuicFrameWriteRfc.frame_write_rfc
  QuicSpec.PrefixParse => not covered
  QuicSpec.NoFrameAt => QuicFrameReject.frame_read_rejects_rfc
  QuicSpec.FramesEnc => not covered
  QuicSpec.AckNegative => QuicFrameRfc.frame_read_rfc
  QuicSpec.AckAcknowledges => not covered
  QuicSpec.WireProofs.FieldsOk => QuicFrameFields.frame_fields_rfc
  QuicSpec.WireProofs.LongLastStream => QuicFrameFields.frame_fields_rfc
  -- RFC 9000 section 17, RFC 9001 section 5: packets.
  QuicSpec.IsLong => QuicPacketBits.packet_bits_rfc
  QuicSpec.FixedBit => QuicPacketBits.packet_bits_rfc
  QuicSpec.LongPrefix => QuicPacketRfc.packet_read_rfc
  QuicSpec.FirstPacket => QuicPacketSplit.packet_split_rfc
  QuicSpec.DatagramPackets => not covered
  QuicSpec.DatagramSlices => not covered
  QuicSpec.PacketImage => QuicPacketRfc.packet_read_rfc
  QuicSpec.LongPnImage => QuicPacketRfc.packet_read_rfc
  QuicSpec.WireDcid => QuicPacketSplit.packet_split_rfc
  QuicSpec.PnOffsetOf => QuicPacketBits.packet_pn_rfc
  QuicSpec.PnDecode => not covered
  QuicSpec.PnLenOk => not covered
  QuicSpec.VnDecode => QuicPacketSplit.vn_decode_rfc
  QuicSpec.StatelessResetEnc => not covered
  QuicSpec.ReservedVersion => QuicPacketBits.packet_version_rfc
  QuicSpec.VersionSupported => QuicPacketBits.packet_version_rfc
  QuicSpec.HpProtected => not covered
  QuicSpec.SampleComplete => not covered
  QuicSpec.RetryTagValid => not covered
  -- RFC 9000 section 18, RFC 9368 section 3: transport parameters.
  QuicSpec.TransportParameterEnc => QuicParamRfc.param_read_rfc
  QuicSpec.TransportParametersEnc => not covered
  QuicSpec.IntegerValue => QuicParamRfc.param_read_rfc
  QuicSpec.PreferredAddressEnc => QuicParamRfc.param_read_rfc
  QuicSpec.VersionInformationEnc => not covered
  QuicSpec.VersionInformationParsed => not covered
  -- Rules of the connection and its engines, which no codec theorem
  -- covers: TLS message framing in the CRYPTO stream, error codes,
  -- stream directions, frame permissions and coalesced packets.
  QuicSpec.TlsMsgAt => not covered
  QuicSpec.TlsMsgStarted => not covered
  QuicSpec.TlsMsgWhole => not covered
  QuicSpec.ErrorCodeAllowed => not covered
  QuicSpec.TransportError.Valid => not covered
  QuicSpec.SendOnly => not covered
  QuicSpec.RecvOnly => not covered
  QuicSpec.Frame.AckEliciting => not covered
  QuicSpec.Frame.PermittedIn => not covered
  QuicSpec.MayIgnoreCoalesced => not covered
  -- RFC 9002 section 5: RTT samples and the estimator (`src/rtt.rs`).
  QuicSpec.Recovery.latestRtt => QuicRttRfc.rtt_sample_rfc
  QuicSpec.Recovery.RttSampleOk => QuicRttRfc.rtt_sample_rfc
  QuicSpec.Recovery.RttSampleRecommended => QuicRttRfc.rtt_sample_rfc
  QuicSpec.Recovery.LocalDelaySubtracted => not covered
  QuicSpec.Recovery.MinRttAfterSample => QuicRttRfc.rtt_min_rfc
  QuicSpec.Recovery.MinRttAfterPersistentCongestion => QuicRttRfc.min_rtt_reset_rfc
  QuicSpec.Recovery.initialEstimator => not covered
  QuicSpec.Recovery.InitialRttRecommended => QuicRttRfc.initial_rtt_rfc
  QuicSpec.Recovery.AckDelayUsedOk => QuicRttRfc.ack_delay_used_rfc
  QuicSpec.Recovery.AckDelayUsedRecommended => QuicRttRfc.ack_delay_used_rfc
  QuicSpec.Recovery.adjustedRtt => QuicRttRfc.adjusted_rtt_rfc
  QuicSpec.Recovery.RttUpdateOk => not covered
  -- RFC 9002 section 6.1: loss detection (no code in the crate).
  QuicSpec.Recovery.TimeThresholdOk => not covered
  QuicSpec.Recovery.TimeThresholdRecommended => not covered
  QuicSpec.Recovery.PacketThresholdRecommended => not covered
  QuicSpec.Recovery.LossCondition => not covered
  QuicSpec.Recovery.TimeLossRecommended => not covered
  QuicSpec.Recovery.LossDeclarationOk => not covered
  QuicSpec.Recovery.LossTimerRecommended => not covered
  -- RFC 9002 section 6.2: the probe timeout (`src/rtt.rs`).
  QuicSpec.Recovery.ptoPeriod => QuicRttRfc.pto_rfc
  QuicSpec.Recovery.PtoPeriodOk => QuicRttRfc.pto_rfc
  QuicSpec.Recovery.PtoTimerOk => not covered
  QuicSpec.Recovery.PtoCountStep => QuicRttRfc.pto_backoff_rfc
  QuicSpec.Recovery.PtoTimerValue => QuicRttRfc.pto_arm_rfc
  QuicSpec.Recovery.KeyDiscardTimersOk => not covered
  QuicSpec.Recovery.PtoRestartRecommended => not covered
  QuicSpec.Recovery.ProbeOk => not covered
  QuicSpec.Recovery.ProbeDatagramsOk => not covered
  QuicSpec.Recovery.ProbeRecommended => not covered
  QuicSpec.Recovery.KeyDiscardOk => not covered
  -- RFC 9002 section 7: congestion control (no code in the crate).
  QuicSpec.Recovery.CongestionSendOk => not covered
  QuicSpec.Recovery.ProbeCountedOk => not covered
  QuicSpec.Recovery.Controller.InRecovery => not covered
  QuicSpec.Recovery.Controller.SlowStart => not covered
  QuicSpec.Recovery.Controller.EndsRecovery => not covered
  QuicSpec.Recovery.PersistentCongestion => not covered
  QuicSpec.Recovery.PersistentCongestionIn => not covered
  QuicSpec.Recovery.ControllerStep => not covered
  QuicSpec.Recovery.PersistentCongestionResponseOk => not covered
  QuicSpec.Recovery.UsesNewReno => not covered
  QuicSpec.Recovery.ControllerChoiceOk => not covered
  QuicSpec.Recovery.BurstOk => not covered
  QuicSpec.Recovery.PacingRecommended => not covered
