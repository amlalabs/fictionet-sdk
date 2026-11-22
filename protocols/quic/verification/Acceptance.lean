import RfcAcceptance
import QuicCodecRfc
import QuicFrameRfc
import QuicWriterRfc
import QuicParamRfc
import QuicFrameReject
import QuicIntegerRfc
import QuicPacketRfc
import QuicPacketSplit
import QuicPacketBits
import QuicFrameFields
import QuicFrameWriteRfc
import QuicIntegerMeaning
import QuicParamWriteRfc
import QuicWire
import QuicPacketWire

/-! # RFC acceptance: the QUIC codec

The top theorems of `protocols/quic` (`QuicCodecRfc`), each checked by
`#rfc_acceptance` against the QUIC RFC spec (`rfc/quic`: `QuicProtoSpec`,
and the shared integer of `WireVarint` it uses): a witness that meets its
hypotheses, and a refutation with one translated function broken, on one
concrete input the RFC spec decides. The coverage list at the end names
the rules of the spec, each with the theorem that covers it or
"not covered". See `core/verification/README.md`, "The RFC acceptance
test". -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic

namespace QuicAcceptance

/-- A slice of octets. -/
def sl (l : List U8) (h : l.length ≤ 4294967295 := by decide) : Slice U8 :=
  Slice.from l (by have := h; scalar_tac)

/-- A reader over the one octet 0x25, the one-octet encoding of 37
(RFC 9000 Appendix A.1). -/
def r37 : quic.wire.Reader := { bytes := sl [37#u8], «at» := 0#usize, «end» := 1#usize }

/-- A reader over nothing. -/
def r0 : quic.wire.Reader := { bytes := sl [], «at» := 0#usize, «end» := 0#usize }

#rfc_acceptance QuicCodecRfc.varint_read_rfc
  (witness := ⟨r0, by simp [r0], by simp [r0, sl, Slice.length], trivial⟩)
  (mutant quic.wire.Reader.varint := fun r => ok (.Err .Cut, r))
  (refutes := fun claim => by
    have h := claim r37 (by simp [r37]) (by simp [r37, sl, Slice.length])
    rw [spec_ok] at h
    obtain ⟨-, -, -, -, hd⟩ := h
    simp [r37, sl, Wire.Varint.decode, Wire.Varint.width, Wire.Octet.toByte] at hd
    revert hd
    decide)
  (pin := 10794019150162990966)

#rfc_acceptance QuicCodecRfc.varint_new_rfc
  (witness := ⟨0#u64, trivial⟩)
  (mutant quic.varint.VarInt.new := fun x => ok (.Ok ⟨x, 8#u8⟩))
  (refutes := fun claim => by
    have h := claim 0#u64
    rw [spec_ok] at h
    simp [QuicSpec.varintMinLen, Wire.Varint.minWidth, Wire.Varint.minTag] at h)
  (pin := 16776691215845732363)

/-- A reader over the one octet 0x01, a PING frame (RFC 9000 section 19.2). -/
def rPing : quic.wire.Reader := { bytes := sl [1#u8], «at» := 0#usize, «end» := 1#usize }

#rfc_acceptance QuicFrameRfc.frame_read_rfc
  (witness := ⟨r0, by simp [r0], by simp [r0, sl, Slice.length], trivial⟩)
  (mutant quic.Frame.Insts.Fictionet_proto_quicQuicWireWire.read_from :=
    fun r => ok (.Ok .Ping, r))
  (refutes := fun claim => by
    have h := claim rPing (by simp [rPing]) (by simp [rPing, sl, Slice.length])
    rw [spec_ok] at h
    obtain ⟨-, -, -, -, F, ⟨t, tb, body, hbs, ⟨k, hk, -⟩, -⟩, -⟩ := h
    simp at hbs
    rw [hbs.1] at hk
    simp at hk)
  (pin := 7949788865178292660)

/-- A writer with room for one octet. -/
def w1 : quic.wire.Writer := { out := sl [0#u8], «at» := 0#usize }

/-- A writer with no room. -/
def w0 : quic.wire.Writer := { out := sl [], «at» := 0#usize }

#rfc_acceptance QuicWriterRfc.varint_write_rfc
  (witness := ⟨w0, ⟨0#u64, 1#u8⟩, by simp [w0, sl, Slice.length], trivial⟩)
  (mutant quic.wire.Writer.varint := fun w _ => ok (.Err (.Shape .Size), w, fun x => x))
  (refutes := fun claim => by
    have h := claim w1 ⟨37#u64, 1#u8⟩ (by simp [w1, sl, Slice.length])
    rw [spec_ok] at h
    obtain ⟨-, -, hor⟩ := h
    rcases hor with h | h
    · exact h ⟨[37], by decide, by decide⟩
    · simp [w1, sl, Slice.length] at h)
  (pin := 3441912271843460465)

#rfc_acceptance QuicParamRfc.param_read_rfc
  (witness := ⟨r0, by simp [r0], by simp [r0, sl, Slice.length], trivial⟩)
  (mutant quic.TransportParameter.Insts.Fictionet_proto_quicQuicWireWire.read_from :=
    fun r => ok (.Ok ⟨⟨0#u64, 1#u8⟩, 1#u8, .Bytes ⟨0#usize, 0#usize⟩⟩, r))
  (refutes := fun claim => by
    have h := claim r0 (by simp [r0]) (by simp [r0, sl, Slice.length])
    rw [spec_ok] at h
    obtain ⟨-, -, -, -, V, hd, -⟩ := h
    have := QuicSpec.parameter_nonempty hd
    simp at this)
  (pin := 5418850298431894485)

/-- A reader over the one octet 0x1f, a Frame Type RFC 9000 does not define
(12.4, Table 3: types 0x00 to 0x1e). -/
def r31 : quic.wire.Reader := { bytes := sl [31#u8], «at» := 0#usize, «end» := 1#usize }

/-- No frame starts with the type 0x1f. -/
theorem none31 : QuicSpec.NoFrameAt
    (List.map (fun b : U8 => (⟨b.bv⟩ : UInt8))
      ((r31.bytes.val.drop r31.at.val).take (r31.end.val - r31.at.val))) := by
  have hw : List.map (fun b : U8 => (⟨b.bv⟩ : UInt8))
      ((r31.bytes.val.drop r31.at.val).take (r31.end.val - r31.at.val)) = [31] := by
    simp [r31, sl]
  rw [hw]
  refine ⟨by simp, ?_⟩
  rintro ⟨f, m, enc, rest, heq, t, tb, body, rfl, ⟨k, hk, hv, hval⟩, -, hb⟩
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hk1 : 2 ^ k.val ≥ 1 := Nat.one_le_two_pow
  have htb : tb.length = 1 := by omega
  obtain ⟨x, rfl⟩ : ∃ x, tb = [x] := List.length_eq_one_iff.mp htb
  simp only [List.cons_append, List.nil_append] at heq
  have hx : x = 31 := (List.cons.inj heq).1.symm
  have hk0 : k.val = 0 := by
    have : 2 ^ k.val = 1 := by rw [← hk]; rfl
    exact Nat.pow_eq_one.mp this |>.resolve_left (by decide)
  subst hx
  have h31 : Wire.Varint.value ([31] : List UInt8) = 31 := by decide
  have ht : t = 31 := by
    rw [h31, hk0] at hval
    simpa using hval.symm
  subst ht
  have := QuicSpec.WireProofs.body_kind hb
  cases f <;> simp [QuicSpec.WireProofs.frameKind, QuicSpec.WireProofs.kindOfType] at this

#rfc_acceptance QuicFrameReject.frame_read_rejects_rfc
  (witness := ⟨r31, by simp [r31], by simp [r31, sl, Slice.length], none31, trivial⟩)
  (mutant quic.Frame.Insts.Fictionet_proto_quicQuicWireWire.read_from :=
    fun r => ok (.Ok .Ping, r))
  (refutes := fun claim => by
    have h := claim r31 (by simp [r31]) (by simp [r31, sl, Slice.length]) none31
    rw [spec_ok] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 16722993209061323139)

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
    simp [quic.varint.Integer.EMPTY] at hx)
  (pin := 3169090274642065834)

#rfc_acceptance QuicPacketRfc.packet_read_rfc
  (witness := ⟨sl [], 0#usize, trivial⟩)
  (mutant quic.Packet.read := fun _ _ =>
    ok (.Ok (.Short false false ⟨0#usize, 0#usize⟩ ⟨0#u32, 1#u8⟩ ⟨0#usize, 0#usize⟩, 0#usize)))
  (refutes := fun claim => by
    have h := claim (sl []) 0#usize
    rw [spec_ok] at h
    obtain ⟨-, pnOff, -, -, -, -, -, -, hp, -, -⟩ := h
    simp at hp)
  (pin := 15318277180803051113)

#rfc_acceptance QuicPacketSplit.packet_split_rfc
  (witness := ⟨sl [], 0#usize, trivial⟩)
  (mutant quic.Packet.read := fun _ _ =>
    ok (.Ok (.Short false false ⟨0#usize, 0#usize⟩ ⟨0#u32, 1#u8⟩ ⟨0#usize, 0#usize⟩, 0#usize)))
  (refutes := fun claim => by
    have h := claim (sl [64#u8]) 0#usize
    rw [spec_ok] at h
    obtain ⟨hf, -⟩ := h
    have hb : QuicSpec.byte0 (List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) (sl [64#u8]).val) = 64 := by
      decide
    have hnl : ¬ QuicSpec.IsLong (List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) (sl [64#u8]).val) := by
      unfold QuicSpec.IsLong; rw [hb]; decide
    rcases hf with ⟨-, hp, -⟩ | ⟨hl, -⟩ | ⟨_, _, _, _, _, _, _, _, hl, -⟩
    · simp [sl] at hp
    · exact hnl hl
    · exact hnl hl)
  (pin := 16568574844224268311)

#rfc_acceptance QuicPacketSplit.vn_decode_rfc
  (witness := ⟨sl [], 0#usize, trivial⟩)
  (mutant quic.Packet.read := fun _ _ =>
    ok (.Ok (.VersionNegotiation 0#u8 ⟨0#u32, ⟨0#usize, 0#usize⟩, ⟨0#usize, 0#usize⟩⟩
      ⟨⟨0#usize, 0#usize⟩, 0#usize, ()⟩, 0#usize)))
  (refutes := fun claim => by
    have h := claim (sl []) 0#usize
    rw [spec_ok] at h
    obtain ⟨vs, -, hl, -⟩ := h
    unfold QuicSpec.IsLong QuicSpec.byte0 at hl
    simp [sl] at hl)
  (pin := 10332901023857952855)

#rfc_acceptance QuicPacketBits.packet_bits_rfc
  (witness := ⟨sl [], 0#usize, trivial⟩)
  (mutant quic.Packet.read := fun _ _ =>
    ok (.Ok (.Short false false ⟨0#usize, 0#usize⟩ ⟨0#u32, 1#u8⟩ ⟨0#usize, 0#usize⟩, 0#usize)))
  (refutes := fun claim => by
    have h := claim (sl []) 0#usize
    rw [spec_ok] at h
    obtain ⟨-, hf⟩ := h
    unfold QuicSpec.FixedBit QuicSpec.byte0 at hf
    simp [sl] at hf)
  (pin := 2086653083199712180)

#rfc_acceptance QuicPacketBits.packet_pn_rfc
  (witness := ⟨sl [], 0#usize, trivial⟩)
  (mutant quic.Packet.read := fun _ _ =>
    ok (.Ok (.Short false false ⟨0#usize, 0#usize⟩ ⟨0#u32, 1#u8⟩ ⟨0#usize, 0#usize⟩, 0#usize)))
  (refutes := fun claim => by
    have h := claim (sl []) 0#usize
    rw [spec_ok] at h
    obtain ⟨pnOff, -, ht, -⟩ := h
    have hl := congrArg List.length ht
    simp [sl] at hl)
  (pin := 14559383598181048527)

#rfc_acceptance QuicFrameFields.frame_fields_rfc
  (witness := ⟨r0, by simp [r0], by simp [r0, sl, Slice.length], trivial⟩)
  (mutant quic.Frame.Insts.Fictionet_proto_quicQuicWireWire.read_from :=
    fun r => ok (.Ok .Ping, r))
  (refutes := fun claim => by
    have h := claim rPing (by simp [rPing]) (by simp [rPing, sl, Slice.length])
    rw [spec_ok] at h
    obtain ⟨F, ⟨t, tb, body, hbs, ⟨k, hk, -⟩, -⟩, -⟩ := h
    simp at hbs
    rw [hbs.1] at hk
    simp at hk)
  (pin := 14941865942535174825)

#rfc_acceptance QuicFrameWriteRfc.frame_write_rfc
  (witness := ⟨.Ping, sl [], w0, by simp [w0, sl, Slice.length], trivial⟩)
  (mutant quic.Frame.Insts.Fictionet_proto_quicQuicWireWire.write_to :=
    fun _ _ w => ok (.Ok (), w, fun x => x))
  (refutes := fun claim => by
    have h := claim .Ping (sl []) w1 (by simp [w1, sl, Slice.length])
    rw [spec_ok] at h
    obtain ⟨-, -, -, -, F, hF, -⟩ := h
    have he := hF True trivial
    unfold QuicSpec.FrameEnc QuicSpec.FrameWire at he
    obtain ⟨t, tb, body, hbs, ⟨k, hk, -⟩, -⟩ := he
    simp at hbs
    rw [hbs.1] at hk
    simp at hk)
  (pin := 14281342805086637770)

#rfc_acceptance QuicIntegerMeaning.integer_meaning_rfc
  (witness := ⟨[], trivial⟩)
  (mutant quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    have h := claim [37#u8]
    simp only [List.foldlM, pure_tc_eq, bind_tc_ok, spec_ok] at h
    simp only [quic.varint.Integer.EMPTY] at h
    exact absurd h.1 (by decide))
  (pin := 17900669151644262293)

#rfc_acceptance QuicPacketBits.packet_version_rfc
  (witness := ⟨sl [], 0#usize, trivial⟩)
  (mutant quic.Packet.read := fun _ _ =>
    ok (.Ok (.OtherVersion 0#u8 ⟨0#u32, ⟨0#usize, 0#usize⟩, ⟨0#usize, 0#usize⟩⟩
      ⟨0#usize, 0#usize⟩, 0#usize)))
  (refutes := fun claim => by
    have h := claim (sl []) 0#usize
    rw [spec_ok] at h
    obtain ⟨hne, -⟩ := h
    exact hne (by simp [sl, QuicSpec.longVersion, QuicSpec.beNat, QuicSpec.toWire, Wire.beNat]))
  (pin := 12352387783995492904)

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
def p0 : quic.TransportParameter := ⟨⟨0#u64, 1#u8⟩, 1#u8, .Bytes ⟨0#usize, 0#usize⟩⟩

#rfc_acceptance QuicParamWriteRfc.param_write_rfc
  (witness := ⟨p0, sl [], w0, by simp [w0, sl, Slice.length], trivial⟩)
  (mutant quic.TransportParameter.Insts.Fictionet_proto_quicQuicWireWire.write_to :=
    fun _ _ w => ok (.Ok (), w, fun x => x))
  (refutes := fun claim => by
    have h := claim p0 (sl []) w1 (by simp [w1, sl, Slice.length])
    rw [spec_ok] at h
    obtain ⟨-, -, -, -, V, ⟨hd, hvs, heq⟩, -⟩ := h
    have hn := varints_ne hvs (by simp)
    simp at heq
    exact hn heq.1)
  (pin := 3544253246398167323)

end QuicAcceptance

#rfc_coverage (spec := QuicProtoSpec, WireVarint, QuicWire, QuicPacketWire)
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
