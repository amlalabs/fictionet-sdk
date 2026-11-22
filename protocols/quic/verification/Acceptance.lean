import RfcAcceptance
import QuicCodecRfc
import QuicFrameRfc
import QuicWriterRfc
import QuicParamRfc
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
  Wire.Varint.Partial.Valid => not covered
  Wire.Varint.Partial.feed => not covered
  Wire.Varint.Result.Meaning => not covered
  Wire.Varint.Result.Suffix => not covered
  -- RFC 9000 sections 12.4 and 19: frames.
  QuicSpec.BodyEnc => QuicFrameRfc.frame_read_rfc
  QuicSpec.FrameWire => QuicFrameRfc.frame_read_rfc
  QuicSpec.FrameEnc => not covered
  QuicSpec.PrefixParse => not covered
  QuicSpec.NoFrameAt => not covered
  QuicSpec.FramesEnc => not covered
  QuicSpec.AckNegative => QuicFrameRfc.frame_read_rfc
  QuicSpec.AckAcknowledges => not covered
  QuicSpec.WireProofs.FieldsOk => not covered
  QuicSpec.WireProofs.LongLastStream => not covered
  -- RFC 9000 section 17, RFC 9001 section 5: packets.
  QuicSpec.IsLong => not covered
  QuicSpec.FixedBit => not covered
  QuicSpec.LongPrefix => not covered
  QuicSpec.FirstPacket => not covered
  QuicSpec.DatagramPackets => not covered
  QuicSpec.DatagramSlices => not covered
  QuicSpec.PacketImage => not covered
  QuicSpec.LongPnImage => not covered
  QuicSpec.WireDcid => not covered
  QuicSpec.PnOffsetOf => not covered
  QuicSpec.PnDecode => not covered
  QuicSpec.PnLenOk => not covered
  QuicSpec.VnDecode => not covered
  QuicSpec.StatelessResetEnc => not covered
  QuicSpec.ReservedVersion => not covered
  QuicSpec.VersionSupported => not covered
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
