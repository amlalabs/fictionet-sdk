import TlsQuicInterface

/-! # The handshake decoder never misreads a grammar message

Spec done check: parser completeness for the handshake decoder. The
decoder is a supplied codec (`Codec.decode`); `Supported` constrains it by
`CodecFraming` only, which is soundness (a decoded message is its own
encoding followed by the rest) and "a whole frame is never incomplete".

The planned statement, "every grammar message under 2^24 octets decodes to
itself under a `Supported` codec", is false: `Supported` admits codecs that
reject messages they do not implement (`supported_codec_rejects` below, on
the engine's own example codec). The strongest true forms are:

- `handshake_decode_exact`: under any `Supported` codec, an encodable
  message decodes to itself with nothing left over, or is rejected as
  malformed or unexpected. It never decodes to a different message, never
  leaves a remainder, and is never incomplete (RFC 8446 section 4: the
  type and three-octet length frame the body; the section 4 grammars are
  prefix-free, `Tls.handshakeG_prefixFree`, and injective, `Tls.body_inj`).
- `handshake_complete`: a codec that rejects no encodable message
  (`CodecAccepts`) decodes every one to itself. -/

namespace TlsEngine

/-- Two encodable messages with the same encoding are the same message
(RFC 8446 section 4). -/
theorem encode_inj_both {w : Codec} {b m : Body} (hb : w.encodable b) (hm : w.encodable m)
    (same : w.encode b = w.encode m) : b = m := by
  cases m with
  | finished v =>
    cases b with
    | finished v' =>
      obtain ⟨_, enc⟩ := encode_frame hm.2 same
      simp only [Tls.Body.enc] at enc
      rw [enc]
    | _ =>
      have ty := (encode_frame hm.2 same).1
      simp only [Tls.Body.msgType] at ty
      exact absurd ty (by decide)
  | _ => exact encode_inj_encodable ⟨_, hm.1⟩ hb same.symm |>.symm

/-- RFC 8446 section 4: under a `Supported` codec an encodable handshake
message decodes to itself with no remainder, or is rejected. -/
theorem handshake_decode_exact {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {m : Body} (hm : w.encodable m) :
    w.decode (w.encode m) = .message m [] ∨ w.decode (w.encode m) = .malformed ∨
      w.decode (w.encode m) = .unexpected := by
  have framing : CodecFraming w := supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  cases decoded : w.decode (w.encode m) with
  | incomplete =>
    have frame := frameLength_encode w m hm.2 []
    rw [List.append_nil] at frame
    exact absurd decoded (framing.2 _ frame)
  | malformed => exact Or.inr (Or.inl rfl)
  | unexpected => exact Or.inr (Or.inr rfl)
  | message m' rest =>
    obtain ⟨split, hm'⟩ := framing.1 _ _ _ decoded
    have lengths : (w.encode m).length = (w.encode m').length + rest.length := by
      rw [split, List.length_append]
    have short : m'.enc.length < 2 ^ 24 := hm'.2
    have frame := frameLength_encode w m' short rest
    rw [← split] at frame
    have whole := frameLength_encode w m hm.2 []
    rw [List.append_nil, frame, Option.some.injEq] at whole
    have empty : rest = [] := by
      rw [whole] at lengths
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst empty
    rw [List.append_nil] at split
    rw [encode_inj_both hm' hm split.symm]
    exact Or.inl rfl

/-- A codec that rejects no encodable handshake message. -/
def CodecAccepts (w : Codec) : Prop :=
  ∀ m, w.encodable m → w.decode (w.encode m) ≠ .malformed ∧ w.decode (w.encode m) ≠ .unexpected

/-- RFC 8446 section 4: a `Supported` codec that rejects no encodable
message decodes every message under 2^24 octets to itself. -/
theorem handshake_complete {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) (accepts : CodecAccepts w) {m : Body}
    (hm : w.encodable m) : w.decode (w.encode m) = .message m [] := by
  rcases handshake_decode_exact supported hm with h | h | h
  · exact h
  · exact absurd h (accepts m hm).1
  · exact absurd h (accepts m hm).2

/-- The planned statement is false: the engine's own `Supported` example
codec rejects EndOfEarlyData, an encodable message. -/
theorem supported_codec_rejects :
    Supported HandshakeExample.codec HandshakeExample.crypto HandshakeExample.config ∧
      HandshakeExample.codec.encodable .endOfEarlyData ∧
      HandshakeExample.codec.decode (HandshakeExample.codec.encode .endOfEarlyData) =
        .malformed := by
  refine ⟨HandshakeExample.supported, ⟨trivial, by decide⟩, ?_⟩
  decide

/-! ## An instance: the grammar's own decoder

`CodecAccepts` is met by a `Supported` codec: the example codec with its
decoder replaced by the section 4 grammar read backwards. It returns the
encodable message the bytes start with (unique by `Tls.handshakeG_prefixFree`
and `Tls.body_inj`), `.malformed` for any other whole frame, and
`.incomplete` otherwise. -/

open Classical in
/-- RFC 8446 section 4: the encodable message these bytes start with, if any. -/
noncomputable def grammarDecode (bytes : Bytes) : Decode :=
  if h : ∃ m rest, HandshakeExample.codec.encodable m ∧
      bytes = HandshakeExample.codec.encode m ++ rest then
    .message h.choose h.choose_spec.choose
  else if frameLength bytes = some bytes.length then .malformed else .incomplete

noncomputable def grammarCodec : Codec := { HandshakeExample.codec with decode := grammarDecode }

theorem grammarCodec_framing : CodecFraming grammarCodec := by
  constructor
  · intro bytes m rest decoded
    change grammarDecode bytes = _ at decoded
    unfold grammarDecode at decoded
    split at decoded
    · rename_i h
      cases decoded
      exact ⟨h.choose_spec.choose_spec.2, h.choose_spec.choose_spec.1⟩
    · split at decoded <;> cases decoded
  · intro frame whole
    change grammarDecode frame ≠ _
    unfold grammarDecode
    split
    · exact fun h => by cases h
    · simp

theorem grammarCodec_supported :
    Supported grammarCodec HandshakeExample.crypto HandshakeExample.config := by
  have s := HandshakeExample.supported
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, _,
    a19, a20, a21, a22, a23⟩ := s
  have records : RecordServicesOk grammarCodec HandshakeExample.crypto := by
    cases a21; constructor <;> assumption
  have extensions : CodecExtensions grammarCodec := by
    cases a22; constructor <;> assumption
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    grammarCodec_framing, a19, a20, records, extensions, a23⟩

theorem grammarCodec_accepts : CodecAccepts grammarCodec := by
  intro m hm
  have h : ∃ m' rest, HandshakeExample.codec.encodable m' ∧
      grammarCodec.encode m = HandshakeExample.codec.encode m' ++ rest :=
    ⟨m, [], hm, (List.append_nil _).symm⟩
  change grammarDecode _ ≠ _ ∧ grammarDecode _ ≠ _
  unfold grammarDecode
  split
  · exact ⟨(by intro e; cases e), (by intro e; cases e)⟩
  · rename_i none_
    exact absurd h none_

/-- `handshake_complete` on its instance: the grammar codec decodes every
encodable message to itself. -/
theorem grammarCodec_complete {m : Body} (hm : grammarCodec.encodable m) :
    grammarCodec.decode (grammarCodec.encode m) = .message m [] :=
  handshake_complete grammarCodec_supported grammarCodec_accepts hm

#print axioms encode_inj_both
#print axioms handshake_decode_exact
#print axioms handshake_complete
#print axioms supported_codec_rejects
#print axioms grammarCodec_supported
#print axioms grammarCodec_complete

end TlsEngine
