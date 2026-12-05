module

public import JoseProofs.Effect.CompactDecode
public import Jose.Facts.Base64
public import Jose.Spec.Rfc

/-!
# The translated compact JWS codec meets RFC 7515

Stated over the RFC spec alone (`rfc/jose`, `JoseProtoSpec`):

* `split_rfc`: `Compact::split` accepts a wire exactly when it is three
  period-free segments joined by two periods (RFC 7515 7.1, 5.2 step 1),
  and returns the two period positions.
* `encode_jws_rfc`: `encode_jws` writes the RFC 7515 7.1 compact
  serialization `JoseProtoSpec.compact JoseProtoSpec.base64url` of the
  header, payload and signature, for every base64url implementation whose
  `encode` writes `JoseProtoSpec.base64url` (RFC 7515 2, RFC 4648 5).
* `encode_jws_creation_rfc`: for a protected header that is the RFC 7515
  §5.1 step 3 JSON object (`alg` "EdDSA", unique names, `crit` as §4.1.11
  allows) and the RFC 8032 §5.1.6 signature over the RFC 7515 signing input,
  `encode_jws` writes the JWS of RFC 7515 §5.1 (`CompactCreation`).
* `decode_jws_rfc`: `decode_jws` reads the header, payload and signature
  back from that serialization, and the signing input it keeps is
  `JoseProtoSpec.signingInput JoseProtoSpec.base64url` (RFC 7515 5.2), for
  every implementation whose `decode` inverts `JoseProtoSpec.base64url`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose

namespace JoseCodecRfc

open JoseCodec

theorem framing_of_parts (h p s : Bytes) (nh : JoseProtoSpec.dot ∉ h)
    (np : JoseProtoSpec.dot ∉ p) (ns : JoseProtoSpec.dot ∉ s) :
    Framing (h ++ [JoseProtoSpec.dot] ++ p ++ [JoseProtoSpec.dot] ++ s) h.length
      (h.length + 1 + p.length) := by
  have spell : h ++ [JoseProtoSpec.dot] ++ p ++ [JoseProtoSpec.dot] ++ s =
      h ++ JoseProtoSpec.dot :: (p ++ JoseProtoSpec.dot :: s) := by simp
  rw [spell]
  refine ⟨scan_delimited _ _ nh, ?_, ?_, ?_⟩
  · have step := scan_after_prefix (h ++ [JoseProtoSpec.dot]) _ _ (scan_delimited p s np)
    simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using step
  · simp; omega
  · have step := scan_after_prefix (h ++ [JoseProtoSpec.dot] ++ p ++ [JoseProtoSpec.dot]) s _
      (scan_final s ns)
    simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using step

private theorem no_dot_take {w : Bytes} {start stop : Nat} (hf : FirstDot w start stop) :
    JoseProtoSpec.dot ∉ (w.drop start).take (stop - start) := by
  obtain ⟨lo, _, before, _⟩ := hf
  intro hm
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm
  simp only [List.length_take, List.length_drop] at hi
  have hget : w[start + i]? = some JoseProtoSpec.dot := by
    rw [List.getElem?_eq_getElem (by omega)]
    simp only [List.getElem_take, List.getElem_drop] at heq
    rw [heq]
  exact before (start + i) (by omega) (by omega) hget

private theorem no_dot_drop {w : Bytes} {start : Nat} (hf : FirstDot w start w.length) :
    JoseProtoSpec.dot ∉ w.drop start := by
  have := no_dot_take hf
  rwa [List.take_of_length_le (by simp)] at this

private theorem split_at (l : Bytes) (k : Nat) (x : Wire.Byte) (h : l[k]? = some x) :
    l = l.take k ++ x :: l.drop (k + 1) := by
  obtain ⟨hk, hx⟩ := List.getElem?_eq_some_iff.mp h
  conv_lhs => rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk]
  rw [hx]

theorem framing_decompose {w : Bytes} {a b : Nat} (hf : Framing w a b) :
    ∃ h p s, w = h ++ [JoseProtoSpec.dot] ++ p ++ [JoseProtoSpec.dot] ++ s ∧
      JoseProtoSpec.dot ∉ h ∧ JoseProtoSpec.dot ∉ p ∧ JoseProtoSpec.dot ∉ s ∧
      a = h.length ∧ b = h.length + 1 + p.length := by
  obtain ⟨fa, fb, hblt, fs⟩ := hf
  have hab : a + 1 ≤ b := fb.1
  have halt : a < w.length := by omega
  have wa : w[a]? = some JoseProtoSpec.dot := fa.2.2.2 halt
  have wb : w[b]? = some JoseProtoSpec.dot := fb.2.2.2 hblt
  exists w.take a, (w.drop (a + 1)).take (b - (a + 1)), w.drop (b + 1)
  refine ⟨?_, ?_, no_dot_take fb, ?_⟩
  · have e1 := split_at w a _ wa
    have wb' : (w.drop (a + 1))[b - (a + 1)]? = some JoseProtoSpec.dot := by
      rw [List.getElem?_drop, show a + 1 + (b - (a + 1)) = b by omega]
      exact wb
    have e2 := split_at (w.drop (a + 1)) (b - (a + 1)) _ wb'
    rw [List.drop_drop, show a + 1 + (b - (a + 1) + 1) = b + 1 by omega] at e2
    conv_lhs => rw [e1, e2]
    simp
  · have := no_dot_take fa
    simpa using this
  · exact ⟨no_dot_drop fs, by simp; omega, by simp; omega⟩

/-- RFC 7515 7.1 and 5.2 step 1: the translated framing accepts exactly the
wires made of three period-free segments joined by two periods, and
returns the positions of the two periods. -/
theorem split_rfc (wire : Slice U8) (first second : Usize) :
    compact.Compact.split wire = ok (.Ok (compact.Compact.mk first second)) ↔
      ∃ h p s, wire.val = h ++ [JoseProtoSpec.dot] ++ p ++ [JoseProtoSpec.dot] ++ s ∧
        JoseProtoSpec.dot ∉ h ∧ JoseProtoSpec.dot ∉ p ∧ JoseProtoSpec.dot ∉ s ∧
        first.val = h.length ∧ second.val = h.length + 1 + p.length := by
  rw [translated_split_iff]
  constructor
  · exact framing_decompose
  · rintro ⟨h, p, s, hbody⟩
    casesm* _ ∧ _
    have hw : wire.val = h ++ [JoseProtoSpec.dot] ++ p ++ [JoseProtoSpec.dot] ++ s := by assumption
    have nh : JoseProtoSpec.dot ∉ h := by assumption
    have np : JoseProtoSpec.dot ∉ p := by assumption
    have ns : JoseProtoSpec.dot ∉ s := by assumption
    have hf : first.val = h.length := by assumption
    have hs : second.val = h.length + 1 + p.length := by assumption
    rw [hw, hf, hs]
    exact framing_of_parts h p s nh np ns

/-- RFC 7515 7.1, 2; RFC 4648 5. With an `encode` that writes
`JoseProtoSpec.base64url`, the translated `encode_jws` writes the compact
serialization of the header, payload and signature into the output and
returns its length. -/
theorem encode_jws_rfc {B : Type} (impl : compact.Base64Url B)
    (encodes : ∀ raw output : Slice U8,
      (JoseProtoSpec.base64url raw.val).length ≤ output.length →
      ∃ n output', impl.encode raw output = ok (.Ok n, output') ∧
        n.val = (JoseProtoSpec.base64url raw.val).length ∧
        output'.val = JoseProtoSpec.base64url raw.val ++ output.val.drop n.val)
    (header payload output : Slice U8) (signature : Array U8 64#usize)
    (cap : (JoseProtoSpec.compact JoseProtoSpec.base64url header.val payload.val
      signature.val).length ≤ output.val.length) :
    ∃ stop final, compact.encode_jws impl header payload signature output = ok (.Ok stop, final) ∧
      final.val.take stop.val =
        JoseProtoSpec.compact JoseProtoSpec.base64url header.val payload.val signature.val := by
  obtain ⟨ec⟩ :=
    translated_encode_compact impl JoseProtoSpec.base64url encodes header payload output signature cap
  refine ⟨ec.stop, ec.final, ec.run, ?_⟩
  rw [ec.finalEq, ec.stopEq, List.take_left]

/-- RFC 7515 5.1, 7.1, 2; RFC 8037 3.1.1; RFC 4648 5. With an `encode` that
writes `JoseProtoSpec.base64url`, a protected header that meets RFC 7515
§5.1 step 3 and a signature that is RFC 8032 §5.1.6 Ed25519 signing of the
signing input, the translated `encode_jws` writes the compact JWS RFC 7515
§5.1 creates. -/
theorem encode_jws_creation_rfc {B : Type} (impl : compact.Base64Url B)
    (encodes : ∀ raw output : Slice U8,
      (JoseProtoSpec.base64url raw.val).length ≤ output.length →
      ∃ n output', impl.encode raw output = ok (.Ok n, output') ∧
        n.val = (JoseProtoSpec.base64url raw.val).length ∧
        output'.val = JoseProtoSpec.base64url raw.val ++ output.val.drop n.val)
    (reserved : Bytes → Prop) (privateKey : Bytes) (header payload output : Slice U8)
    (signature : Array U8 64#usize)
    (protectedHeader : ∃ members, JoseProtoSpec.JoseObject header.val members ∧
      JoseProtoSpec.NamesUnique members ∧
      JoseProtoSpec.lookup (JoseProtoSpec.utf8 "alg") members =
        some (.text (JoseProtoSpec.utf8 "EdDSA")) ∧
      JoseProtoSpec.CriticalProducer reserved members)
    (signed : signature.val = CryptoSpec.ed25519Sign privateKey
      (JoseProtoSpec.signingInput JoseProtoSpec.base64url header.val payload.val))
    (cap : (JoseProtoSpec.compact JoseProtoSpec.base64url header.val payload.val
      signature.val).length ≤ output.val.length) :
    ∃ stop final, compact.encode_jws impl header payload signature output = ok (.Ok stop, final) ∧
      JoseProtoSpec.CompactCreation reserved privateKey header.val payload.val
        (final.val.take stop.val) := by
  obtain ⟨stop, final, run, wrote⟩ := encode_jws_rfc impl encodes header payload output signature cap
  refine ⟨stop, final, run, ?_⟩
  exact ⟨protectedHeader, by rw [wrote, signed]⟩

/-- RFC 7515 5.2, 7.1, 2; RFC 4648 5. With a `decode` that inverts
`JoseProtoSpec.base64url`, the translated `decode_jws` reads the compact
serialization of a header, payload and 64-octet signature back into the
header, payload and signature, and the signing input it keeps is the
RFC's `signingInput`. -/
theorem decode_jws_rfc {B : Type} (impl : compact.Base64Url B)
    (decodes : ∀ (text : Slice U8) (raw : Bytes) (output : Slice U8),
      text.val = JoseProtoSpec.base64url raw → raw.length ≤ output.val.length →
      ∃ n final, impl.decode text output = ok (.Ok n, final) ∧
        n.val = raw.length ∧ final.val = raw ++ output.val.drop n.val)
    (rawHeader rawPayload rawSignature : Bytes) (wire header payload : Slice U8)
    (onWire : wire.val =
      JoseProtoSpec.compact JoseProtoSpec.base64url rawHeader rawPayload rawSignature)
    (signatureSize : rawSignature.length = 64)
    (headerFits : rawHeader.length ≤ header.val.length)
    (payloadFits : rawPayload.length ≤ payload.val.length) :
    ∃ decoded header' payload', compact.decode_jws impl wire header payload =
        ok (.Ok decoded, header', payload') ∧
      header'.val.take decoded.header_bytes.val = rawHeader ∧
      payload'.val.take decoded.payload_bytes.val = rawPayload ∧
      decoded.signature.val = rawSignature ∧
      wire.val.take decoded.signing_end.val =
        JoseProtoSpec.signingInput JoseProtoSpec.base64url rawHeader rawPayload := by
  obtain ⟨res⟩ :=
    translated_decode_compact impl JoseProtoSpec.base64url decodes JoseProtoSpec.base64url_no_dot
      rawHeader rawPayload rawSignature wire header payload onWire signatureSize headerFits
      payloadFits
  exists res.decoded, res.header', res.payload'
  refine ⟨res.run, ?_, ?_, ?_⟩
  · rw [res.headerOut, res.headerLen, List.take_left]
  · rw [res.payloadOut, res.payloadLen, List.take_left]
  · exact ⟨res.sigVal, res.signing⟩

end JoseCodecRfc
