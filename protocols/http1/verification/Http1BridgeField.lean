import FictionetProtoHttp1
import Http1BridgeClass
import Http1Reference.Token

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes by_octet)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge

/-- The quoted-pair character class (RFC 9110 5.6.4). -/
theorem is_pair_spec (b : U8) :
    http1.field.is_pair b = ok (isQuotedPairChar (specByte b)) := by
  unfold http1.field.is_pair
  congr 1
  exact by_octet (fun b => decide (b = 9#u8) ||
    (decide (b >= 32#u8) && (b != 127#u8))) isQuotedPairChar (by decide +kernel) b

/-- The unescaped quoted-string character class (RFC 9110 5.6.4). -/
theorem is_qdtext_spec (b : U8) :
    http1.field.is_qdtext b = ok (isQdtext (specByte b)) := by
  unfold http1.field.is_qdtext
  congr 1
  exact by_octet (fun b => decide (b = 9#u8) ||
    (((decide (b >= 32#u8) && (b != 127#u8)) && (b != 34#u8)) &&
      (b != 92#u8))) isQdtext (by decide +kernel) b

/-- The compression transfer-coding names, including RFC 9112 aliases. -/
theorem compression_spec (nm : Slice U8) :
    http1.field.compression nm = ok (isCompressionCoding ⟨sb nm, []⟩) := by
  unfold http1.field.compression
  simp only [lift, same_spec, bind_ok]
  congr 1
  change ((((decide (lowerBytes (sb nm) = str "compress") ||
    decide (lowerBytes (sb nm) = str "x-compress")) ||
    decide (lowerBytes (sb nm) = str "deflate")) ||
    decide (lowerBytes (sb nm) = str "gzip")) ||
    decide (lowerBytes (sb nm) = str "x-gzip")) = _
  simp only [isCompressionCoding, ciEq]
  have hc : lowerBytes (str "compress") = str "compress" := by decide +kernel
  have hxc : lowerBytes (str "x-compress") = str "x-compress" := by decide +kernel
  have hd : lowerBytes (str "deflate") = str "deflate" := by decide +kernel
  have hg : lowerBytes (str "gzip") = str "gzip" := by decide +kernel
  have hxg : lowerBytes (str "x-gzip") = str "x-gzip" := by decide +kernel
  simp only [hc, hxc, hd, hg, hxg, Bool.or_assoc, Bool.beq_eq_decide_eq]

#print axioms is_pair_spec
#print axioms is_qdtext_spec
#print axioms compression_spec

end Http1Bridge
