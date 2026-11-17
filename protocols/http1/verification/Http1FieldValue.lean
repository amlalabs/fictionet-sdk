module

public import FictionetProtoHttp1.Groups.http1_field_value_FieldValue
public import Http1ChunkLine
public import Http1FieldValueFacts

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecInputProofs Http1ChunkLine Http1FieldValueFacts

namespace Http1FieldValue

/-- The translated predicate is precisely field-vchar, SP or HTAB from
RFC 9110 5.5. Every octet is covered, including obs-text and controls. -/
theorem has_spec (b : U8) :
    http1.field_value.FieldValue.Insts.Fictionet_codecAsciiClass.has b =
      ok (rawByte (specByte b)) := by
  unfold http1.field_value.FieldValue.Insts.Fictionet_codecAsciiClass.has
  congr 1
  exact by_octet (fun b => (b = 9#u8) || ((b >= 32#u8) && (b != 127#u8)))
    rawByte (by decide) b

/-- For every input the translated block scan returns normally and gives
the exact prefix in the RFC field byte grammar. It calls the shared
scanner theorem rather than unfolding that scanner. -/
theorem field_value_run_spec (bytes : Slice U8) :
    ∃ n, http1.field_value.field_value_run bytes = ok n ∧
      Prefix (specBytes bytes.val) n.val := by
  obtain ⟨n, hn, hv⟩ := leading_spec
    http1.field_value.FieldValue.Insts.Fictionet_codecAsciiClass
    (fun b => rawByte (specByte b)) has_spec bytes
  refine ⟨n, hn, ?_⟩
  simpa only [Prefix, specBytes, List.takeWhile_map, List.length_map, cnt,
    Function.comp_def] using hv

/-- The helper never reports a byte beyond the first invalid control or
line ending. The enclosing reader decides what that next byte means. -/
theorem field_value_run_boundary (bytes : Slice U8) :
    ∃ n, http1.field_value.field_value_run bytes = ok n ∧
      n.val ≤ bytes.val.length ∧
      Http1Spec.star (Http1Spec.oneOf rawByte) ((specBytes bytes.val).take n.val) ∧
      ∀ x, (specBytes bytes.val)[n.val]? = some x → rawByte x = false := by
  obtain ⟨n, hn, hp⟩ := field_value_run_spec bytes
  obtain ⟨hb, hg, he⟩ := prefix_boundary hp
  exact ⟨n, hn, by simpa [specBytes] using hb, hg, he⟩

#print axioms has_spec
#print axioms field_value_run_spec
#print axioms field_value_run_boundary

end Http1FieldValue
