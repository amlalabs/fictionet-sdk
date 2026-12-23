module

public import HttpsigProofs.Lemmas.Coverage
public import HttpsigProofs.Top.FieldBinary
public import FictionetProtoHttpsig.Groups.signature_value_Combined
public import FictionetProtoHttpsig.Groups.signature_value_ByteMode

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- Field names determine which occurrences contribute. Only matching
    occurrences require equal reads of their field values. -/
def FieldReadsAgree (fieldName : Slice U8) (fields : Slice signature.Field) (a b : Slice U8) : Prop :=
  ∀ (index : Usize) (field : signature.Field), Slice.index_usize fields index = .ok field →
    sf.Span.of field.name a = sf.Span.of field.name b ∧
    ∀ spelling, sf.Span.of field.name a = .ok (.Ok spelling) →
      signature.value.equal_ci spelling fieldName = .ok true →
      sf.Span.of field.value a = sf.Span.of field.value b

/-- Changing the octets of an unselected field occurrence in the same field
    layout leaves the translated ordinary field combination result unchanged. -/
theorem combine_fields_covered_reads (fieldName : Slice U8) (fields : Slice signature.Field)
    (a b out : Slice U8) (agree : FieldReadsAgree fieldName fields a b) :
    signature.value.combine_fields fieldName fields a out =
      signature.value.combine_fields fieldName fields b out :=
  combine_fields_ext fieldName fields a b out agree

/-- Binary serialization depends on the field names and the matching values
    in the shared field layout. Its complete result includes both buffers. -/
theorem write_binary_field_covered_reads
    (fieldName : Slice U8) (fields : Slice signature.Field)
    (a b scratch out : Slice U8) (agree : FieldReadsAgree fieldName fields a b) :
    signature.value.write_binary_field fieldName fields a scratch out =
      signature.value.write_binary_field fieldName fields b scratch out :=
  write_binary_field_ext fieldName fields a b scratch out agree

/-- Only field-name reads and matching value reads matter to a covered field.
    The field metadata and the header/trailer ranges are shared. -/
theorem write_field_covered_reads
    (fieldName key : Slice U8) (flags : U8) (messageFields : signature.Fields)
    (left right : signature.Context) (scratch : signature.Scratch) (out : Slice U8)
    (geometry : left.fields = right.fields)
    (agree : ∀ range selected, signature.value.selected_fields right.fields range = .ok (.Ok selected) →
      FieldReadsAgree fieldName selected left.bytes right.bytes) :
    signature.value.write_field fieldName key flags messageFields left scratch out =
      signature.value.write_field fieldName key flags messageFields right scratch out :=
  write_field_ext fieldName key flags messageFields left right scratch out geometry
    (fun range selected h => write_binary_field_covered_reads fieldName selected left.bytes right.bytes
      scratch.bytes out (agree range selected h))
    (fun range selected buf h => combine_fields_covered_reads fieldName selected left.bytes right.bytes
      buf (agree range selected h))

/-- A field component selected from a request depends on that field's reads
    under ordinary, structured, dictionary-member, and binary processing. -/
theorem request_field_write_covered_reads
    (fieldName key : Slice U8) (flags : U8) (request : signature.Request)
    (left right : signature.Context) (scratch : signature.Scratch) (out : Slice U8)
    (classified : signature.derived fieldName = .ok .Field)
    (geometry : left.fields = right.fields)
    (agree : ∀ range selected, signature.value.selected_fields right.fields range = .ok (.Ok selected) →
      FieldReadsAgree fieldName selected left.bytes right.bytes) :
    signature.value.write_request fieldName key flags request left scratch out =
      signature.value.write_request fieldName key flags request right scratch out := by
  rw [write_request_field fieldName key flags request left scratch out classified,
    write_request_field fieldName key flags request right scratch out classified]
  exact write_field_covered_reads fieldName key flags request.fields left right scratch out geometry agree

end HttpsigInterface
