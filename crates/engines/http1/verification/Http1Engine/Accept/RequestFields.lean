import Http1Engine.Accept.RequestHead
import Http1Engine.Effect.Fields.Readback
import Http1Engine.Effect.Http1.ReceivedRequest
import Http1Engine.Effect.Http1.RequestFieldValues

/-! # Optional field queries on the ordinary request head -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 fictionet_proto_http1
open Http1AcceptanceRequestHead Http1EngineRuns

namespace Http1AcceptanceRequestFields

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : http1.send.Knowledge K) (cC : Clock C)

private theorem field_name_length (i : Nat) (index : i < postFields.length) :
    (postFields[i].name.length = 4) ∨ (postFields[i].name.length = 14) := by
  have which : i = 0 ∨ i = 1 := by change i < 2 at index; omega
  rcases which with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem field_absent_for_length
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    {d d' : http1.decoder.Decoder HEAD LINES} {seg bytes : Slice U8} {answer : http1.decoder.Step}
    (decoder : s.decoder = d') (readback : PostHeadReadback d d' seg bytes answer)
    (octets : Http1.octets aR aM cB hH kK cC s = ok bytes)
    (key : Slice U8) (keyLength : key.val.length = 2 ∨ key.val.length = 7) :
    rules.Http1.request_field_values aR aM cB hH kK cC s key = ok none := by
  apply request_field_values_absent aR aM cB hH kK cC s key bytes s.decoder.fields rfl octets
  intro i inside
  have dInside : i.val < d'.fields.val := by simpa only [decoder] using inside
  have index : i.val < postFields.length := by simpa only [readback.fieldCount] using dInside
  obtain ⟨raw, stored, nameRead, _⟩ := readback.parsed.fields i.val index
  have knownLen := field_name_length i.val index
  have nameLen := congrArg List.length nameRead
  have bounded : raw.start.val ≤ raw.name_end.val ∧ raw.name_end.val ≤ bytes.val.length := by
    by_contra invalid
    have noName : Http1Bridge.Field.seg bytes.val raw.start.val raw.name_end.val = [] := by
      simp [Http1Bridge.Field.seg, Http1Bridge.range, invalid, Http1ChunkLine.specBytes]
    rw [noName] at nameLen
    simp only [List.length_nil] at nameLen
    omega
  obtain ⟨row, readRow, start, stop⟩ := decoder_field_name_readback d' i raw dInside stored
  obtain ⟨label, readLabel, labelBytes⟩ := part_spec bytes row.name.start row.name.end
    (by rw [start, stop]; exact bounded.1) (by rw [stop]; exact bounded.2)
  have lengthEq : label.val.length = postFields[i.val].name.length := by
    rw [Http1Bridge.Field.seg_length bytes.val bounded.1 bounded.2] at nameLen
    rw [labelBytes, List.length_drop, List.length_take, start, stop, min_eq_left bounded.2]
    exact nameLen
  have different : label.val.length ≠ key.val.length := by omega
  refine ⟨row, label, ?_⟩
  exact ⟨by rw [decoder]; exact readRow, readLabel, field_names_ne_of_length label key different⟩

/-- The parsed ordinary request offers neither transfer codings nor an
upgrade. Both absent results are reads of the actual engine queries. -/
theorem request_option_fields_absent
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    {d d' : http1.decoder.Decoder HEAD LINES} {seg bytes : Slice U8} {answer : http1.decoder.Step}
    (decoder : s.decoder = d') (readback : PostHeadReadback d d' seg bytes answer)
    (octets : Http1.octets aR aM cB hH kK cC s = ok bytes) :
    rules.Http1.request_field_values aR aM cB hH kK cC s requestTeName = ok none ∧
    rules.Http1.request_field_values aR aM cB hH kK cC s requestUpgradeName = ok none := by
  constructor
  · exact field_absent_for_length aR aM cB hH kK cC s decoder readback octets requestTeName (Or.inl rfl)
  · exact field_absent_for_length aR aM cB hH kK cC s decoder readback octets requestUpgradeName (Or.inr rfl)

end Http1AcceptanceRequestFields
