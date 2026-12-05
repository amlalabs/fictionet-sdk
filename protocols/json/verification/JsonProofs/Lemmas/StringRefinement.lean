module

public import JsonProofs.Lemmas.ScannedNames
import all JsonProofs.Lemmas.Interface

public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- The scanner's decoded-byte count is the interface UTF-8 byte count
of the same decoded scalars, including characters spelled with escapes. -/
theorem StringBody.decoded_bytes (body : StringBody input start ending codes bytes spelling)
    (agreement : chars.map Char.toNat = codes.map (·.val)) :
    stringBytes chars = bytes := by
  induction body generalizing chars with
  | close _ _ =>
    have empty : chars = [] := List.map_eq_nil_iff.mp agreement
    subst chars
    rfl
  | @scalar _ _ _ code _ width _ _ _ _ _ _ _ measured _ ih =>
    cases chars with
    | nil => simp at agreement
    | cons char tail =>
      obtain ⟨sameCode, sameTail⟩ := List.cons.inj agreement
      obtain ⟨expected, evaluated, widthBytes⟩ := lexerUtf8Width code char sameCode.symm
      have sameWidth := ok_injective (measured.symm.trans evaluated)
      rw [sameWidth]
      simp only [stringBytes, String.ofList_cons, String.utf8ByteSize_append,
        String.utf8ByteSize_singleton]
      rw [widthBytes, ← stringBytes, ih sameTail]

/-- The general parser admits either spelling and shares the same
decoded-byte budget as the canonical parser. -/
theorem parse_general_string_iff (input : Slice U8) (start ending : Usize)
    (limits : fictionet_proto_json.Limits) :
    parse.string input start limits .Alternate = ok (.Ok ending) ↔
      ∃ actual, QuotedBody input start ending limits.string_bytes_max actual := by
  simp only [← scan_string_iff]
  have total := scan_string_spec input start limits.string_bytes_max
  cases evaluated : lex.scan_string input start limits.string_bytes_max with
  | div => simp [evaluated] at total
  | vis _ _ => simp [evaluated] at total
  | ret outcome =>
    cases outcome with
    | Err _ =>
      simp [parse.string, evaluated, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok pair =>
      obtain ⟨next, actual⟩ := pair
      simp [parse.string, evaluated, parse.check_spelling, core.result.Result.Insts.CoreOpsTry.branch]

/-- Successful reads in both modes provide the semantic string used for
member ordering, satisfying the interface byte and Unicode requirements. -/
theorem parse_string_fits (nodeCapacity : Nat)
    (parsed : parse.string input start limits required = ok (.Ok ending)) :
    ∃ (actual : Spelling) (first : Usize) (chars : List Char),
      (required = .Canonical → actual = .Canonical) ∧
      start + 1#usize = ok first ∧ NameScalars input first chars ∧
      FitsString ⟨limits.input_bytes_max.val, limits.depth_max.val, limits.object_members_max.val,
        limits.string_bytes_max.val, nodeCapacity⟩ chars := by
  have quoted : ∃ actual, (required = .Canonical → actual = .Canonical) ∧
      QuotedBody input start ending limits.string_bytes_max actual := by
    cases required with
    | Canonical =>
      exact ⟨.Canonical, fun _ => rfl, (parse_canonical_string_iff ..).mp parsed⟩
    | Alternate =>
      obtain ⟨actual, body⟩ := (parse_general_string_iff ..).mp parsed
      exact ⟨actual, by simp, body⟩
  obtain ⟨actual, allowedSpelling, first, codes, bytes, _, advance, body, budget⟩ := quoted
  obtain ⟨chars, names, agreement, interoperable⟩ := body.name_scalars
  exact ⟨actual, first, chars, allowedSpelling, advance, names,
    ⟨(body.decoded_bytes agreement).le.trans budget, interoperable⟩⟩

end JsonProtoSpec
