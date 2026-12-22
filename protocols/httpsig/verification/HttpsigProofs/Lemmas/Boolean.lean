module

public import HttpsigProofs.Lemmas.Copy
public import HttpsigProofs.Lemmas.Lexical
public import FictionetProtoHttpsig.Groups.sf_Reader_boolean
public import FictionetProtoHttpsig.Groups.sf_serialize_write_bare
import all FictionetProtoHttpsig.Groups.sf_Reader_bare
import all FictionetProtoHttpsig.Groups.sf_Reader_boolean
import all FictionetProtoHttpsig.Groups.sf_Reader_peek
import all FictionetProtoHttpsig.Groups.sf_serialize_emit_bare
import all FictionetProtoHttpsig.Groups.sf_serialize_write_bare

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- RFC 9651 §4.2.8 after the opening question mark. -/
def booleanDigit (digit : Option U8) : Option sf.Truth :=
  if digit = some 48#u8 then some .False
  else if digit = some 49#u8 then some .True
  else none

private theorem boolean_digit_on_wire (value : Option U8) :
    booleanDigit value =
      (match value.getD 0#u8 with
      | 48#uscalar => some .False
      | 49#uscalar => some .True
      | _ => none) := by
  cases value with
  | none => rfl
  | some c =>
    simp only [Option.getD_some]
    split
    · rfl
    · rfl
    · rename_i notFalse notTrue
      have noFalse : c ≠ 48#u8 := notFalse
      have noTrue : c ≠ 49#u8 := notTrue
      simp [booleanDigit, noFalse, noTrue]

private theorem bare_question (reader : sf.Reader) (input : Slice U8)
    (opening : input.val[reader.at.val]? = some 63#u8) :
    sf.Reader.bare reader input = sf.Reader.boolean reader input := by
  simp only [sf.Reader.bare, sf.Reader.peek, byte_at, opening, Option.getD_some, bind_ok]
  rfl

private theorem digit_in_bounds (input : Slice U8) (pos : Usize)
    (matched : input.val[pos.val]?.getD 0#u8 ≠ 0#u8) : pos.val < input.val.length := by
  by_contra! eof
  simp [List.getElem?_eq_none eof] at matched

/-- On the Boolean branch, the translated Bare Item reader accepts exactly
    the two RFC Boolean prefixes, consumes two bytes, and keeps its arena.
    A missing or different second byte reports a syntax error after the marker. -/
theorem boolean_refines (reader : sf.Reader) (input : Slice U8)
    (opening : input.val[reader.at.val]? = some 63#u8) :
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧
      next.used = reader.used ∧
      match booleanDigit input.val[reader.at.val + 1]? with
      | some truth =>
        result = .Ok (.Boolean truth) ∧ next.at.val = reader.at.val + 2
      | none =>
        result = .Err .Syntax ∧ next.at.val = reader.at.val + 1 := by
  have bound : reader.at.val < input.val.length := by
    by_contra! pastEnd
    simp [List.getElem?_eq_none pastEnd] at opening
  have capacity := Slice.length_ineq input
  obtain ⟨digitPos, consumeMarker, digitPosEq⟩ := returns
    (Usize.add_spec (x := reader.at) (y := 1#usize) (by scalar_tac))
  have digitPosVal : digitPos.val = reader.at.val + 1 := digitPosEq
  rw [bare_question reader input opening, sf.Reader.boolean, consumeMarker]
  simp only [bind_ok, sf.Reader.peek, byte_at, digitPosVal]
  generalize digitEq : input.val[reader.at.val + 1]? = digit
  split
  · rename_i digitIsFalse
    have inside := digit_in_bounds input digitPos (by rw [digitPosVal, digitEq, digitIsFalse]; decide)
    obtain ⟨stop, consumeDigit, stopEq⟩ := returns
      (Usize.add_spec (x := digitPos) (y := 1#usize) (by scalar_tac))
    refine ⟨.Ok (.Boolean .False), { reader with «at» := stop }, ?_, rfl, ?_⟩
    · simp [consumeDigit, bind_ok]
    · rw [boolean_digit_on_wire, digitIsFalse]
      refine ⟨rfl, ?_⟩
      change stop.val = reader.at.val + 2
      omega
  · rename_i digitIsTrue
    have inside := digit_in_bounds input digitPos (by rw [digitPosVal, digitEq, digitIsTrue]; decide)
    obtain ⟨stop, consumeDigit, stopEq⟩ := returns
      (Usize.add_spec (x := digitPos) (y := 1#usize) (by scalar_tac))
    refine ⟨.Ok (.Boolean .True), { reader with «at» := stop }, ?_, rfl, ?_⟩
    · simp [consumeDigit, bind_ok]
    · rw [boolean_digit_on_wire, digitIsTrue]
      refine ⟨rfl, ?_⟩
      change stop.val = reader.at.val + 2
      omega
  · rename_i notFalse notTrue
    have noFalse : digit ≠ some 48#u8 := fun eq =>
      notFalse (congrArg (fun d : Option U8 => d.getD 0#u8) eq)
    have noTrue : digit ≠ some 49#u8 := fun eq =>
      notTrue (congrArg (fun d : Option U8 => d.getD 0#u8) eq)
    refine ⟨.Err .Syntax, { reader with «at» := digitPos }, rfl, rfl, ?_⟩
    simp [booleanDigit, noFalse, noTrue, digitPosVal]

private theorem rfc_boolean_rejected (body : List Char)
    (noZero : body.head? ≠ some '0') (noOne : body.head? ≠ some '1') :
    StructuredFields.bare ('?' :: body) = none := by
  rw [StructuredFields.bare.eq_7]
  · rfl
  · decide
  · intros; contradiction
  · decide
  · intro rest _ shape
    subst body
    exact noZero rfl
  · intro rest _ shape
    subst body
    exact noOne rfl
  · decide

private theorem boolean_digit_chars (c : U8) :
    (charOf c = '0' ↔ c = 48#u8) ∧ (charOf c = '1' ↔ c = 49#u8) := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256,
      (charOf (octet i) = '0' ↔ octet i = 48#u8) ∧
      (charOf (octet i) = '1' ↔ octet i = 49#u8) := by decide +kernel
  let i : Fin 256 := ⟨c.val, by scalar_tac⟩
  have eq : octet i = c := by
    apply UScalar.eq_imp
    simp [octet, i]
  simpa only [eq] using checked i

/-- At an opening question mark, the translated reader agrees with the RFC
    Boolean prefix and leaves the cursor in bounds even on syntax failure. -/
theorem boolean_prefix_refines (reader : sf.Reader) (input : Slice U8) (body : List U8)
    (opening : input.val.drop reader.at.val = 63#u8 :: body) :
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧ next.used = reader.used ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      match StructuredFields.bare ('?' :: body.map charOf) with
      | some (.boolean value, tail) =>
        result = .Ok (.Boolean (if value then .True else .False)) ∧
          (input.val.drop next.at.val).map charOf = tail
      | _ => result = .Err .Syntax := by
  have first : input.val[reader.at.val]? = some 63#u8 := by
    simpa [List.head?_eq_getElem?, List.getElem?_drop] using congrArg List.head? opening
  have digit : input.val[reader.at.val + 1]? = body.head? := by
    have dropDigit := congrArg (fun xs : List U8 => xs[1]?) opening
    change (input.val.drop reader.at.val)[1]? = (63#u8 :: body)[1]? at dropDigit
    rw [List.getElem?_drop] at dropDigit
    simpa only [List.head?_eq_getElem?, List.getElem?_cons_succ] using dropDigit
  have size := congrArg List.length opening
  simp only [List.length_drop, List.length_cons] at size
  obtain ⟨result, next, run, used, agrees⟩ := boolean_refines reader input first
  rw [digit] at agrees
  refine ⟨result, next, run, used, ?_⟩
  have wrongDigit (badDigit : booleanDigit body.head? = none)
      (rfc : StructuredFields.bare ('?' :: body.map charOf) = none) :
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      match StructuredFields.bare ('?' :: body.map charOf) with
      | some (.boolean value, tail) =>
        result = .Ok (.Boolean (if value then .True else .False)) ∧
          (input.val.drop next.at.val).map charOf = tail
      | _ => result = .Err .Syntax := by
    rw [badDigit] at agrees
    obtain ⟨syntaxError, stop⟩ := agrees
    rw [rfc]
    exact ⟨by omega, by omega, syntaxError⟩
  cases body with
  | nil =>
    exact wrongDigit rfl (rfc_boolean_rejected [] (by decide) (by decide))
  | cons c rest =>
    by_cases zero : c = 48#u8
    · subst c
      change result = .Ok (.Boolean .False) ∧ next.at.val = reader.at.val + 2 at agrees
      obtain ⟨rfl, stop⟩ := agrees
      have drop : input.val.drop next.at.val = rest := by
        rw [stop, ← List.drop_drop, opening]
        rfl
      simp only [List.length_cons] at size
      exact ⟨by omega, by omega, rfl, congrArg (List.map charOf) drop⟩
    · by_cases one : c = 49#u8
      · subst c
        change result = .Ok (.Boolean .True) ∧ next.at.val = reader.at.val + 2 at agrees
        obtain ⟨rfl, stop⟩ := agrees
        have drop : input.val.drop next.at.val = rest := by
          rw [stop, ← List.drop_drop, opening]
          rfl
        simp only [List.length_cons] at size
        exact ⟨by omega, by omega, rfl, congrArg (List.map charOf) drop⟩
      · have cls := boolean_digit_chars c
        exact wrongDigit (by simp [booleanDigit, zero, one])
          (rfc_boolean_rejected _ (by simpa using (show charOf c ≠ '0' from fun h => zero (cls.1.mp h)))
            (by simpa using (show charOf c ≠ '1' from fun h => one (cls.2.mp h))))

/-- Canonical encoding of a Boolean per RFC 9651 §4.1.9. -/
def booleanOctets (truth : sf.Truth) : List U8 :=
  [63#u8, match truth with | .False => 48#u8 | .True => 49#u8]

private theorem boolean_octets_length (truth : sf.Truth) : (booleanOctets truth).length = 2 := rfl

private def booleanSlice (truth : sf.Truth) : Slice U8 :=
  Array.to_slice (Array.make 2#usize (booleanOctets truth) (boolean_octets_length truth))

private theorem boolean_slice_bytes (truth : sf.Truth) :
    (booleanSlice truth).val = booleanOctets truth := by
  simp [booleanSlice]

private theorem emit_boolean (input out : Slice U8) (writer : sf.payload.Writer)
    (truth : sf.Truth) :
    sf.serialize.emit_bare input writer out (.Boolean truth) =
      sf.payload.Writer.copy writer out (booleanSlice truth) := by
  cases truth <;> simp [sf.serialize.emit_bare, booleanSlice, booleanOctets, lift, bind_ok]

private theorem branch_unit :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok ()) =
      .ok (.Continue ()) := by
  obtain ⟨branch, run, eq⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) ())
  subst branch
  exact run

/-- With two output slots, translated Boolean serialization writes the
    exact RFC octets and the translated Bare Item decoder reads the same value. -/
theorem boolean_roundTrip (input out : Slice U8) (truth : sf.Truth)
    (room : 2 ≤ out.val.length) :
    ∃ encoded next,
      sf.serialize.write_bare input (.Boolean truth) out = .ok (.Ok 2#usize, encoded) ∧
      encoded.val.length = out.val.length ∧
      encoded.val[0]? = (booleanOctets truth)[0]? ∧
      encoded.val[1]? = (booleanOctets truth)[1]? ∧
      sf.Reader.bare ⟨0#usize, 0#usize⟩ encoded = .ok (.Ok (.Boolean truth), next) ∧
      next.at.val = 2 ∧ next.used = 0#usize := by
  let writer : sf.payload.Writer := ⟨0#usize⟩
  have sourceLength : (booleanSlice truth).val.length = 2 := by
    rw [boolean_slice_bytes]
    simp [booleanOctets]
  have fits : writer.at.val + (booleanSlice truth).val.length ≤ out.val.length := by
    simpa [writer, sourceLength] using room
  have copy := copy_capacity writer out (booleanSlice truth) (by simp [writer])
  rw [ite_eq_left fits] at copy
  obtain ⟨stop, encoded, copied, stopPos, _, size, selected⟩ := copy
  have stopEq : stop.at = 2#usize := by
    apply UScalar.eq_imp
    simpa [writer, sourceLength] using stopPos
  have first : encoded.val[0]? = (booleanOctets truth)[0]? := by
    simpa [writer, boolean_slice_bytes, boolean_octets_length] using selected 0
  have second : encoded.val[1]? = (booleanOctets truth)[1]? := by
    simpa [writer, boolean_slice_bytes, boolean_octets_length] using selected 1
  have opening : encoded.val[(0#usize).val]? = some 63#u8 := by
    simpa [booleanOctets] using first
  obtain ⟨result, next, read, used, value⟩ := boolean_refines ⟨0#usize, 0#usize⟩ encoded opening
  have returned : result = .Ok (.Boolean truth) ∧ next.at.val = 2 := by
    cases truth <;> simpa [booleanOctets, booleanDigit, second] using value
  refine ⟨encoded, next, ?_, size, first, second, returned.1 ▸ read, returned.2, used⟩
  have written :
      sf.payload.Writer.copy ⟨0#usize⟩ out (booleanSlice truth) = .ok (.Ok (), stop, encoded) :=
    copied
  simp only [sf.serialize.write_bare, emit_boolean, written, bind_ok]
  change (do
    let control ← core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok ())
    match control with
    | .Continue _ => ok ((.Ok stop.at : core.result.Result Usize sf.Error), encoded)
    | .Break residual => do
      let refusal ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Usize (core.convert.FromSame sf.Error) residual
      ok (refusal, encoded)) = ok (.Ok 2#usize, encoded)
  simp only [branch_unit, bind_ok, stopEq]

end HttpsigInterface
