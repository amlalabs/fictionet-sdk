module

public import HttpsigProofs.Lemmas.SignatureEquality
import all FictionetProtoHttpsig.Groups.signature_value_write_status

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

def decimalDigitOctet (digit : Nat) : U8 :=
  U8.ofNatCore (48 + digit % 10) (by change 48 + digit % 10 < 256; omega)

def statusOctets (status : Nat) : List U8 :=
  [decimalDigitOctet (status / 100), decimalDigitOctet (status / 10), decimalDigitOctet status]

private theorem write_digit (out : Slice U8) (pos : Usize) (digit : U16)
    (small : digit.val < 10) (room : pos.val < out.val.length) :
    ∃ octet encoded,
      (48#u8 + UScalar.cast .U8 digit) = Result.ok octet ∧
      Slice.update out pos octet = .ok encoded ∧ octet = decimalDigitOctet digit.val ∧
      OutputAt out encoded pos.val [octet] := by
  let casted := UScalar.cast .U8 digit
  have castEq : casted.val = digit.val := by
    exact UScalar.cast_val_mod_pow_of_inBounds_eq .U8 digit (by change digit.val < 256; omega)
  obtain ⟨octet, add, byte⟩ := returns (U8.add_spec (x := 48#u8) (y := casted) (by scalar_tac))
  have octetEq : octet = decimalDigitOctet digit.val := by
    apply UScalar.eq_imp
    simpa [decimalDigitOctet, castEq, Nat.mod_eq_of_lt small] using byte
  obtain ⟨encoded, update, set⟩ := returns (Slice.update_spec out pos octet room)
  have contents : encoded.val = out.val.set pos.val octet := by simp [set]
  refine ⟨octet, encoded, add, update, octetEq, by simp [contents], ?_⟩
  intro i
  rw [contents]
  by_cases equal : i = pos.val
  · subst i
    simp [List.getElem?_set_self room]
  · have outside : ¬ (pos.val ≤ i ∧ i < pos.val + [octet].length) := by simp; omega
    rw [ite_eq_right outside, List.getElem?_set_ne (Ne.symm equal)]

/-- Exactly three decimal octets are written for each valid HTTP status. -/
theorem write_status_refines (status : U16) (out : Slice U8)
    (within : 100 ≤ status.val ∧ status.val ≤ 599) (room : 3 ≤ out.val.length) :
    ∃ encoded, signature.value.write_status status out = .ok (.Ok 3#usize, encoded) ∧
      OutputAt out encoded 0 (statusOctets status.val) := by
  obtain ⟨hundred, divideHundred, hundreds⟩ := returns (U16.div_spec status (y := 100#u16) (by decide))
  have hundredVal : hundred.val = status.val / 100 := hundreds
  obtain ⟨ten, divideTen, _⟩ := returns (U16.div_spec status (y := 10#u16) (by decide))
  obtain ⟨tens, tensRun, tensEq⟩ := returns (U16.rem_spec ten (y := 10#u16) (by decide))
  have tensVal : tens.val = ten.val % 10 := tensEq
  obtain ⟨ones, onesRun, onesEq⟩ := returns (U16.rem_spec status (y := 10#u16) (by decide))
  have onesVal : ones.val = status.val % 10 := onesEq
  obtain ⟨a, afterA, addedA, wroteA, byteA, layoutA⟩ :=
    write_digit out 0#usize hundred (by omega) (by simp; omega)
  obtain ⟨b, afterB, addedB, wroteB, byteB, layoutB⟩ :=
    write_digit afterA 1#usize tens (by omega) (by simp [layoutA.1]; omega)
  obtain ⟨c, encoded, addedC, wroteC, byteC, layoutC⟩ :=
    write_digit afterB 2#usize ones (by omega) (by simp [layoutB.1, layoutA.1]; omega)
  refine ⟨encoded, ?_, ?_⟩
  · simp [signature.value.write_status, within.1, within.2, show ¬ out.val.length < 3 by omega, lift,
      divideHundred, divideTen, tensRun, onesRun, addedA, addedB, addedC, wroteA, wroteB, wroteC]
  · have first := outputAt_prepend out afterA encoded 0 a [b, c] (by simpa using layoutA) (by
      exact outputAt_prepend afterA afterB encoded 1 b [c] (by simpa using layoutB) (by simpa using layoutC))
    have tenVal : ten.val = status.val / 10 := ‹_›
    simpa [statusOctets, byteA, byteB, byteC, hundredVal, tensVal, tenVal, onesVal, decimalDigitOctet,
      Nat.mod_mod] using first

theorem status_octets_chars (status : Nat) (valid : 100 ≤ status ∧ status ≤ 599) :
    (statusOctets status).map charOf = StructuredFields.natDigits status := by
  have byte (digit : Nat) : charOf (decimalDigitOctet digit) = Char.ofNat (48 + digit % 10) := rfl
  have quotient : status / 10 / 10 = status / 100 := by rw [Nat.div_div_eq_div_mul]
  have hundredsLt : status / 100 < 10 := by omega
  have tensGt : ¬ status / 10 < 10 := by omega
  have statusGt : ¬ status < 10 := by omega
  simp [statusOctets, byte, StructuredFields.natDigits, StructuredFields.decimalDigits, quotient,
    hundredsLt, tensGt, statusGt]

/-- The response component emits the three-digit status of the target. -/
theorem response_status_value_writes (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (response : signature.Response) (message : context.message = .Response response)
    (identifier argument : Slice U8)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok argument)
    (noRelated : component.flags &&& signature.REQ = 0#u8)
    (statusName : identifier.val = [64#u8, 115#u8, 116#u8, 97#u8, 116#u8, 117#u8, 115#u8])
    (valid : 100 ≤ response.status.val ∧ response.status.val ≤ 599)
    (capacity : SignatureScratchCapacity) :
    SignatureValueWrites input component context capacity (statusOctets response.status.val) := by
  intro scratch out supplied room
  obtain ⟨encoded, run, wrote⟩ := write_status_refines response.status out valid (by simpa [statusOctets] using room)
  have atSign : Slice.index_usize identifier 0#usize = .ok 64#u8 := by
    simp [Slice.index_usize, statusName]
  refine ⟨3#usize, scratch, (fun s => s), encoded, ?_, by simp [statusOctets], wrote, supplied⟩
  have isStatus : signature.equal identifier (Array.to_slice (Array.make 7#usize
      [64#u8, 115#u8, 116#u8, 97#u8, 116#u8, 117#u8, 115#u8])) = .ok true := by
    simp [signature_equal_refines, statusName]
  exact component_writes_response_status input component context response message identifier argument
    scratch out encoded readId readArgument noRelated atSign isStatus run

end HttpsigInterface
