module

public import HttpsigProofs.Lemmas.SignatureLowercase
public import SignatureBase

@[expose] public section

/-! # The `@scheme` component against RFC 9421 §2.2.4

`signature::value::write_lowercase` writes the value of the `@scheme`
derived component from the scheme the HTTP adapter passes it. The RFC spec
derives that value as `SignatureBase.lowercase` of the request's scheme and
checks it in `SignatureBase.resolve` (RFC 9421 §2.5: `*( VCHAR / SP )`, no
leading or trailing space). The theorem here states the writer against
`resolve` on every input: what it refuses, with which error, and what it
writes.

The adapter passes the scheme as a span of octets, read as ASCII, and an
empty span when the target URI has no scheme. A scheme that is present is
never empty (RFC 3986 §3.1: `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" /
"." )`), so the empty span reads as the spec's `none`. -/

namespace HttpsigInterface

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

private theorem printable_lowered (b : U8) :
    SignatureBase.printable (StructuredFields.lowerASCII (Char.ofNat b.val)) =
      decide (32 ≤ b.val ∧ b.val ≤ 126) := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256,
      SignatureBase.printable (StructuredFields.lowerASCII (Char.ofNat (octet i).val)) =
        decide (32 ≤ (octet i).val ∧ (octet i).val ≤ 126) := by
    decide +kernel
  let i : Fin 256 := ⟨b.val, by scalar_tac⟩
  have eq : octet i = b := by
    apply UScalar.eq_imp
    simp [octet, i]
  simpa only [eq] using checked i

private theorem space_lowered (b : U8) :
    StructuredFields.lowerASCII (Char.ofNat b.val) = ' ' ↔ b = 32#u8 := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256,
      (StructuredFields.lowerASCII (Char.ofNat (octet i).val) == ' ') = ((octet i).val == 32) := by
    decide +kernel
  let i : Fin 256 := ⟨b.val, by scalar_tac⟩
  have eq : octet i = b := by
    apply UScalar.eq_imp
    simp [octet, i]
  have here := checked i
  rw [eq] at here
  constructor
  · intro space
    rw [space] at here
    apply UScalar.eq_imp
    simpa using here.symm
  · intro space
    subst space
    simpa using here

/-- `resolve`'s refusal of a derived value, on the ASCII-lowercased octets,
    is the negation of `VisibleDerivedValue` on the octets. -/
private theorem refused_iff (l : List U8) :
    (!(((l.map fun b => Char.ofNat b.val).map StructuredFields.lowerASCII).all
        SignatureBase.printable) ||
      ((l.map fun b => Char.ofNat b.val).map StructuredFields.lowerASCII).head? == some ' ' ||
      ((l.map fun b => Char.ofNat b.val).map StructuredFields.lowerASCII).getLast? == some ' ') =
        true ↔ ¬ VisibleDerivedValue l := by
  have all : (((l.map fun b => Char.ofNat b.val).map StructuredFields.lowerASCII).all
      SignatureBase.printable) = true ↔ ∀ b ∈ l, 32 ≤ b.val ∧ b.val ≤ 126 := by
    simp [List.map_map, List.all_map, Function.comp_def, printable_lowered]
  have head : (((l.map fun b => Char.ofNat b.val).map StructuredFields.lowerASCII).head? ==
      some ' ') = true ↔ l.head? = some 32#u8 := by
    rw [List.map_map, List.head?_map]
    cases l.head? with
    | none => simp
    | some b => simp [space_lowered b]
  have last : (((l.map fun b => Char.ofNat b.val).map StructuredFields.lowerASCII).getLast? ==
      some ' ') = true ↔ l.getLast? = some 32#u8 := by
    rw [List.map_map, List.getLast?_map]
    cases l.getLast? with
    | none => simp
    | some b => simp [space_lowered b]
  simp only [VisibleDerivedValue, ne_eq, ← all, ← head, ← last]
  cases (((l.map fun b => Char.ofNat b.val).map StructuredFields.lowerASCII).all
      SignatureBase.printable) <;>
    cases (((l.map fun b => Char.ofNat b.val).map StructuredFields.lowerASCII).head? == some ' ') <;>
    cases (((l.map fun b => Char.ofNat b.val).map StructuredFields.lowerASCII).getLast? ==
      some ' ') <;> simp

/-- `resolve` of `@scheme` on a request message: the spec's value of the
    component, unfolded through `selectMessage`, `derivedValue` and
    `requestValue`. -/
theorem scheme_resolve (sf : SignatureBase.StructuredFields) (message : SignatureBase.Message)
    (request : SignatureBase.Request) (control : message.control = .request request) :
    SignatureBase.resolve sf ⟨message, none⟩ ⟨"@scheme", []⟩ =
      match request.scheme with
      | none => .error .unavailable
      | some scheme =>
        if !((SignatureBase.lowercase scheme).toList.all SignatureBase.printable) ||
            (SignatureBase.lowercase scheme).toList.head? == some ' ' ||
            (SignatureBase.lowercase scheme).toList.getLast? == some ' '
        then .error .invalidValue else .ok (SignatureBase.lowercase scheme) := by
  cases h : request.scheme with
  | none =>
    simp [SignatureBase.resolve, SignatureBase.selectMessage, SignatureBase.derivedName,
      SignatureBase.derivedValue, control, SignatureBase.requestValue, h]
    rfl
  | some scheme =>
    simp only [SignatureBase.resolve, SignatureBase.selectMessage, SignatureBase.derivedName,
      SignatureBase.derivedValue, control, SignatureBase.requestValue]
    split <;> simp_all
    split <;> rfl

/-- On every scheme the HTTP adapter can pass (an empty span for none, else
    octets read as ASCII), the lowercase writer does what `resolve` does for
    `@scheme`: it refuses with `Missing` where the spec has no value
    (`unavailable`), with `Invalid` where the spec refuses the value
    (`invalidValue`), and otherwise writes the spec's value, the
    ASCII-lowercased scheme, leaving the rest of the output as it was, or
    refuses with `Capacity` when the output is too short for it. -/
theorem scheme_value_rfc (sf : SignatureBase.StructuredFields) (message : SignatureBase.Message)
    (request : SignatureBase.Request) (control : message.control = .request request)
    (value out : Slice U8)
    (scheme : request.scheme =
      if value.val = [] then none else some (String.ofList (value.val.map fun b => Char.ofNat b.val))) :
    (∀ e, SignatureBase.resolve sf ⟨message, none⟩ ⟨"@scheme", []⟩ = .error e →
      (e = .unavailable ∧ signature.value.write_lowercase value out = .ok (.Err .Missing, out)) ∨
      (e = .invalidValue ∧ signature.value.write_lowercase value out = .ok (.Err .Invalid, out))) ∧
    (∀ s, SignatureBase.resolve sf ⟨message, none⟩ ⟨"@scheme", []⟩ = .ok s →
      (s.toList.length ≤ out.val.length →
        ∃ written encoded, signature.value.write_lowercase value out = .ok (.Ok written, encoded) ∧
          encoded.val.length = out.val.length ∧
          (encoded.val.take written.val).map (fun b => Char.ofNat b.val) = s.toList ∧
          encoded.val.drop written.val = out.val.drop written.val) ∧
      (out.val.length < s.toList.length →
        signature.value.write_lowercase value out = .ok (.Err .Capacity, out))) := by
  have resolved := scheme_resolve sf message request control
  rw [scheme] at resolved
  by_cases empty : value.val = []
  · have rust : signature.value.write_lowercase value out = .ok (.Err .Missing, out) :=
      write_lowercase_empty value out empty
    simp only [empty, ↓reduceIte] at resolved
    rw [resolved]
    refine ⟨fun e refused => Or.inl ⟨?_, rust⟩, fun s accepted => ?_⟩
    · simp only [Except.error.injEq] at refused
      exact refused.symm
    · cases accepted
  · simp only [empty, ↓reduceIte, SignatureBase.lowercase, String.toList_ofList] at resolved
    by_cases visible : VisibleDerivedValue value.val
    · have keep := mt (refused_iff value.val).1 (not_not.2 visible)
      simp only [Bool.not_eq_true] at keep
      simp only [keep, Bool.false_eq_true, ↓reduceIte] at resolved
      rw [resolved]
      refine ⟨fun e refused => (by cases refused), fun s accepted => ?_⟩
      simp only [Except.ok.injEq] at accepted
      subst accepted
      simp only [String.toList_ofList, List.length_map]
      refine ⟨fun room => ?_, fun short => ?_⟩
      · obtain ⟨written, encoded, run, count, layout⟩ :=
          write_lowercase_refines value out empty visible room
        have flat := outputAt_zero out encoded _ layout
        have size : written.val = (value.val.map lowercaseOctet).length := by
          rw [count, List.length_map]
        refine ⟨written, encoded, run, layout.1, ?_, ?_⟩
        · rw [flat, size, List.take_left, List.map_map, List.map_map]
          apply List.map_congr_left
          intro b _
          exact lower_octet_chars b
        · rw [flat, size, List.drop_left]
      · exact write_lowercase_short value out empty visible short
    · have refuse := (refused_iff value.val).2 visible
      simp only [refuse, ↓reduceIte] at resolved
      rw [resolved]
      refine ⟨fun e refused => Or.inr ⟨?_, ?_⟩, fun s accepted => (by cases accepted)⟩
      · simp only [Except.error.injEq] at refused
        exact refused.symm
      · exact write_lowercase_invalid value out empty visible

end HttpsigInterface
