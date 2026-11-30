import X509.Facts.ProtoSpec
import X509.Spec.PemPart

section

namespace X509Spec.Pem
/- No RFC rule: a computable check that every octet of a string is a base64char -/
theorem base64Chars_of_all {l : Bytes} (h : (l.all fun c => decide (Base64Char c)) = true) :
    ∀ c ∈ l, Base64Char c :=
  fun c member => of_decide_eq_true (List.all_eq_true.mp h c member)

/-- The base64 line of the RFC 8410 example is the conforming encoding of
its key. -/
theorem rfc8410_base64 : base64Encode rfc8410PublicKeyDer = rfc8410Base64 := by
  decide +kernel

/-- The RFC 8410 example is in the strict format. -/
theorem rfc8410_strict :
    StrictText rfc8410PublicKeyText PemType.publicKey.label PemType.publicKey.label rfc8410Base64 := by
  refine ⟨by decide +kernel, by decide +kernel, [0x0A], rfc8410Base64 ++ [0x0A], [0x0A],
    by decide +kernel, Or.inr (Or.inr rfl), ?_, Or.inr (Or.inr rfl)⟩
  refine ⟨[], rfc8410Base64, [], [0x0A], rfl, by simp, Or.inr (Or.inr rfl), by simp,
    by decide +kernel, by decide +kernel, by decide +kernel,
    base64Chars_of_all (by decide +kernel), ?_, by simp, by simp⟩
  exact Or.inr (Or.inl ⟨69, by decide, by decide +kernel⟩)

/-- The RFC 8410 example is what a conforming generator emits for its key
under PUBLIC KEY, and what it SHOULD emit. -/
theorem rfc8410_generated :
    GeneratorRecommended rfc8410PublicKeyText PemType.publicKey.label rfc8410PublicKeyDer := by
  refine ⟨⟨by decide +kernel, [], rfc8410Base64, [], [0x0A], [0x0A], [0x0A], ?_, by simp,
    by decide +kernel, by simp, rfl, by simp, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl),
    Or.inr (Or.inr (Or.inr rfl)), by decide +kernel⟩, ?_⟩
  · simpa using rfc8410_base64.symm
  · rw [rfc8410_base64]
    exact rfc8410_strict

/-- A strict parser that checks the pad bits reads the example as the
key's DER SubjectPublicKeyInfo under PUBLIC KEY. -/
theorem rfc8410_parses :
    Parses ⟨.strict, false, true⟩ rfc8410PublicKeyText PemType.publicKey.label rfc8410PublicKeyDer :=
  ⟨PemType.publicKey.label, rfc8410Base64, rfc8410_strict, Or.inl rfl,
    0, by decide, rfc8410_base64.symm, fun _ => rfl⟩

end X509Spec.Pem

end
