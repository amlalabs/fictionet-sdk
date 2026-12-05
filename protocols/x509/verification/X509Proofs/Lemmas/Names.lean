import X509Proofs.Lemmas.Pem
import FictionetProtoX509.Groups.x509_ia5_byte
import FictionetProtoX509.Groups.x509_is_letter
import FictionetProtoX509.Groups.x509_pem_blank

/-!
# Per-byte checks of names and PEM text meet their RFCs

The parser runs `x509::ia5_byte` over every byte of an rfc822Name, dNSName
and uniformResourceIdentifier, `x509::uri_state` over every byte of a
uniformResourceIdentifier (and requires state 3 at its end), and
`x509::pem_blank` on every byte of PEM text it skips within a line. The
theorems below state each fold against the RFC rule it checks:
`X509Spec.isIA5` (IA5String, RFC 5280 4.2.1.6), `X509Spec.Scheme` with a
non-empty scheme-specific part (RFC 3986 3.1, RFC 5280 4.2.1.6) and
`X509Spec.Pem.W` without the line ends CR and LF (RFC 7468 3).
-/

open Aeneas Aeneas.Std Result fictionet_proto_x509

set_option linter.unusedSimpArgs false

namespace X509CodecNames

/-- Equality with a byte literal, by value. -/
theorem lit (b m : U8) : b = m ↔ b.val = m.val := ⟨congrArg _, UScalar.eq_of_val_eq⟩

/-! ## IA5String -/

theorem ia5_fold (bs : List U8) (a : Bool) :
    bs.foldlM (fun a b => x509.ia5_byte a b) a = ok (a && bs.all fun b => decide (b.val < 128)) := by
  induction bs generalizing a with
  | nil => simp only [List.foldlM_nil, List.all_nil, Bool.and_true, pure_tc_eq]
  | cons b bs ih =>
    have hb : x509.ia5_byte a b = ok (a && decide (b.val < 128)) := by
      unfold x509.ia5_byte
      congr 2
    simp only [List.foldlM_cons, hb, bind_tc_ok, ih, List.all_cons, Bool.and_assoc]

/-- RFC 5280 4.2.1.6 (rfc822Name, dNSName and uniformResourceIdentifier are
IA5String), X.680 41: the translated per-byte check, run over the contents,
holds exactly when the contents are an IA5String. -/
theorem ia5_rfc (bs : List U8) :
    bs.foldlM (fun a b => x509.ia5_byte a b) true = ok true ↔
      X509Spec.isIA5 (bs.map fun b => UInt8.ofNat b.val) := by
  rw [ia5_fold]
  simp only [Bool.true_and, ok.injEq, List.all_eq_true, decide_eq_true_eq, X509Spec.isIA5,
    X509Spec.Bytes.codes, List.map_map, List.mem_map, Function.comp_apply]
  constructor
  · rintro h _ ⟨b, hb, rfl⟩
    rw [X509CodecPem.toNat_u8]
    exact h b hb
  · intro h b hb
    have := h _ ⟨b, hb, rfl⟩
    rwa [X509CodecPem.toNat_u8] at this

/-! ## URI scheme -/

/-- A character of an RFC 3986 scheme after its first. -/
def schemeChar (c : Nat) : Prop :=
  X509Spec.isAlpha c ∨ X509Spec.isDigit c ∨ c ∈ [43, 45, 46]

instance (c : Nat) : Decidable (X509Spec.isAlpha c) := by
  unfold X509Spec.isAlpha X509Spec.isUpper X509Spec.isLower
  infer_instance

instance (c : Nat) : Decidable (X509Spec.isDigit c) := by
  unfold X509Spec.isDigit
  infer_instance

instance (c : Nat) : Decidable (schemeChar c) := by
  unfold schemeChar X509Spec.isAlpha X509Spec.isUpper X509Spec.isLower X509Spec.isDigit
  infer_instance

theorem is_letter_spec (b : U8) :
    x509.is_letter b = ok (decide (X509Spec.isAlpha b.val)) := by
  have e1 : 97#u8 ≤ b ↔ 97 ≤ b.val := by constructor <;> intro h <;> scalar_tac
  have e2 : b ≤ 122#u8 ↔ b.val ≤ 122 := by constructor <;> intro h <;> scalar_tac
  have e3 : 65#u8 ≤ b ↔ 65 ≤ b.val := by constructor <;> intro h <;> scalar_tac
  have e4 : b ≤ 90#u8 ↔ b.val ≤ 90 := by constructor <;> intro h <;> scalar_tac
  unfold x509.is_letter
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [ge_iff_le, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, e1, e2, e3, e4,
    X509Spec.isAlpha, X509Spec.isUpper, X509Spec.isLower]
  omega

theorem is_digit_spec (b : U8) : x509.is_digit b = ok (decide (X509Spec.isDigit b.val)) := by
  unfold x509.is_digit
  congr 1

/-- RFC 5234 B.1 (`ALPHA = %x41-5A / %x61-7A`), used by RFC 3986 3.1: the
translated letter test holds exactly for ALPHA. -/
theorem is_letter_rfc (b : U8) : x509.is_letter b = ok true ↔ X509Spec.isAlpha b.val := by
  rw [is_letter_spec]
  simp

/-- RFC 5234 B.1 (`DIGIT = %x30-39`), used by RFC 3986 3.1: the translated
digit test holds exactly for DIGIT. -/
theorem is_digit_rfc (b : U8) : x509.is_digit b = ok true ↔ X509Spec.isDigit b.val := by
  rw [is_digit_spec]
  simp

theorem letter_mutant_refuted
    (claim : ∀ b : U8, (ok true : Result Bool) = ok true ↔ X509Spec.isAlpha b.val) : False := by
  have := (claim 0#u8).mp rfl
  simp [X509Spec.isAlpha, X509Spec.isUpper, X509Spec.isLower] at this

theorem digit_mutant_refuted
    (claim : ∀ b : U8, (ok true : Result Bool) = ok true ↔ X509Spec.isDigit b.val) : False := by
  have := (claim 0#u8).mp rfl
  simp [X509Spec.isDigit] at this

theorem scheme_char_spec (b : U8) :
    (do
      let l ← x509.is_letter b
      let d ← x509.is_digit b
      if (((l || d) || (b = 43#u8)) || (b = 45#u8)) || (b = 46#u8) then ok 1#u8 else ok 4#u8 :
        Result U8) = ok (if schemeChar b.val then 1#u8 else 4#u8) := by
  simp only [is_letter_spec, bind_ok, bind_tc_ok, is_digit_spec]
  have hc : ((((decide (X509Spec.isAlpha b.val) || decide (X509Spec.isDigit b.val)) ||
      decide (b = 43#u8)) || decide (b = 45#u8)) || decide (b = 46#u8)) =
        decide (schemeChar b.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, schemeChar, List.mem_cons,
      List.not_mem_nil, or_false, lit b]
    have v43 : (43#u8).val = 43 := rfl
    have v45 : (45#u8).val = 45 := rfl
    have v46 : (46#u8).val = 46 := rfl
    rw [v43, v45, v46]
    tauto
  rw [hc]
  by_cases h : schemeChar b.val <;> simp [h]

theorem scheme_state_spec (b : U8) :
    x509.uri_scheme_state b =
      ok (if b.val = 58 then 2#u8 else if schemeChar b.val then 1#u8 else 4#u8) := by
  unfold x509.uri_scheme_state
  by_cases h58 : b.val = 58
  · have : b = 58#u8 := (lit b 58#u8).mpr h58
    simp only [eq_true this, h58, ↓reduceIte]
  · have hne : ¬ b = 58#u8 := fun h => h58 ((lit b 58#u8).mp h)
    simp only [hne, h58, ↓reduceIte]
    exact scheme_char_spec b

theorem state_zero (b : U8) : x509.uri_state 0#u8 b = x509.uri_first_state b := rfl
theorem state_one (b : U8) : x509.uri_state 1#u8 b = x509.uri_scheme_state b := rfl
theorem state_two (b : U8) : x509.uri_state 2#u8 b = ok 3#u8 := rfl
theorem state_three (b : U8) : x509.uri_state 3#u8 b = ok 3#u8 := rfl
theorem state_four (b : U8) : x509.uri_state 4#u8 b = ok 4#u8 := rfl

theorem fold_three (bs : List U8) : bs.foldlM (fun u b => x509.uri_state u b) 3#u8 = ok 3#u8 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.foldlM_cons, state_three, bind_tc_ok, ih]

theorem fold_four (bs : List U8) : bs.foldlM (fun u b => x509.uri_state u b) 4#u8 = ok 4#u8 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.foldlM_cons, state_four, bind_tc_ok, ih]

theorem fold_two (bs : List U8) :
    bs.foldlM (fun u b => x509.uri_state u b) 2#u8 = ok (if bs = [] then 2#u8 else 3#u8) := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    simp only [List.foldlM_cons, state_two, bind_tc_ok, fold_three, List.cons_ne_nil, ↓reduceIte]

theorem not_scheme_colon : ¬ schemeChar 58 := by
  simp [schemeChar, X509Spec.isAlpha, X509Spec.isUpper, X509Spec.isLower, X509Spec.isDigit]

theorem ok_ne {a c : U8} (h : a ≠ c) : (ok a : Result U8) ≠ ok c := by
  intro e
  exact h (by simpa using e)

theorem fold_one (bs : List U8) :
    bs.foldlM (fun u b => x509.uri_state u b) 1#u8 = ok 3#u8 ↔
      ∃ s r, bs.map (fun b => b.val) = s ++ 58 :: r ∧ r ≠ [] ∧ ∀ x ∈ s, schemeChar x := by
  induction bs with
  | nil =>
    rw [List.foldlM_nil, pure_tc_eq]
    constructor
    · intro h
      exact absurd h (ok_ne (by decide))
    · rintro ⟨s, r, h, -⟩
      cases s <;> simp at h
  | cons b bs ih =>
    simp only [List.foldlM_cons, state_one, scheme_state_spec, bind_tc_ok, List.map_cons]
    by_cases h58 : b.val = 58
    · simp only [h58, ↓reduceIte, fold_two]
      constructor
      · intro h
        refine ⟨[], bs.map (fun b => b.val), by simp [h58], ?_, by simp⟩
        intro e
        have hbs : bs = [] := List.map_eq_nil_iff.mp e
        simp only [hbs, ↓reduceIte] at h
        exact ok_ne (by decide) h
      · rintro ⟨s, r, h, hr, hs⟩
        cases s with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          have hbs : bs ≠ [] := by
            rintro rfl
            exact hr (by simpa using h.2.symm)
          simp only [hbs, ↓reduceIte]
        | cons x s =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact absurd (h.1 ▸ hs x (by simp)) (h58 ▸ not_scheme_colon)
    · simp only [h58, ↓reduceIte]
      by_cases hc : schemeChar b.val
      · simp only [hc, ↓reduceIte, ih]
        constructor
        · rintro ⟨s, r, h, hr, hs⟩
          refine ⟨b.val :: s, r, by rw [h]; rfl, hr, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hc
          · exact hs x hx
        · rintro ⟨s, r, h, hr, hs⟩
          cases s with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at h
            exact absurd h.1 h58
          | cons x s =>
            simp only [List.cons_append, List.cons.injEq] at h
            exact ⟨s, r, h.2, hr, fun y hy => hs y (List.mem_cons_of_mem _ hy)⟩
      · simp only [hc, ↓reduceIte, fold_four]
        constructor
        · intro h
          exact absurd h (ok_ne (by decide))
        · rintro ⟨s, r, h, -, hs⟩
          cases s with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at h
            exact absurd h.1 h58
          | cons x s =>
            simp only [List.cons_append, List.cons.injEq] at h
            exact absurd (h.1 ▸ hs x (List.mem_cons_self ..)) hc

/-- RFC 3986 3.1 (`scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )`),
RFC 5280 4.2.1.6 (a URI names a scheme and a scheme-specific part): the
translated URI state, run over the contents from the start state, reaches
the state the parser requires exactly when the contents are a scheme, a
colon and a non-empty rest. -/
theorem uri_scheme_rfc (bs : List U8) :
    bs.foldlM (fun u b => x509.uri_state u b) 0#u8 = ok 3#u8 ↔
      ∃ s r, bs.map (fun b => b.val) = s ++ 58 :: r ∧ r ≠ [] ∧ X509Spec.Scheme s := by
  cases bs with
  | nil =>
    rw [List.foldlM_nil, pure_tc_eq]
    constructor
    · intro h
      exact absurd h (ok_ne (by decide))
    · rintro ⟨s, r, h, -⟩
      cases s <;> simp at h
  | cons b bs =>
    rw [List.foldlM_cons, state_zero, List.map_cons]
    unfold x509.uri_first_state
    simp only [is_letter_spec, bind_ok, bind_tc_ok]
    by_cases ha : X509Spec.isAlpha b.val
    · simp only [ha, decide_true, ↓reduceIte, bind_ok, bind_tc_ok, fold_one]
      constructor
      · rintro ⟨s, r, h, hr, hs⟩
        exact ⟨b.val :: s, r, by rw [h]; rfl, hr, b.val, s, rfl, ha, fun x hx => hs x hx⟩
      · rintro ⟨s, r, h, hr, c, s', rfl, -, hs⟩
        simp only [List.cons_append, List.cons.injEq] at h
        exact ⟨s', r, h.2, hr, fun x hx => hs x hx⟩
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, bind_tc_ok, fold_four]
      constructor
      · intro h
        exact absurd h (ok_ne (by decide))
      · rintro ⟨s, r, h, -, c, s', rfl, hc, -⟩
        simp only [List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ hc) ha

/-! ## PEM whitespace -/

/-- RFC 7468 3 (`W = WSP / CR / LF / %x0B / %x0C`): the translated check
holds exactly for the whitespace characters other than the line ends, which
the parser reads as line ends. -/
theorem pem_blank_rfc (b : U8) :
    x509.pem_blank b = ok true ↔
      X509Spec.Pem.W (UInt8.ofNat b.val) ∧ UInt8.ofNat b.val ≠ 0x0D ∧ UInt8.ofNat b.val ≠ 0x0A := by
  have v : (32#u8).val = 32 ∧ (9#u8).val = 9 ∧ (11#u8).val = 11 ∧ (12#u8).val = 12 :=
    ⟨rfl, rfl, rfl, rfl⟩
  unfold x509.pem_blank
  simp only [ok.injEq, Bool.or_eq_true, decide_eq_true_eq, X509Spec.Pem.W, X509Spec.Pem.Wsp,
    ← UInt8.toNat_inj, X509CodecPem.toNat_u8, UInt8.reduceToNat, ne_eq, lit b, v.1, v.2.1,
    v.2.2.1, v.2.2.2]
  omega

/-! ## Mutant refutations -/

theorem ia5_mutant_refuted
    (claim : ∀ bs : List U8,
      bs.foldlM (fun (_ : Bool) (_ : U8) => (ok true : Result Bool)) true = ok true ↔
        X509Spec.isIA5 (bs.map fun b => UInt8.ofNat b.val)) : False := by
  have h := (claim [200#u8]).mp (by simp)
  have := h 200 (by simp [X509Spec.Bytes.codes])
  omega

theorem uri_mutant_refuted
    (claim : ∀ bs : List U8,
      bs.foldlM (fun (_ : U8) (_ : U8) => (ok 3#u8 : Result U8)) 0#u8 = ok 3#u8 ↔
        ∃ s r, bs.map (fun b => b.val) = s ++ 58 :: r ∧ r ≠ [] ∧ X509Spec.Scheme s) : False := by
  obtain ⟨s, r, h, hr, -⟩ := (claim [58#u8]).mp (by simp)
  cases s with
  | nil =>
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons.injEq] at h
    exact hr h.2.symm
  | cons x s =>
    simp only [List.map_cons, List.map_nil, List.cons_append, List.cons.injEq] at h
    cases s <;> simp at h

theorem blank_mutant_refuted
    (claim : ∀ b : U8, (ok true : Result Bool) = ok true ↔
      X509Spec.Pem.W (UInt8.ofNat b.val) ∧ UInt8.ofNat b.val ≠ 0x0D ∧
        UInt8.ofNat b.val ≠ 0x0A) : False :=
  ((claim 13#u8).mp rfl).2.1 (by decide)

end X509CodecNames
