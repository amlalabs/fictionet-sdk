import X509Proofs.Lemmas.Pem
import FictionetProtoX509.Groups.x509_uri_state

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
open X509Proofs.Effect


namespace X509CodecNames

/-- Equality with a byte literal, by value. -/
theorem lit (b m : U8) : b = m ↔ b.val = m.val := litU b m

/-! ## IA5String -/

theorem ia5_fold (bs : List U8) (a : Bool) :
    bs.foldlM (fun a b => x509.ia5_byte a b) a = ok (a && bs.all fun b => decide (b.val < 128)) := by
  induction bs generalizing a with
  | nil => simp only [List.foldlM_nil, List.all_nil, Bool.and_true, pure_tc_eq]
  | cons b bs ih =>
    simp only [List.foldlM_cons]
    rw [ia5_byte_effect, bind_tc_ok, ih]
    simp [Bool.and_assoc]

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

theorem isAlphaNat_iff (c : Nat) : isAlphaNat c ↔ X509Spec.isAlpha c := by
  simp [isAlphaNat, X509Spec.isAlpha, X509Spec.isUpper, X509Spec.isLower]

theorem isDigitNat_iff (c : Nat) : isDigitNat c ↔ X509Spec.isDigit c := by
  simp [isDigitNat, X509Spec.isDigit]

theorem isSchemeCharNat_iff (c : Nat) : isSchemeCharNat c ↔ schemeChar c := by
  simp only [isSchemeCharNat, schemeChar, isAlphaNat_iff, isDigitNat_iff, List.mem_cons,
    List.not_mem_nil, or_false]

theorem is_letter_spec (b : U8) :
    x509.is_letter b = ok (decide (X509Spec.isAlpha b.val)) := by
  rw [is_letter_effect]
  simp [isAlphaNat_iff]

theorem is_digit_spec (b : U8) : x509.is_digit b = ok (decide (X509Spec.isDigit b.val)) := by
  rw [is_digit_effect]
  simp [isDigitNat_iff]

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

theorem scheme_state_spec (b : U8) :
    x509.uri_scheme_state b =
      ok (if b.val = 58 then 2#u8 else if schemeChar b.val then 1#u8 else 4#u8) := by
  rw [uri_scheme_state_effect]
  simp only [isSchemeCharNat_iff]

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

/-- Split of URI bytes after the leading letter into scheme tail, colon, and non-empty rest. -/
structure SchemeTailSplit (bs : List U8) where
  scheme : List Nat
  rest : List Nat
  eq : bs.map (fun b => b.val) = scheme ++ 58 :: rest
  restNe : rest ≠ []
  allChars : ∀ x ∈ scheme, schemeChar x

theorem fold_one (bs : List U8) :
    bs.foldlM (fun u b => x509.uri_state u b) 1#u8 = ok 3#u8 ↔ Nonempty (SchemeTailSplit bs) := by
  induction bs with
  | nil =>
    rw [List.foldlM_nil, pure_tc_eq]
    constructor
    · intro h
      exact absurd h (ok_ne (by decide))
    · rintro ⟨sp⟩
      have h := sp.eq
      cases sp.scheme <;> simp at h
  | cons b bs ih =>
    simp only [List.foldlM_cons, state_one, scheme_state_spec, bind_tc_ok]
    by_cases h58 : b.val = 58
    · simp only [h58, ↓reduceIte, fold_two]
      constructor
      · intro h
        refine ⟨{
          scheme := []
          rest := bs.map (fun b => b.val)
          eq := by simp [h58]
          restNe := ?_
          allChars := by simp
        }⟩
        intro e
        have hbs : bs = [] := List.map_eq_nil_iff.mp e
        simp only [hbs, ↓reduceIte] at h
        exact ok_ne (by decide) h
      · rintro ⟨sp⟩
        have h := sp.eq
        simp only [List.map_cons] at h
        cases hs : sp.scheme with
        | nil =>
          simp only [hs, List.nil_append, List.cons.injEq] at h
          have hbs : bs ≠ [] := by
            rintro rfl
            exact sp.restNe (by simpa using h.2.symm)
          simp only [hbs, ↓reduceIte]
        | cons x s =>
          simp only [hs, List.cons_append, List.cons.injEq] at h
          exact absurd (h.1 ▸ sp.allChars x (by simp [hs])) (h58 ▸ not_scheme_colon)
    · simp only [h58, ↓reduceIte]
      by_cases hc : schemeChar b.val
      · simp only [hc, ↓reduceIte, ih]
        constructor
        · rintro ⟨sp⟩
          refine ⟨{
            scheme := b.val :: sp.scheme
            rest := sp.rest
            eq := by simp only [List.map_cons, sp.eq]; rfl
            restNe := sp.restNe
            allChars := ?_
          }⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hc
          · exact sp.allChars x hx
        · rintro ⟨sp⟩
          have h := sp.eq
          simp only [List.map_cons] at h
          cases hs : sp.scheme with
          | nil =>
            simp only [hs, List.nil_append, List.cons.injEq] at h
            exact absurd h.1 h58
          | cons x s =>
            simp only [hs, List.cons_append, List.cons.injEq] at h
            exact ⟨{
              scheme := s
              rest := sp.rest
              eq := h.2
              restNe := sp.restNe
              allChars := fun y hy => sp.allChars y (by rw [hs]; exact List.mem_cons_of_mem _ hy)
            }⟩
      · simp only [hc, ↓reduceIte, fold_four]
        constructor
        · intro h
          exact absurd h (ok_ne (by decide))
        · rintro ⟨sp⟩
          have h := sp.eq
          simp only [List.map_cons] at h
          cases hs : sp.scheme with
          | nil =>
            simp only [hs, List.nil_append, List.cons.injEq] at h
            exact absurd h.1 h58
          | cons x s =>
            simp only [hs, List.cons_append, List.cons.injEq] at h
            exact absurd (h.1 ▸ sp.allChars x (by rw [hs]; exact List.mem_cons_self ..)) hc

private structure UriSchemeParts (xs : List Nat) where
  head : Nat
  tail : List Nat
  rest : List Nat
  eq : xs = head :: tail ++ 58 :: rest
  restNe : rest ≠ []
  headAlpha : X509Spec.isAlpha head
  tailChars : ∀ x ∈ tail, schemeChar x

private theorem uriSchemeParts {xs : List Nat}
    (h : ∃ s r, xs = s ++ 58 :: r ∧ r ≠ [] ∧ X509Spec.Scheme s) :
    Nonempty (UriSchemeParts xs) := by
  cases h with | intro s hs =>
  cases hs with | intro r hr =>
  cases hr.2.2 with | intro c hc =>
  cases hc with | intro s' hsch =>
  exact ⟨{
    head := c
    tail := s'
    rest := r
    eq := by rw [hr.1, hsch.1]
    restNe := hr.2.1
    headAlpha := hsch.2.1
    tailChars := hsch.2.2
  }⟩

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
    · intro h
      obtain ⟨p⟩ := uriSchemeParts h
      have heq := p.eq
      simp at heq
  | cons b bs =>
    rw [List.foldlM_cons, state_zero, uri_first_state_effect, bind_tc_ok, List.map_cons]
    by_cases ha : X509Spec.isAlpha b.val
    · have ha' : isAlphaNat b.val := (isAlphaNat_iff _).mpr ha
      simp only [ha', ↓reduceIte, fold_one]
      constructor
      · rintro ⟨sp⟩
        have hsch : X509Spec.Scheme (b.val :: sp.scheme) := by
          exists b.val, sp.scheme
          exact ⟨rfl, ha, fun x hx => sp.allChars x hx⟩
        exists b.val :: sp.scheme, sp.rest
        exact ⟨by rw [sp.eq]; rfl, sp.restNe, hsch⟩
      · intro h
        obtain ⟨p⟩ := uriSchemeParts h
        have heq := p.eq
        simp only [List.cons_append, List.cons.injEq] at heq
        exact ⟨{
          scheme := p.tail
          rest := p.rest
          eq := heq.2
          restNe := p.restNe
          allChars := p.tailChars
        }⟩
    · have ha' : ¬ isAlphaNat b.val := fun h => ha ((isAlphaNat_iff _).mp h)
      simp only [ha', ↓reduceIte, fold_four]
      constructor
      · intro h
        exact absurd h (ok_ne (by decide))
      · intro h
        obtain ⟨p⟩ := uriSchemeParts h
        have heq := p.eq
        simp only [List.cons_append, List.cons.injEq] at heq
        exact absurd (heq.1 ▸ p.headAlpha) ha

/-! ## PEM whitespace -/

/-- RFC 7468 3 (`W = WSP / CR / LF / %x0B / %x0C`): the translated check
holds exactly for the whitespace characters other than the line ends, which
the parser reads as line ends. -/
theorem pem_blank_rfc (b : U8) :
    x509.pem_blank b = ok true ↔
      X509Spec.Pem.W (UInt8.ofNat b.val) ∧ UInt8.ofNat b.val ≠ 0x0D ∧ UInt8.ofNat b.val ≠ 0x0A := by
  rw [pem_blank_effect]
  simp only [ok.injEq, decide_eq_true_eq, isPemBlankNat, X509Spec.Pem.W, X509Spec.Pem.Wsp,
    ← UInt8.toNat_inj, X509CodecPem.toNat_u8, UInt8.reduceToNat, ne_eq]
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
  obtain ⟨s, r, h⟩ := (claim [58#u8]).mp (by simp)
  have heq := h.1
  have hr := h.2.1
  cases s with
  | nil =>
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons.injEq] at heq
    exact hr heq.2.symm
  | cons x s =>
    simp only [List.map_cons, List.map_nil, List.cons_append, List.cons.injEq] at heq
    cases s <;> simp at heq

theorem blank_mutant_refuted
    (claim : ∀ b : U8, (ok true : Result Bool) = ok true ↔
      X509Spec.Pem.W (UInt8.ofNat b.val) ∧ UInt8.ofNat b.val ≠ 0x0D ∧
        UInt8.ofNat b.val ≠ 0x0A) : False :=
  ((claim 13#u8).mp rfl).2.1 (by decide)

end X509CodecNames
