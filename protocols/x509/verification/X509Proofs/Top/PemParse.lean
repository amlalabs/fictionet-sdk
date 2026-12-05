import X509Proofs.Lemmas.Names

/-!
# The PEM parser's label and base64 checks meet RFC 7468

Two steps of the PEM parser `PemBlocks`, each stated against RFC 7468:

* `pem_label_parser_rfc`: once a boundary line's `-----BEGIN ` or
  `-----END ` prefix has been read, `PemBlocks::boundary`, run over the
  label and the five closing hyphen-minuses, finishes the boundary at the
  last of them exactly when the label is an RFC 7468 `label`.
  `pem_label_both_rfc` joins
  it to the emitter's check of the same rule (`X509CodecPem.pem_label_rfc`).
* `base64_digit_rfc`: on a byte other than the pad, before any pad,
  `PemBlocks::base64_digit` returns the value the RFC 4648 table gives the
  byte when the byte is a `base64char`, and refuses it otherwise.
-/

open Aeneas Aeneas.Std Result fictionet_proto_x509 X509Spec.Pem
open X509Proofs.Effect

set_option linter.unusedSimpArgs false

namespace X509CodecPemParse

theorem toNat_u8 (b : U8) : (UInt8.ofNat b.val).toNat = b.val := X509CodecPem.toNat_u8 b

/-! ## Base64 digits -/

theorem base64Symbol_eq (v : Nat) : base64Symbol v = UInt8.ofNat (b64SymNat v) := by
  unfold base64Symbol b64SymNat
  split_ifs <;> rfl

theorem symNat_lt (v : Nat) : b64SymNat v < 256 := by
  unfold b64SymNat
  split_ifs <;> omega

theorem symNat_b64 (v : Nat) (h : v < 64) : isB64Nat (b64SymNat v) := by
  unfold b64SymNat isB64Nat
  split_ifs <;> omega

theorem symNat_inj (v w : Nat) (hv : v < 64) (hw : w < 64)
    (h : b64SymNat v = b64SymNat w) : v = w := by
  unfold b64SymNat at h
  split_ifs at h <;> omega

theorem ofNat_inj (a c : Nat) (ha : a < 256) (hc : c < 256) :
    UInt8.ofNat a = UInt8.ofNat c ↔ a = c := by
  rw [← UInt8.toNat_inj, UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  simp only [UInt8.size, Nat.reducePow] at *
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem base64Char_iff (b : U8) : Base64Char (UInt8.ofNat b.val) ↔ isB64Nat b.val := by
  simp only [Base64Char, toNat_u8, isB64Nat]

/-- RFC 7468 section 3 (`base64char = ALPHA / DIGIT / "+" / "/"`) and the
RFC 4648 section 4 table: before any pad, the PEM parser maps a byte other
than the pad to the value whose symbol it is, and refuses every byte that
is no `base64char`. -/
theorem base64_digit_rfc (s : x509.PemBlocks) (b : U8) (hp : s.pads = 0#u8)
    (hb : b ≠ 61#u8) :
    (∀ v : U8, x509.PemBlocks.base64_digit s b = ok (.Ok v, s) ↔
        v.val < 64 ∧ base64Symbol v.val = UInt8.ofNat b.val) ∧
      (x509.PemBlocks.base64_digit s b = ok (.Err .Pem, s) ↔
        ¬ Base64Char (UInt8.ofNat b.val)) := by
  have hb256 : b.val < 256 := by scalar_tac
  obtain ⟨o, hok, hcomp⟩ := pem_base64_digit_effect s b hp hb
  rw [hcomp, base64Char_iff]
  cases o with
  | some w =>
    obtain ⟨hw, hsym⟩ := hok
    simp only [ok.injEq, Prod.mk.injEq, and_true, core.result.Result.Ok.injEq, reduceCtorEq,
      false_iff, not_not]
    refine ⟨fun v => ?_, hsym ▸ symNat_b64 _ hw⟩
    rw [base64Symbol_eq, ofNat_inj _ _ (symNat_lt _) hb256]
    constructor
    · rintro rfl
      exact ⟨hw, hsym⟩
    · rintro ⟨hv, hs⟩
      exact UScalar.eq_of_val_eq (symNat_inj _ _ hw hv (hsym.trans hs.symm))
  | none =>
    simp only [ok.injEq, Prod.mk.injEq, and_true, reduceCtorEq, false_iff, true_iff]
    refine ⟨fun v ⟨hv, hs⟩ => ?_, hok⟩
    rw [base64Symbol_eq, ofNat_inj _ _ (symNat_lt _) hb256] at hs
    exact hok (hs ▸ symNat_b64 _ hv)

theorem base64_mutant_refuted
    (claim : ∀ (s : x509.PemBlocks) (b : U8) (_ : s.pads = 0#u8) (_ : b ≠ 61#u8),
      (∀ v : U8, (ok (.Ok 0#u8, s) : Result (core.result.Result U8 x509.Error × x509.PemBlocks)) =
          ok (.Ok v, s) ↔ v.val < 64 ∧ base64Symbol v.val = UInt8.ofNat b.val) ∧
        ((ok (.Ok 0#u8, s) : Result (core.result.Result U8 x509.Error × x509.PemBlocks)) =
          ok (.Err .Pem, s) ↔ ¬ Base64Char (UInt8.ofNat b.val)))
    (s : x509.PemBlocks) (hs : s.pads = 0#u8) : False := by
  have h := ((claim s 32#u8 hs (by decide)).1 0#u8).mp rfl
  revert h
  decide

/-! ## Boundary labels -/

/-- Runs `astep`, stopping at the first refusal. -/
def afold : Option (Bool × AS) → List UInt8 → Option (Bool × AS)
  | none, _ => none
  | some p, [] => some p
  | some (_, σ), c :: r => afold (astep σ c) r

theorem afold_none (r : List UInt8) : afold none r = none := by
  cases r <;> rfl

theorem afold_append (x : Option (Bool × AS)) (l m : List UInt8) :
    afold x (l ++ m) = afold (afold x l) m := by
  induction l generalizing x with
  | nil =>
    cases x with
    | none => simp [afold, afold_none]
    | some p => rfl
  | cons c l ih =>
    cases x with
    | none => simp [afold, afold_none]
    | some p =>
      obtain ⟨t, σ⟩ := p
      exact ih (astep σ c)

theorem astep_inv (σ : AS) (c : UInt8) (h : Inv σ) {t : Bool} {σ' : AS}
    (e : astep σ c = some (t, σ')) : Inv σ' := by
  obtain ⟨len, d, sep, suf⟩ := σ
  have hd : suf = true ∨ d ≤ 4 := h
  revert e
  cases suf with
  | true =>
    simp only [astep, ↓reduceIte]
    split_ifs
    · intro e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact hd
    · intro e
      cases e
  | false =>
    have hd4 : d ≤ 4 := by simpa using hd
    simp only [astep, dash, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> (try simp only [char]) <;> (try split_ifs) <;> intro e <;>
      first
        | (simp only [Option.some.injEq, Prod.mk.injEq] at e
           obtain ⟨-, rfl⟩ := e
           unfold X509Proofs.Effect.Inv
           dsimp only
           first
             | exact Or.inl rfl
             | exact Or.inr (by omega))
        | cases e

theorem afold_inv : ∀ (r : List UInt8) (t : Bool) (σ : AS), Inv σ →
    ∀ {u : Bool} {σ' : AS}, afold (some (t, σ)) r = some (u, σ') → Inv σ'
  | [], t, σ, h, u, σ', e => by
    simp only [afold, Option.some.injEq, Prod.mk.injEq] at e
    exact e.2 ▸ h
  | c :: r, t, σ, h, u, σ', e => by
    simp only [afold] at e
    cases hs : astep σ c with
    | none => rw [hs, afold_none] at e; cases e
    | some p =>
      obtain ⟨t', σ₁⟩ := p
      rw [hs] at e
      exact afold_inv r t' σ₁ (astep_inv σ c h hs) e

/-- Witness that `r` from `σ` reaches a clean end-of-label state. -/
structure GoodTail (σ : AS) (r : List UInt8) where
  done : Bool
  state : AS
  foldEq : afold (some (false, σ)) r = some (done, state)
  dashesZero : state.dashes = 0
  sepFalse : state.sep = false
  suffixFalse : state.suffix = false

/-- The boundary ends well after `r` from `σ`: no refusal, no hyphen-minus
pending, no separator last, and the closing hyphen-minuses still to come. -/
def G (σ : AS) (r : List UInt8) : Prop :=
  Nonempty (GoodTail σ r)

theorem good_cons_some (σ : AS) (c : UInt8) (r : List UInt8) {t : Bool} {σ' : AS}
    (h : astep σ c = some (t, σ')) : G σ (c :: r) ↔ G σ' r := by
  constructor
  · rintro ⟨gt⟩
    have hf := gt.foldEq
    simp only [afold, h] at hf
    cases r with
    | nil =>
      simp only [afold, Option.some.injEq, Prod.mk.injEq] at hf
      exact ⟨{
        done := false
        state := σ'
        foldEq := rfl
        dashesZero := hf.2 ▸ gt.dashesZero
        sepFalse := hf.2 ▸ gt.sepFalse
        suffixFalse := hf.2 ▸ gt.suffixFalse
      }⟩
    | cons d r =>
      exact ⟨{
        done := gt.done
        state := gt.state
        foldEq := hf
        dashesZero := gt.dashesZero
        sepFalse := gt.sepFalse
        suffixFalse := gt.suffixFalse
      }⟩
  · rintro ⟨gt⟩
    have hf := gt.foldEq
    cases r with
    | nil =>
      simp only [afold, Option.some.injEq, Prod.mk.injEq] at hf
      exact ⟨{
        done := t
        state := σ'
        foldEq := by simp [afold, h]
        dashesZero := hf.2 ▸ gt.dashesZero
        sepFalse := hf.2 ▸ gt.sepFalse
        suffixFalse := hf.2 ▸ gt.suffixFalse
      }⟩
    | cons d r =>
      exact ⟨{
        done := gt.done
        state := gt.state
        foldEq := by simpa [afold, h] using hf
        dashesZero := gt.dashesZero
        sepFalse := gt.sepFalse
        suffixFalse := gt.suffixFalse
      }⟩

theorem good_cons_none (σ : AS) (c : UInt8) (r : List UInt8) (h : astep σ c = none) :
    ¬ G σ (c :: r) := by
  rintro ⟨gt⟩
  have hf := gt.foldEq
  simp [afold, h, afold_none] at hf

theorem ng_suffix : ∀ (r : List UInt8) (σ : AS), σ.suffix = true → ¬ G σ r
  | [], σ, h => by
    rintro ⟨gt⟩
    have hf := gt.foldEq
    simp only [afold, Option.some.injEq, Prod.mk.injEq] at hf
    have hsuf := gt.suffixFalse
    rw [← hf.2, h] at hsuf
    cases hsuf
  | c :: r, σ, h => by
    by_cases hb : c.toNat = 32 ∨ c.toNat = 9 ∨ c.toNat = 11 ∨ c.toNat = 12
    · have e : astep σ c = some (false, σ) := by simp [astep, h, hb]
      rw [good_cons_some σ c r e]
      exact ng_suffix r σ h
    · have e : astep σ c = none := by simp [astep, h, hb]
      exact good_cons_none σ c r e

theorem ng_run : ∀ (r : List UInt8) (σ : AS), σ.suffix = false → 2 ≤ σ.dashes →
    σ.dashes ≤ 4 → ¬ G σ r
  | [], σ, _, h2, _ => by
    rintro ⟨gt⟩
    have hf := gt.foldEq
    simp only [afold, Option.some.injEq, Prod.mk.injEq] at hf
    have hdz := gt.dashesZero
    rw [← hf.2] at hdz
    omega
  | c :: r, σ, hs, h2, h4 => by
    by_cases h45 : c.toNat = 45
    · by_cases h5 : σ.dashes + 1 = 5
      · by_cases hsep : σ.sep = true
        · exact good_cons_none σ c r (by simp [astep, hs, h45, h5, hsep])
        · have e : astep σ c = some (true, { σ with dashes := 5, suffix := true }) := by
            simp [astep, hs, h45, h5, hsep]
          rw [good_cons_some σ c r e]
          exact ng_suffix r _ rfl
      · have e : astep σ c = some (false, { σ with dashes := σ.dashes + 1 }) := by
          simp [astep, hs, h45, h5]
        rw [good_cons_some σ c r e]
        exact ng_run r _ hs (by simp only; omega) (by simp only; omega)
    · exact good_cons_none σ c r (by simp [astep, hs, h45, show 1 < σ.dashes by omega])

theorem ng_pending (r : List UInt8) (σ : AS) (hs : σ.suffix = false) (h1 : σ.dashes = 1)
    (hb : σ.len = 0 ∨ σ.sep = true) : ¬ G σ r := by
  cases r with
  | nil =>
    rintro ⟨gt⟩
    have hf := gt.foldEq
    simp only [afold, Option.some.injEq, Prod.mk.injEq] at hf
    have hdz := gt.dashesZero
    rw [← hf.2] at hdz
    omega
  | cons c r =>
    by_cases h45 : c.toNat = 45
    · have e : astep σ c = some (false, { σ with dashes := 2 }) := by
        simp [astep, hs, h45, h1]
      rw [good_cons_some σ c r e]
      exact ng_run r _ hs (by simp) (by simp)
    · apply good_cons_none σ c r
      rcases hb with hb | hb <;> simp [astep, hs, h45, h1, dash, hb]

/-- The state after `n` label bytes, the last a label character. -/
def C (n : Nat) : AS := ⟨n, 0, false, false⟩

theorem labelTail_nil : labelTail [] = true := rfl

theorem labelTail_one (c : UInt8) : labelTail [c] = decide (LabelChar c) := rfl

theorem labelTail_two (c d : UInt8) (rest : List UInt8) :
    labelTail (c :: d :: rest) =
      ((decide (LabelChar c) && labelTail (d :: rest)) ||
        ((c == 0x2D || c == 0x20) && decide (LabelChar d) && labelTail rest)) := rfl

theorem joins_iff (c : UInt8) : (c == 0x2D || c == 0x20) = true ↔ c.toNat = 45 ∨ c.toNat = 32 := by
  simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]

theorem labelChar_iff (c : UInt8) :
    LabelChar c ↔ 33 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c.toNat ≠ 45 := by
  simp only [LabelChar]
  omega

theorem char_refused (n : Nat) (sep : Bool) (c : UInt8) :
    char ⟨n, 0, sep, false⟩ c =
      if (n = 0 ∧ c.toNat = 32) ∨ (sep = true ∧ c.toNat = 32) ∨ c.toNat ≤ 31 ∨ 127 ≤ c.toNat then
        none
      else some (false, ⟨n + 1, 0, decide (c.toNat = 32), false⟩) := rfl

theorem step_plain (n : Nat) (sep : Bool) (c : UInt8) (h45 : c.toNat ≠ 45) :
    astep ⟨n, 0, sep, false⟩ c = char ⟨n, 0, sep, false⟩ c := by
  simp [astep, h45, dash]

theorem step_pending (n : Nat) (c : UInt8) (h45 : c.toNat ≠ 45) (hn : n ≠ 0) :
    astep ⟨n, 1, false, false⟩ c = char ⟨n + 1, 0, true, false⟩ c := by
  simp [astep, h45, dash, hn]

theorem step_dash (n : Nat) (sep : Bool) (c : UInt8) (h45 : c.toNat = 45) :
    astep ⟨n, 0, sep, false⟩ c = some (false, ⟨n, 1, sep, false⟩) := by
  simp [astep, h45]

theorem step_dash1 (n : Nat) (sep : Bool) (c : UInt8) (h45 : c.toNat = 45) :
    astep ⟨n, 1, sep, false⟩ c = some (false, ⟨n, 2, sep, false⟩) := by
  simp [astep, h45]

theorem toNat_lt (c : UInt8) : c.toNat < 256 := c.toNat_lt

theorem good_nil_C (n : Nat) : G ⟨n, 0, false, false⟩ [] :=
  ⟨{ done := false, state := ⟨n, 0, false, false⟩, foldEq := rfl, dashesZero := rfl,
     sepFalse := rfl, suffixFalse := rfl }⟩

theorem not_good_nil_dash (n : Nat) (sep : Bool) : ¬ G ⟨n, 1, sep, false⟩ [] := by
  rintro ⟨gt⟩
  have hf := gt.foldEq
  simp only [afold, Option.some.injEq, Prod.mk.injEq] at hf
  have hdz := gt.dashesZero
  rw [← hf.2] at hdz
  cases hdz

theorem not_good_nil_sep (n : Nat) : ¬ G ⟨n, 0, true, false⟩ [] := by
  rintro ⟨gt⟩
  have hf := gt.foldEq
  simp only [afold, Option.some.injEq, Prod.mk.injEq] at hf
  have hsf := gt.sepFalse
  rw [← hf.2] at hsf
  cases hsf

/-- After a label character the rest is good exactly when it is the RFC's
`*( ["-" / SP] labelchar )`. -/
theorem good_C : ∀ (m : Nat) (r : List UInt8), r.length = m → ∀ n, 1 ≤ n →
    (G (C n) r ↔ labelTail r = true) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro r hr n h1
  have IH : ∀ (r' : List UInt8) (k : Nat), r'.length < m → 1 ≤ k →
      (G ⟨k, 0, false, false⟩ r' ↔ labelTail r' = true) :=
    fun r' k hl hk1 => ih r'.length hl r' rfl k hk1
  show G ⟨n, 0, false, false⟩ r ↔ _
  cases r with
  | nil => exact ⟨fun _ => rfl, fun _ => good_nil_C n⟩
  | cons c rest =>
    have hc := toNat_lt c
    simp only [List.length_cons] at hr
    by_cases h45 : c.toNat = 45
    · have hl' : ¬ LabelChar c := by rw [labelChar_iff]; omega
      have hj : (c == 0x2D || c == 0x20) = true := (joins_iff c).mpr (Or.inl h45)
      rw [good_cons_some _ c rest (step_dash n false c h45)]
      cases rest with
      | nil => simp [not_good_nil_dash, labelTail_one, hl']
      | cons d rest' =>
        have hd := toNat_lt d
        rw [labelTail_two]
        simp only [List.length_cons] at hr
        by_cases hd45 : d.toNat = 45
        · rw [good_cons_some _ d rest' (step_dash1 n false d hd45)]
          have : ¬ LabelChar d := by rw [labelChar_iff]; omega
          have hng := ng_run rest' ⟨n, 2, false, false⟩ rfl (by simp) (by simp)
          simp [hng, hl', this]
        · have hs := step_pending n d hd45 (by omega)
          rw [char_refused] at hs
          by_cases hbad : (n + 1 = 0 ∧ d.toNat = 32) ∨ (true = true ∧ d.toNat = 32) ∨
              d.toNat ≤ 31 ∨ 127 ≤ d.toNat
          · rw [ite_eq_left hbad] at hs
            have hbn := hbad
            simp only [eq_self_iff_true, true_and, Bool.false_eq_true, false_and, false_or] at hbn
            have : ¬ LabelChar d := by rw [labelChar_iff]; omega
            simp [good_cons_none _ d rest' hs, hl', this]
          · rw [ite_eq_right hbad] at hs
            have hbn := hbad
            simp only [eq_self_iff_true, true_and, Bool.false_eq_true, false_and, false_or] at hbn
            have hl : LabelChar d := by rw [labelChar_iff]; omega
            have h32 : decide (d.toNat = 32) = false := by simp; omega
            rw [h32] at hs
            rw [good_cons_some _ d rest' hs, IH rest' (n + 1 + 1) (by omega) (by omega)]
            simp only [hl, hl', hj, decide_true, decide_false, Bool.false_and, Bool.true_and,
              Bool.false_or]
    · have hs := step_plain n false c h45
      rw [char_refused] at hs
      by_cases hbad : (n = 0 ∧ c.toNat = 32) ∨ (false = true ∧ c.toNat = 32) ∨
          c.toNat ≤ 31 ∨ 127 ≤ c.toNat
      · rw [ite_eq_left hbad] at hs
        have hbn := hbad
        simp only [eq_self_iff_true, true_and, Bool.false_eq_true, false_and, false_or] at hbn
        have hl' : ¬ LabelChar c := by rw [labelChar_iff]; omega
        have hj : (c == 0x2D || c == 0x20) = false := by
          cases e : (c == 0x2D || c == 0x20)
          · rfl
          · exact absurd ((joins_iff c).mp e) (by omega)
        rw [iff_false_left (good_cons_none _ c rest hs)]
        intro h
        cases rest with
        | nil => simp [labelTail_one, hl'] at h
        | cons d rest' =>
          rw [labelTail_two] at h
          simp [hl', hj] at h
      · rw [ite_eq_right hbad] at hs
        have hbn := hbad
        simp only [eq_self_iff_true, true_and, Bool.false_eq_true, false_and, false_or] at hbn
        by_cases h32 : c.toNat = 32
        · have hsep : decide (c.toNat = 32) = true := by simp [h32]
          rw [hsep] at hs
          rw [good_cons_some _ c rest hs]
          have hl' : ¬ LabelChar c := by rw [labelChar_iff]; omega
          have hj : (c == 0x2D || c == 0x20) = true := (joins_iff c).mpr (Or.inr h32)
          cases rest with
          | nil => simp [not_good_nil_sep, labelTail_one, hl']
          | cons d rest' =>
            have hd := toNat_lt d
            rw [labelTail_two]
            simp only [List.length_cons] at hr
            by_cases hd45 : d.toNat = 45
            · rw [good_cons_some _ d rest' (step_dash (n + 1) true d hd45)]
              have : ¬ LabelChar d := by rw [labelChar_iff]; omega
              have hng := ng_pending rest' ⟨n + 1, 1, true, false⟩ rfl rfl (Or.inr rfl)
              simp [hng, hl', this]
            · have hs2 := step_plain (n + 1) true d hd45
              rw [char_refused] at hs2
              by_cases hbad2 : (n + 1 = 0 ∧ d.toNat = 32) ∨ (true = true ∧ d.toNat = 32) ∨
                  d.toNat ≤ 31 ∨ 127 ≤ d.toNat
              · rw [ite_eq_left hbad2] at hs2
                have hbn := hbad2
                simp only [eq_self_iff_true, true_and, Bool.false_eq_true, false_and, false_or] at hbn
                have : ¬ LabelChar d := by rw [labelChar_iff]; omega
                simp [good_cons_none _ d rest' hs2, hl', this]
              · rw [ite_eq_right hbad2] at hs2
                have hbn := hbad2
                simp only [eq_self_iff_true, true_and, Bool.false_eq_true, false_and, false_or] at hbn
                have hl : LabelChar d := by rw [labelChar_iff]; omega
                have hd32 : decide (d.toNat = 32) = false := by simp; omega
                rw [hd32] at hs2
                rw [good_cons_some _ d rest' hs2, IH rest' (n + 1 + 1) (by omega) (by omega)]
                simp only [hl, hl', hj, decide_true, decide_false, Bool.false_and,
                  Bool.true_and, Bool.false_or]
        · have hl : LabelChar c := by rw [labelChar_iff]; omega
          have hj : (c == 0x2D || c == 0x20) = false := by
            cases e : (c == 0x2D || c == 0x20)
            · rfl
            · exact absurd ((joins_iff c).mp e) (by omega)
          have hsep : decide (c.toNat = 32) = false := by simp [h32]
          rw [hsep] at hs
          rw [good_cons_some _ c rest hs, IH rest (n + 1) (by omega) (by omega)]
          cases rest with
          | nil => simp [labelTail_nil, labelTail_one, hl]
          | cons d rest' =>
            rw [labelTail_two]
            simp only [hl, decide_true, Bool.true_and, hj, Bool.false_and, Bool.or_false]

/-- From the start of the label the bytes are good exactly when they are an
RFC 7468 label. -/
theorem good_start (r : List UInt8) : G ⟨0, 0, false, false⟩ r ↔ Label r := by
  cases r with
  | nil => exact ⟨fun _ => trivial, fun _ => good_nil_C 0⟩
  | cons c rest =>
    have hc := toNat_lt c
    simp only [Label]
    by_cases h45 : c.toNat = 45
    · rw [good_cons_some _ c rest (step_dash 0 false c h45)]
      have : ¬ LabelChar c := by rw [labelChar_iff]; omega
      have hng := ng_pending rest ⟨0, 1, false, false⟩ rfl rfl (Or.inl rfl)
      simp [hng, this]
    · have hs := step_plain 0 false c h45
      rw [char_refused] at hs
      by_cases hbad : (0 = 0 ∧ c.toNat = 32) ∨ (false = true ∧ c.toNat = 32) ∨
          c.toNat ≤ 31 ∨ 127 ≤ c.toNat
      · rw [ite_eq_left hbad] at hs
        have hbn := hbad
        simp only [eq_self_iff_true, true_and, Bool.false_eq_true, false_and, false_or] at hbn
        have : ¬ LabelChar c := by rw [labelChar_iff]; omega
        simp [good_cons_none _ c rest hs, this]
      · rw [ite_eq_right hbad] at hs
        have hbn := hbad
        simp only [eq_self_iff_true, true_and, Bool.false_eq_true, false_and, false_or] at hbn
        have hl : LabelChar c := by rw [labelChar_iff]; omega
        have hsep : decide (c.toNat = 32) = false := by simp; omega
        rw [hsep] at hs
        rw [good_cons_some _ c rest hs,
          show (⟨0 + 1, 0, false, false⟩ : AS) = C 1 from rfl,
          good_C rest.length rest rfl 1 (by omega)]
        simp only [hl, true_and]

/-- The five closing hyphen-minuses end the boundary at the last of them
exactly from a good state. -/
theorem closing (t : Bool) (σ : AS) (h : Inv σ) :
    (∃ σ', afold (some (t, σ)) [45, 45, 45, 45, 45] = some (true, σ')) ↔
      σ.dashes = 0 ∧ σ.sep = false ∧ σ.suffix = false := by
  obtain ⟨len, d, sep, suf⟩ := σ
  have hd : suf = true ∨ d ≤ 4 := h
  simp only
  cases suf with
  | true => simp [afold, astep]
  | false =>
    have : d ≤ 4 := by simpa using hd
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl | rfl <;>
      cases sep <;> simp [afold, astep]

/-- The boundary step, from the start of the label, over the label and the
five closing hyphen-minuses. -/
theorem abstract_label (L : List UInt8) :
    (∃ σ', afold (some (false, ⟨0, 0, false, false⟩)) (L ++ [45, 45, 45, 45, 45]) =
        some (true, σ')) ↔ Label L := by
  rw [afold_append, ← good_start]
  cases e : afold (some (false, ⟨0, 0, false, false⟩)) L with
  | none =>
    simp only [afold_none, reduceCtorEq, exists_false, false_iff]
    rintro ⟨gt⟩
    have hf := gt.foldEq
    rw [e] at hf
    cases hf
  | some p =>
    obtain ⟨t, σ⟩ := p
    rw [closing t σ (afold_inv L false _ (Or.inr (by simp)) e)]
    constructor
    · rintro ⟨hd, hsep, hsuf⟩
      exact ⟨{ done := t, state := σ, foldEq := e, dashesZero := hd, sepFalse := hsep,
               suffixFalse := hsuf }⟩
    · rintro ⟨gt⟩
      have hf := gt.foldEq
      rw [e] at hf
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      exact ⟨hf.2 ▸ gt.dashesZero, hf.2 ▸ gt.sepFalse, hf.2 ▸ gt.suffixFalse⟩

/-! ### The translated step -/

theorem astep_measure (σ : AS) (c : UInt8) {t : Bool} {σ' : AS}
    (e : astep σ c = some (t, σ')) : σ'.len + σ'.dashes ≤ σ.len + σ.dashes + 1 := by
  obtain ⟨len, d, sep, suf⟩ := σ
  revert e
  cases suf with
  | true =>
    simp only [astep, ↓reduceIte]
    split_ifs
    · intro e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      dsimp only
      omega
    · intro e
      cases e
  | false =>
    simp only [astep, dash, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> (try simp only [char]) <;> (try split_ifs) <;> intro e <;>
      first
        | (simp only [Option.some.injEq, Prod.mk.injEq] at e
           obtain ⟨-, rfl⟩ := e
           dsimp only
           omega)
        | cases e

/-- The step the parser runs per byte, stopping at the first refusal. -/
def cstep («at» : Usize) (acc : core.result.Result Bool x509.Error × x509.PemBlocks) (b : U8) :
    Result (core.result.Result Bool x509.Error × x509.PemBlocks) :=
  match acc.1 with
  | .Ok _ => x509.PemBlocks.impl.boundary acc.2 b «at»
  | .Err e => ok (.Err e, acc.2)

theorem cfold_err («at» : Usize) (l : List U8) (e : x509.Error) (s : x509.PemBlocks) :
    l.foldlM (cstep «at») (.Err e, s) = ok (.Err e, s) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.foldlM_cons, cstep, bind_tc_ok, ih]

theorem fold_sim («at» : Usize) : ∀ (l : List U8) (s : x509.PemBlocks) (t : Bool), Done s →
    Inv (α s) → (α s).len + (α s).dashes + l.length ≤ Usize.max →
    ((∃ s', l.foldlM (cstep «at») (.Ok t, s) = ok (.Ok true, s')) ↔
      ∃ σ', afold (some (t, α s)) (l.map fun b => UInt8.ofNat b.val) = some (true, σ'))
  | [], s, t, _, _, _ => by
    simp only [List.foldlM_nil, pure_tc_eq, ok.injEq, Prod.mk.injEq, List.map_nil, afold,
      Option.some.injEq]
    constructor
    · rintro ⟨s', h, -⟩
      cases h
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨σ', h, -⟩
      cases h
      exact ⟨_, rfl, rfl⟩
  | b :: l, s, t, hd, hi, hm => by
    simp only [List.length_cons] at hm
    obtain ⟨r, s', hb, hR⟩ := boundary_effect s b «at» hd hi (by omega)
    simp only [List.foldlM_cons, cstep, hb, bind_tc_ok, List.map_cons, afold]
    cases ho : astep (α s) (UInt8.ofNat b.val) with
    | none =>
      rw [ho] at hR
      obtain ⟨e, rfl⟩ := hR
      simp [cfold_err, afold_none]
    | some p =>
      obtain ⟨t', σ⟩ := p
      rw [ho] at hR
      obtain ⟨rfl, hα, hd'⟩ := hR
      have hi' : Inv (α s') := hα ▸ astep_inv _ _ hi ho
      have hm' : (α s').len + (α s').dashes + l.length ≤ Usize.max := by
        have := astep_measure _ _ ho
        rw [hα]
        omega
      rw [fold_sim «at» l s' t' hd' hi' hm', hα]

/-- RFC 7468 section 3 (`label = [ labelchar *( ["-" / SP] labelchar ) ]`,
`labelchar = %x21-2C / %x2E-7E`, `preeb = "-----BEGIN " label "-----"`,
`posteb = "-----END " label "-----"`) and section 2 (exactly five
hyphen-minuses end a boundary; labels have no consecutive, leading or
trailing spaces or hyphen-minuses): once the parser has read a boundary's
prefix, its boundary step, run over a label and five hyphen-minuses,
finishes the boundary at the last of them exactly when the label is an
RFC 7468 label. The one bound is that the bytes fit in memory: the step
counts them in a `usize`. -/
theorem pem_label_parser_rfc (s : x509.PemBlocks)
    (hprefix : (s.state = 2#u8 ∧ s.boundary.«prefix» = 9#usize) ∨
      (s.state ≠ 2#u8 ∧ s.boundary.«prefix» = 11#usize))
    (hsuffix : s.boundary.suffix = false) (hdashes : s.boundary.dashes = 0#usize)
    (hlen : s.boundary.label_len = 0#usize) (hsep : s.boundary.separator = false)
    («at» : Usize) (l : List U8) (hfit : l.length + 5 ≤ Usize.max) :
    (∃ s', (l ++ [45#u8, 45#u8, 45#u8, 45#u8, 45#u8]).foldlM
        (fun (acc : core.result.Result Bool x509.Error × x509.PemBlocks) (b : U8) =>
          match acc.1 with
          | .Ok _ => x509.PemBlocks.impl.boundary acc.2 b «at»
          | .Err e => ok (.Err e, acc.2))
        (.Ok false, s) = ok (.Ok true, s')) ↔
      Label (l.map fun b => UInt8.ofNat b.val) := by
  have hα : α s = ⟨0, 0, false, false⟩ := by
    simp only [α, hsuffix, hsep, hdashes, hlen]
    rfl
  change (∃ s', (l ++ _).foldlM (cstep «at») _ = _) ↔ _
  rw [fold_sim «at» _ s false hprefix (by rw [hα]; exact Or.inr (by simp))
    (by rw [hα]; simp only [List.length_append, List.length_cons, List.length_nil]; omega), hα,
    List.map_append]
  have h5 : [45#u8, 45#u8, 45#u8, 45#u8, 45#u8].map (fun b : U8 => UInt8.ofNat b.val) =
      [45, 45, 45, 45, 45] := by decide
  rw [h5, abstract_label]

/-- The emitter (`valid_label`) and the parser (`pem_label_parser_rfc`) both
hold labels to RFC 7468: each accepts exactly the RFC 7468 labels. -/
theorem pem_label_both_rfc (l : Slice U8) (hfit : l.val.length + 5 ≤ Usize.max)
    (s : x509.PemBlocks)
    (hprefix : (s.state = 2#u8 ∧ s.boundary.«prefix» = 9#usize) ∨
      (s.state ≠ 2#u8 ∧ s.boundary.«prefix» = 11#usize))
    (hsuffix : s.boundary.suffix = false) (hdashes : s.boundary.dashes = 0#usize)
    (hlen : s.boundary.label_len = 0#usize) (hsep : s.boundary.separator = false)
    («at» : Usize) :
    (x509.valid_label l = ok true ↔ Label (l.val.map fun b => UInt8.ofNat b.val)) ∧
    ((∃ s', (l.val ++ [45#u8, 45#u8, 45#u8, 45#u8, 45#u8]).foldlM
        (fun (acc : core.result.Result Bool x509.Error × x509.PemBlocks) (b : U8) =>
          match acc.1 with
          | .Ok _ => x509.PemBlocks.impl.boundary acc.2 b «at»
          | .Err e => ok (.Err e, acc.2))
        (.Ok false, s) = ok (.Ok true, s')) ↔
      Label (l.val.map fun b => UInt8.ofNat b.val)) :=
  ⟨X509CodecPem.pem_label_rfc l,
    pem_label_parser_rfc s hprefix hsuffix hdashes hlen hsep «at» l.val hfit⟩

/-! ### Witness and mutant -/

/-- A parser that has just read `-----BEGIN `. -/
def begun : x509.PemBlocks where
  state := 0#u8
  position := 0#usize
  line_len := 0#usize
  boundary := x509.BoundaryLine.mk 11#usize false 0#usize 0#usize 0#usize false false
  labels := Array.repeat 2#usize fictionet_codec.parse.Span.EMPTY
  bits := 0#u32
  «have» := 0#u8
  pads := 0#u8
  padded := false
  count := 0#usize
  frame_len := 0#usize
  out := none

theorem begun_state : begun.state ≠ 2#u8 := by
  intro h
  have := congrArg UScalar.val h
  simp [begun] at this

/-- A one-byte label of a space is no label. -/
def space : Slice U8 := Slice.from [32#u8] (by scalar_tac)

/-- The one-byte space label fits in memory. -/
theorem space_fits : space.val.length + 5 ≤ Usize.max := by
  rw [show space.val = [32#u8] from Slice.from_val _ _]
  simp only [List.length_cons, List.length_nil]
  scalar_tac

/-- A one-byte label fits. -/
theorem dash_fits : X509CodecPem.dash.val.length + 5 ≤ Usize.max := by
  rw [show X509CodecPem.dash.val = [45#u8] from Slice.from_val _ _]
  simp only [List.length_cons, List.length_nil]
  scalar_tac

theorem space_not_label : ¬ Label (space.val.map fun b => UInt8.ofNat b.val) := by
  rw [show space.val = [32#u8] from Slice.from_val _ _]
  decide

theorem label_mutant_refuted
    (claim : ∀ (l : Slice U8) (_ : l.val.length + 5 ≤ Usize.max) (s : x509.PemBlocks)
      (_ : (s.state = 2#u8 ∧ s.boundary.«prefix» = 9#usize) ∨
        (s.state ≠ 2#u8 ∧ s.boundary.«prefix» = 11#usize))
      (_ : s.boundary.suffix = false) (_ : s.boundary.dashes = 0#usize)
      (_ : s.boundary.label_len = 0#usize) (_ : s.boundary.separator = false)
      («at» : Usize),
      (x509.valid_label l = ok true ↔ Label (l.val.map fun b => UInt8.ofNat b.val)) ∧
      ((∃ s', (l.val ++ [45#u8, 45#u8, 45#u8, 45#u8, 45#u8]).foldlM
          (fun (acc : core.result.Result Bool x509.Error × x509.PemBlocks) (b : U8) =>
            match acc.1 with
            | .Ok _ => (fun (s : x509.PemBlocks) (_ : U8) (_ : Usize) =>
                (ok (.Ok true, s) : Result (core.result.Result Bool x509.Error ×
                  x509.PemBlocks))) acc.2 b «at»
            | .Err e => ok (.Err e, acc.2))
          (.Ok false, s) = ok (.Ok true, s')) ↔
        Label (l.val.map fun b => UInt8.ofNat b.val))) : False := by
  have h := (claim space space_fits begun (Or.inr ⟨begun_state, rfl⟩) rfl rfl rfl rfl
    0#usize).2.mp ⟨begun, by rw [show space.val = [32#u8] from Slice.from_val _ _]; simp⟩
  exact space_not_label h

end X509CodecPemParse
