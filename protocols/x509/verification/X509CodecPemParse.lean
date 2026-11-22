import X509CodecNames
import FictionetProtoX509.Groups.x509_PemBlocks_label_dash
import FictionetProtoX509.Groups.x509_PemBlocks_base64_digit

/-!
# The PEM parser's label and base64 checks meet RFC 7468

Two steps of the PEM parser `PemBlocks`, each stated against RFC 7468:

* `pem_label_parser_rfc`: once a boundary line's `-----BEGIN ` or
  `-----END ` prefix has been read, `PemBlocks::boundary`, run over the
  label and the five closing hyphen-minuses, finishes the boundary at the
  last of them exactly when the label is an RFC 7468 `label` of at most 64
  bytes, the crate's label limit (`MAX_PEM_LABEL`). `pem_label_both_rfc` joins
  it to the emitter's check of the same rule (`X509CodecPem.pem_label_rfc`).
* `base64_digit_rfc`: on a byte other than the pad, before any pad,
  `PemBlocks::base64_digit` returns the value the RFC 4648 table gives the
  byte when the byte is a `base64char`, and refuses it otherwise.
-/

open Aeneas Aeneas.Std Result fictionet_proto_x509 X509Spec.Pem

set_option linter.unusedSimpArgs false

namespace X509CodecPemParse

/-- Equality of scalars, by value. -/
theorem litU {ty : UScalarTy} (a b : UScalar ty) : a = b ↔ a.val = b.val :=
  ⟨congrArg _, UScalar.eq_of_val_eq⟩

theorem toNat_u8 (b : U8) : (UInt8.ofNat b.val).toNat = b.val := X509CodecPem.toNat_u8 b

/-! ## Base64 digits -/

/-- The RFC 4648 table as numbers: the code of the symbol for `v < 64`. -/
def symNat (v : Nat) : Nat :=
  if v < 26 then 65 + v else if v < 52 then 97 + (v - 26) else if v < 62 then 48 + (v - 52)
  else if v = 62 then 43 else 47

/-- `base64char`, as numbers. -/
def IsB64 (n : Nat) : Prop :=
  (65 ≤ n ∧ n ≤ 90) ∨ (97 ≤ n ∧ n ≤ 122) ∨ (48 ≤ n ∧ n ≤ 57) ∨ n = 43 ∨ n = 47

theorem base64Symbol_eq (v : Nat) : base64Symbol v = UInt8.ofNat (symNat v) := by
  unfold base64Symbol symNat
  split_ifs <;> rfl

theorem symNat_lt (v : Nat) : symNat v < 256 := by
  unfold symNat
  split_ifs <;> omega

theorem symNat_b64 (v : Nat) (h : v < 64) : IsB64 (symNat v) := by
  unfold symNat IsB64
  split_ifs <;> omega

theorem symNat_inj (v w : Nat) (hv : v < 64) (hw : w < 64) (h : symNat v = symNat w) : v = w := by
  unfold symNat at h
  split_ifs at h <;> omega

theorem ofNat_inj (a c : Nat) (ha : a < 256) (hc : c < 256) :
    UInt8.ofNat a = UInt8.ofNat c ↔ a = c := by
  rw [← UInt8.toNat_inj, UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  simp only [UInt8.size, Nat.reducePow] at *
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem base64Char_iff (b : U8) : Base64Char (UInt8.ofNat b.val) ↔ IsB64 b.val := by
  simp only [Base64Char, toNat_u8, IsB64]

/-- What `fictionet_codec::base64::digit` returns: the value of a
`base64char`, nothing for any other byte. -/
def DigitOk (n : Nat) : Option U8 → Prop
  | some v => v.val < 64 ∧ symNat v.val = n
  | none => ¬ IsB64 n

theorem digit_spec (b : U8) : ∃ o, fictionet_codec.base64.digit b = ok o ∧ DigitOk b.val o := by
  have hb : b.val < 256 := by scalar_tac
  have e65 : 65#u8 ≤ b ↔ 65 ≤ b.val := by constructor <;> intro h <;> scalar_tac
  have e90 : b ≤ 90#u8 ↔ b.val ≤ 90 := by constructor <;> intro h <;> scalar_tac
  have e97 : 97#u8 ≤ b ↔ 97 ≤ b.val := by constructor <;> intro h <;> scalar_tac
  have e122 : b ≤ 122#u8 ↔ b.val ≤ 122 := by constructor <;> intro h <;> scalar_tac
  have e48 : 48#u8 ≤ b ↔ 48 ≤ b.val := by constructor <;> intro h <;> scalar_tac
  have e57 : b ≤ 57#u8 ↔ b.val ≤ 57 := by constructor <;> intro h <;> scalar_tac
  unfold fictionet_codec.base64.digit
  simp only [e65, e90, e97, e122, e48, e57, lift, bind_ok]
  split_ifs
  all_goals first
    | (refine ⟨_, rfl, ?_⟩
       simp only [DigitOk, core.num.U8.wrapping_sub_val_eq, core.num.U8.wrapping_add_val_eq,
         UScalar.size_UScalarTyU8, U8.size, U8.numBits, symNat, IsB64]
       split_ifs <;> scalar_tac)
    | (split
       · exact ⟨_, rfl, by simp [DigitOk, symNat]; try rfl⟩
       · exact ⟨_, rfl, by simp [DigitOk, symNat]; try rfl⟩
       · refine ⟨_, rfl, ?_⟩
         rename_i h1 h2
         have n43 : b.val ≠ 43 := fun e => h1 ((litU _ _).mpr e)
         have n47 : b.val ≠ 47 := fun e => h2 ((litU _ _).mpr e)
         simp only [DigitOk, IsB64]
         omega)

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
  have hne : (b != 61#u8) = true := by simpa using hb
  have hb256 : b.val < 256 := by scalar_tac
  obtain ⟨o, ho, hok⟩ := digit_spec b
  have hcomp : x509.PemBlocks.base64_digit s b =
      ok ((match o with | some w => .Ok w | none => .Err .Pem), s) := by
    cases o <;> simp [x509.PemBlocks.base64_digit, hne, hp, ho]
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

/-- What the boundary step keeps of the parser: the label's length, the
hyphen-minuses in a row, whether the last label byte was a separator, and
whether the closing hyphen-minuses are done. -/
structure AS where
  len : Nat
  dashes : Nat
  sep : Bool
  suffix : Bool

/-- A pending hyphen-minus before a label byte joins two label words. -/
def dash (σ : AS) : Option AS :=
  if σ.dashes ≠ 1 then some σ
  else if σ.len = 0 then none
  else if σ.sep then none
  else some { σ with len := σ.len + 1, dashes := 0, sep := true }

/-- A label byte other than a hyphen-minus. -/
def char (σ : AS) (c : UInt8) : Option (Bool × AS) :=
  if (σ.len = 0 ∧ c.toNat = 32) ∨ (σ.sep = true ∧ c.toNat = 32) ∨ c.toNat ≤ 31 ∨ 127 ≤ c.toNat then
    none
  else if 64 < σ.len + 1 then none
  else some (false, { σ with len := σ.len + 1, sep := decide (c.toNat = 32) })

/-- One byte of the boundary after its prefix: `none` is a refusal, `true`
ends the boundary. -/
def astep (σ : AS) (c : UInt8) : Option (Bool × AS) :=
  if σ.suffix then
    if c.toNat = 32 ∨ c.toNat = 9 ∨ c.toNat = 11 ∨ c.toNat = 12 then some (false, σ) else none
  else if c.toNat = 45 then
    if σ.dashes + 1 = 5 then
      if σ.sep then none else some (true, { σ with dashes := 5, suffix := true })
    else some (false, { σ with dashes := σ.dashes + 1 })
  else if 1 < σ.dashes then none
  else match dash σ with
    | none => none
    | some σ₁ => char σ₁ c

/-- Runs `astep`, stopping at the first refusal. -/
def afold : Option (Bool × AS) → List UInt8 → Option (Bool × AS)
  | none, _ => none
  | some p, [] => some p
  | some (_, σ), c :: r => afold (astep σ c) r

/-- What `astep` keeps true: the label limit, and at most four hyphen-minuses
in a row before the boundary ends. -/
def Inv (σ : AS) : Prop := σ.len ≤ 64 ∧ (σ.suffix = true ∨ σ.dashes ≤ 4)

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
  obtain ⟨hl, hd⟩ := h
  simp only at hl hd
  revert e
  cases suf with
  | true =>
    simp only [astep, ↓reduceIte]
    split_ifs
    · intro e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact ⟨hl, hd⟩
    · intro e
      cases e
  | false =>
    have hd4 : d ≤ 4 := by simpa using hd
    simp only [astep, dash, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> (try simp only [char]) <;> (try split_ifs) <;> intro e <;>
      first
        | (simp only [Option.some.injEq, Prod.mk.injEq] at e
           obtain ⟨-, rfl⟩ := e
           unfold Inv
           dsimp only
           first
             | exact ⟨hl, Or.inl rfl⟩
             | exact ⟨by omega, Or.inr (by omega)⟩)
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

/-- The boundary ends well after `r` from `σ`: no refusal, no hyphen-minus
pending, no separator last, and the closing hyphen-minuses still to come. -/
def G (σ : AS) (r : List UInt8) : Prop :=
  ∃ u σ', afold (some (false, σ)) r = some (u, σ') ∧ σ'.dashes = 0 ∧ σ'.sep = false ∧
    σ'.suffix = false

theorem good_cons_some (σ : AS) (c : UInt8) (r : List UInt8) {t : Bool} {σ' : AS}
    (h : astep σ c = some (t, σ')) : G σ (c :: r) ↔ G σ' r := by
  unfold G
  simp only [afold, h]
  cases r with
  | nil => simp [afold]
  | cons d r => simp [afold]

theorem good_cons_none (σ : AS) (c : UInt8) (r : List UInt8) (h : astep σ c = none) :
    ¬ G σ (c :: r) := by
  unfold G
  simp [afold, h, afold_none]

theorem ng_suffix : ∀ (r : List UInt8) (σ : AS), σ.suffix = true → ¬ G σ r
  | [], σ, h => by simp [G, afold, h]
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
    rintro ⟨u, σ', e, h0, -, -⟩
    simp only [afold, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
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
  | nil => simp [G, afold, h1]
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

/-- A label byte the boundary refuses, after `n ≥ 1` label bytes. -/
theorem char_refused (n : Nat) (sep : Bool) (c : UInt8) :
    char ⟨n, 0, sep, false⟩ c =
      if (n = 0 ∧ c.toNat = 32) ∨ (sep = true ∧ c.toNat = 32) ∨ c.toNat ≤ 31 ∨ 127 ≤ c.toNat then
        none
      else if 64 < n + 1 then none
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

/-- After a label character the rest is good exactly when it is the RFC's
`*( ["-" / SP] labelchar )` within the limit. -/
theorem good_C : ∀ (m : Nat) (r : List UInt8), r.length = m → ∀ n, 1 ≤ n → n ≤ 64 →
    (G (C n) r ↔ labelTail r = true ∧ n + r.length ≤ 64) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro r hr n h1 h64
  have IH : ∀ (r' : List UInt8) (k : Nat), r'.length < m → 1 ≤ k → k ≤ 64 →
      (G ⟨k, 0, false, false⟩ r' ↔ labelTail r' = true ∧ k + r'.length ≤ 64) :=
    fun r' k hl hk1 hk64 => ih r'.length hl r' rfl k hk1 hk64
  show G ⟨n, 0, false, false⟩ r ↔ _
  cases r with
  | nil => simp [G, afold, labelTail_nil, h64]
  | cons c rest =>
    have hc := toNat_lt c
    simp only [List.length_cons] at hr ⊢
    by_cases h45 : c.toNat = 45
    · -- a hyphen-minus: the next byte must be a label character
      have hl' : ¬ LabelChar c := by rw [labelChar_iff]; omega
      have hj : (c == 0x2D || c == 0x20) = true := (joins_iff c).mpr (Or.inl h45)
      rw [good_cons_some _ c rest (step_dash n false c h45)]
      cases rest with
      | nil => simp [G, afold, labelTail_one, hl']
      | cons d rest' =>
        have hd := toNat_lt d
        rw [labelTail_two]
        simp only [List.length_cons] at hr ⊢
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
            by_cases hlim : 64 < n + 1 + 1
            · rw [ite_eq_left hlim] at hs
              simp only [good_cons_none _ d rest' hs, false_iff, not_and]
              intro _
              omega
            · rw [ite_eq_right hlim] at hs
              have h32 : decide (d.toNat = 32) = false := by simp; omega
              rw [h32] at hs
              rw [good_cons_some _ d rest' hs, IH rest' (n + 1 + 1) (by omega) (by omega)
                (by omega)]
              simp only [hl, hl', hj, decide_true, decide_false, Bool.false_and, Bool.true_and,
                Bool.false_or]
              constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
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
        rintro ⟨h, -⟩
        cases rest with
        | nil => simp [labelTail_one, hl'] at h
        | cons d rest' =>
          rw [labelTail_two] at h
          simp [hl', hj] at h
      · rw [ite_eq_right hbad] at hs
        have hbn := hbad
        simp only [eq_self_iff_true, true_and, Bool.false_eq_true, false_and, false_or] at hbn
        by_cases hlim : 64 < n + 1
        · rw [ite_eq_left hlim] at hs
          rw [iff_false_left (good_cons_none _ c rest hs)]
          rintro ⟨-, h⟩
          omega
        · rw [ite_eq_right hlim] at hs
          by_cases h32 : c.toNat = 32
          · -- a space: the next byte must be a label character
            have hsep : decide (c.toNat = 32) = true := by simp [h32]
            rw [hsep] at hs
            rw [good_cons_some _ c rest hs]
            have hl' : ¬ LabelChar c := by rw [labelChar_iff]; omega
            have hj : (c == 0x2D || c == 0x20) = true := (joins_iff c).mpr (Or.inr h32)
            cases rest with
            | nil => simp [G, afold, labelTail_one, hl']
            | cons d rest' =>
              have hd := toNat_lt d
              rw [labelTail_two]
              simp only [List.length_cons] at hr ⊢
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
                  by_cases hlim2 : 64 < n + 1 + 1
                  · rw [ite_eq_left hlim2] at hs2
                    simp only [good_cons_none _ d rest' hs2, false_iff, not_and]
                    intro _
                    omega
                  · rw [ite_eq_right hlim2] at hs2
                    have hd32 : decide (d.toNat = 32) = false := by simp; omega
                    rw [hd32] at hs2
                    rw [good_cons_some _ d rest' hs2, IH rest' (n + 1 + 1) (by omega)
                      (by omega) (by omega)]
                    simp only [hl, hl', hj, decide_true, decide_false, Bool.false_and,
                      Bool.true_and, Bool.false_or]
                    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
          · -- a label character
            have hl : LabelChar c := by rw [labelChar_iff]; omega
            have hj : (c == 0x2D || c == 0x20) = false := by
              cases e : (c == 0x2D || c == 0x20)
              · rfl
              · exact absurd ((joins_iff c).mp e) (by omega)
            have hsep : decide (c.toNat = 32) = false := by simp [h32]
            rw [hsep] at hs
            rw [good_cons_some _ c rest hs, IH rest (n + 1) (by omega) (by omega) (by omega)]
            cases rest with
            | nil => simp [labelTail_nil, labelTail_one, hl]
            | cons d rest' =>
              rw [labelTail_two]
              simp only [hl, decide_true, Bool.true_and, hj, Bool.false_and, Bool.or_false,
                List.length_cons]
              constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩

/-- From the start of the label the bytes are good exactly when they are an
RFC 7468 label within the limit. -/
theorem good_start (r : List UInt8) : G ⟨0, 0, false, false⟩ r ↔ Label r ∧ r.length ≤ 64 := by
  cases r with
  | nil => simp [G, afold, Label]
  | cons c rest =>
    have hc := toNat_lt c
    simp only [Label, List.length_cons]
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
      · rw [ite_eq_right hbad, ite_eq_right (by omega)] at hs
        have hbn := hbad
        simp only [eq_self_iff_true, true_and, Bool.false_eq_true, false_and, false_or] at hbn
        have hl : LabelChar c := by rw [labelChar_iff]; omega
        have hsep : decide (c.toNat = 32) = false := by simp; omega
        rw [hsep] at hs
        rw [good_cons_some _ c rest hs,
          show (⟨0 + 1, 0, false, false⟩ : AS) = C 1 from rfl,
          good_C rest.length rest rfl 1 (by omega) (by omega)]
        simp only [hl, true_and]
        constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩

/-- The five closing hyphen-minuses end the boundary at the last of them
exactly from a good state. -/
theorem closing (t : Bool) (σ : AS) (h : Inv σ) :
    (∃ σ', afold (some (t, σ)) [45, 45, 45, 45, 45] = some (true, σ')) ↔
      σ.dashes = 0 ∧ σ.sep = false ∧ σ.suffix = false := by
  obtain ⟨len, d, sep, suf⟩ := σ
  obtain ⟨-, hd⟩ := h
  simp only at hd ⊢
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
        some (true, σ')) ↔ Label L ∧ L.length ≤ 64 := by
  rw [afold_append, ← good_start]
  unfold G
  cases e : afold (some (false, ⟨0, 0, false, false⟩)) L with
  | none => simp [afold_none]
  | some p =>
    obtain ⟨t, σ⟩ := p
    rw [closing t σ (afold_inv L false _ ⟨by simp, by simp⟩ e)]
    simp

/-! ### The translated step -/

/-- The boundary's prefix has been read. -/
def Done (s : x509.PemBlocks) : Prop :=
  (s.state = 2#u8 ∧ s.boundary.«prefix» = 9#usize) ∨ (s.state ≠ 2#u8 ∧ s.boundary.«prefix» = 11#usize)

/-- What `astep` sees of the parser. -/
def α (s : x509.PemBlocks) : AS :=
  ⟨s.boundary.label_len.val, s.boundary.dashes.val, s.boundary.separator, s.boundary.suffix⟩

theorem prefix_done (s : x509.PemBlocks) (h : Done s) :
    ∃ n, x509.PemBlocks.prefix_byte s = ok (none, n) := by
  unfold x509.PemBlocks.prefix_byte x509.byte_at
  rcases h with ⟨hs, hp⟩ | ⟨hs, hp⟩
  · have hl : x509.PEM_END.val.length = 9 := x509.PEM_END.property
    simp only [hs, ↓reduceIte, lift, Array.to_slice, bind_ok, hp]
    have : ¬ (9#usize < Slice.len (Slice.from x509.PEM_END.val (by scalar_tac))) := by
      have := Slice.len_val (Slice.from x509.PEM_END.val (by scalar_tac))
      simp only [Slice.length, Slice.from_val, hl] at this
      scalar_tac
    simp only [this, ↓reduceIte, bind_ok]
    exact ⟨_, rfl⟩
  · have hl : x509.PEM_BEGIN.val.length = 11 := x509.PEM_BEGIN.property
    simp only [hs, ↓reduceIte, lift, Array.to_slice, bind_ok, hp]
    have : ¬ (11#usize < Slice.len (Slice.from x509.PEM_BEGIN.val (by scalar_tac))) := by
      have := Slice.len_val (Slice.from x509.PEM_BEGIN.val (by scalar_tac))
      simp only [Slice.length, Slice.from_val, hl] at this
      scalar_tac
    simp only [this, ↓reduceIte, bind_ok]
    exact ⟨_, rfl⟩

theorem add_one (x : Usize) (h : x.val ≤ 100) :
    ∃ z : Usize, Usize.checked_add x 1#usize = some z ∧ z.val = x.val + 1 := by
  have spec := Usize.checked_add_bv_spec x 1#usize
  cases e : Usize.checked_add x 1#usize with
  | none =>
    rw [e] at spec
    simp only at spec
    have : (1#usize).val = 1 := rfl
    have : 4294967295 ≤ Usize.max := by scalar_tac
    omega
  | some z =>
    rw [e] at spec
    exact ⟨z, rfl, by simpa using spec.2.1⟩

theorem pem_blank_spec (b : U8) :
    x509.pem_blank b =
      ok (decide (b.val = 32 ∨ b.val = 9 ∨ b.val = 11 ∨ b.val = 12)) := by
  have v : (32#u8).val = 32 ∧ (9#u8).val = 9 ∧ (11#u8).val = 11 ∧ (12#u8).val = 12 :=
    ⟨rfl, rfl, rfl, rfl⟩
  unfold x509.pem_blank
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, litU b, v.1, v.2.1, v.2.2.1, v.2.2.2]
  omega

theorem refused_spec (len : Usize) (sep : Bool) (b : U8) :
    x509.label_byte_refused len sep b =
      ok (decide ((len.val = 0 ∧ b.val = 32) ∨ (sep = true ∧ b.val = 32) ∨ b.val ≤ 31 ∨
        127 ≤ b.val)) := by
  have e31 : b ≤ 31#u8 ↔ b.val ≤ 31 := by constructor <;> intro h <;> scalar_tac
  have e127 : b ≥ 127#u8 ↔ 127 ≤ b.val := by constructor <;> intro h <;> scalar_tac
  have e0 : len = 0#usize ↔ len.val = 0 := litU len 0#usize
  have e32 : b = 32#u8 ↔ b.val = 32 := litU b 32#u8
  unfold x509.label_byte_refused
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, e31, e127, e0, e32]
  tauto

/-- How a step of the translated boundary relates to `astep`. -/
def R (o : Option (Bool × AS)) (r : core.result.Result Bool x509.Error) (s' : x509.PemBlocks) :
    Prop :=
  match o with
  | none => ∃ e, r = .Err e
  | some (t, σ) => r = .Ok t ∧ α s' = σ ∧ Done s'

theorem label_dash_spec (s : x509.PemBlocks) (hl : s.boundary.label_len.val ≤ 64) :
    ∃ r s₁, x509.PemBlocks.label_dash s = ok (r, s₁) ∧
      match dash (α s) with
      | none => ∃ e, r = .Err e
      | some σ₁ => r = .Ok () ∧ α s₁ = σ₁ ∧ s₁.state = s.state ∧
          s₁.boundary.«prefix» = s.boundary.«prefix» := by
  unfold x509.PemBlocks.label_dash
  by_cases h1 : s.boundary.dashes = 1#usize
  · have h1' : s.boundary.dashes.val = 1 := by rw [h1]; rfl
    simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : s.boundary.label_len = 0#usize
    · have h0' : s.boundary.label_len.val = 0 := by rw [h0]; rfl
      simp only [h0, ↓reduceIte]
      exact ⟨_, _, rfl, by simp [dash, α, h1', h0']⟩
    · have h0' : s.boundary.label_len.val ≠ 0 := fun e => h0 ((litU _ _).mpr e)
      simp only [h0, ↓reduceIte]
      by_cases hs : s.boundary.separator = true
      · simp only [hs, ↓reduceIte]
        exact ⟨_, _, rfl, by simp [dash, α, h1', h0', hs]⟩
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨z, hz, hzv⟩ := add_one s.boundary.label_len (by omega)
        simp only [lift, hz, bind_ok, core.option.Option.ok_or_some, Library.result_branch_ok]
        refine ⟨_, _, rfl, ?_⟩
        simp only [dash, α, h1', h0', ne_eq, not_true_eq_false, ↓reduceIte, hs,
          Bool.false_eq_true, Option.some.injEq, true_and, hzv]
        trivial
  · have h1' : s.boundary.dashes.val ≠ 1 := fun e => h1 ((litU _ _).mpr e)
    have : (s.boundary.dashes != 1#usize) = true := by simpa using h1
    simp only [this, ↓reduceIte]
    exact ⟨_, _, rfl, by simp [dash, α, h1']⟩

theorem dash_len (σ σ₁ : AS) (h : dash σ = some σ₁) : σ₁.len ≤ σ.len + 1 := by
  revert h
  unfold dash
  split_ifs <;> intro h <;>
    first
      | (simp only [Option.some.injEq] at h
         subst h
         first | omega | (dsimp only; omega))
      | cases h

theorem R_some {t : Bool} {σ : AS} {r : core.result.Result Bool x509.Error}
    {s' : x509.PemBlocks} (h1 : r = .Ok t) (h2 : α s' = σ) (h3 : Done s') :
    R (some (t, σ)) r s' := ⟨h1, h2, h3⟩

/-- One step of the translated boundary after its prefix is `astep`. -/
theorem sim (s : x509.PemBlocks) (b : U8) («at» : Usize) (hd : Done s) (hi : Inv (α s)) :
    ∃ r s', x509.PemBlocks.impl.boundary s b «at» = ok (r, s') ∧
      R (astep (α s) (UInt8.ofNat b.val)) r s' := by
  obtain ⟨n, hn⟩ := prefix_done s hd
  obtain ⟨hlen, hdash⟩ := hi
  simp only [α] at hlen hdash
  have hc := toNat_u8 b
  by_cases hsuf : s.boundary.suffix = true
  · by_cases hbl : b.val = 32 ∨ b.val = 9 ∨ b.val = 11 ∨ b.val = 12
    · have hpb : x509.pem_blank b = ok true := by
        rw [pem_blank_spec]
        simp only [decide_eq_true hbl]
      have hb : x509.PemBlocks.impl.boundary s b «at» = ok (.Ok false, s) := by
        simp [x509.PemBlocks.impl.boundary, hn, hsuf, hpb]
      have hst : astep (α s) (UInt8.ofNat b.val) = some (false, α s) := by
        rw [astep, ite_eq_left (show (α s).suffix = true from hsuf), hc, ite_eq_left hbl]
      exact ⟨_, _, hb, by rw [hst]; exact R_some rfl rfl hd⟩
    · have hpb : x509.pem_blank b = ok false := by
        rw [pem_blank_spec]
        simp only [decide_eq_false hbl]
      have hb : x509.PemBlocks.impl.boundary s b «at» = ok (.Err .Pem, s) := by
        simp [x509.PemBlocks.impl.boundary, hn, hsuf, hpb]
      have hst : astep (α s) (UInt8.ofNat b.val) = none := by
        rw [astep, ite_eq_left (show (α s).suffix = true from hsuf), hc, ite_eq_right hbl]
      exact ⟨_, _, hb, by rw [hst]; exact ⟨_, rfl⟩⟩
  · have hsuf' : s.boundary.suffix = false := by simpa using hsuf
    have hd4 : s.boundary.dashes.val ≤ 4 := by simpa [hsuf'] using hdash
    by_cases h45 : b.val = 45
    · have hb45 : b = 45#u8 := (litU _ _).mpr h45
      have hc45 : (UInt8.ofNat b.val).toNat = 45 := by rw [hc, h45]
      obtain ⟨z, hz, hzv⟩ := add_one s.boundary.dashes (by omega)
      by_cases h5 : s.boundary.dashes.val + 1 = 5
      · have hz5 : z = 5#usize := (litU _ _).mpr (by rw [hzv, h5]; rfl)
        by_cases hs : s.boundary.separator = true
        · have hb : x509.PemBlocks.impl.boundary s b «at» =
              ok (.Err .Pem, { s with boundary := { s.boundary with dashes := z } }) := by
            simp [x509.PemBlocks.impl.boundary, hn, hsuf', hb45, lift, hz, hz5, hs,
              Library.result_branch_ok]
          have hst : astep (α s) (UInt8.ofNat b.val) = none := by
            rw [astep, ite_eq_right (show ¬ (α s).suffix = true from hsuf), ite_eq_left hc45,
              ite_eq_left (show (α s).dashes + 1 = 5 from h5),
              ite_eq_left (show (α s).sep = true from hs)]
          exact ⟨_, _, hb, by rw [hst]; exact ⟨_, rfl⟩⟩
        · have hb : x509.PemBlocks.impl.boundary s b «at» =
              ok (.Ok true,
                { s with boundary := { s.boundary with dashes := z, suffix := true } }) := by
            simp [x509.PemBlocks.impl.boundary, hn, hsuf', hb45, lift, hz, hz5, hs,
              Library.result_branch_ok]
          have hst : astep (α s) (UInt8.ofNat b.val) =
              some (true, { α s with dashes := 5, suffix := true }) := by
            rw [astep, ite_eq_right (show ¬ (α s).suffix = true from hsuf), ite_eq_left hc45,
              ite_eq_left (show (α s).dashes + 1 = 5 from h5),
              ite_eq_right (show ¬ (α s).sep = true from hs)]
          exact ⟨_, _, hb, by rw [hst]; exact R_some rfl (by simp [α, hzv, h5]) hd⟩
      · have hz5 : ¬ z = 5#usize := fun e => h5 (by rw [← hzv, e]; rfl)
        have hb : x509.PemBlocks.impl.boundary s b «at» =
            ok (.Ok false, { s with boundary := { s.boundary with dashes := z } }) := by
          simp [x509.PemBlocks.impl.boundary, hn, hsuf', hb45, lift, hz, hz5,
            Library.result_branch_ok]
        have hst : astep (α s) (UInt8.ofNat b.val) =
            some (false, { α s with dashes := (α s).dashes + 1 }) := by
          rw [astep, ite_eq_right (show ¬ (α s).suffix = true from hsuf), ite_eq_left hc45,
            ite_eq_right (show ¬ (α s).dashes + 1 = 5 from h5)]
        exact ⟨_, _, hb, by rw [hst]; exact R_some rfl (by simp [α, hzv]) hd⟩
    · have hb45 : ¬ b = 45#u8 := fun e => h45 ((litU _ _).mp e)
      have hc45 : ¬ (UInt8.ofNat b.val).toNat = 45 := by rw [hc]; exact h45
      by_cases h2 : 1 < s.boundary.dashes.val
      · have hgt : s.boundary.dashes > 1#usize := by scalar_tac
        have hb : x509.PemBlocks.impl.boundary s b «at» = ok (.Err .Pem, s) := by
          simp [x509.PemBlocks.impl.boundary, hn, hsuf', hb45, hgt]
        have hst : astep (α s) (UInt8.ofNat b.val) = none := by
          rw [astep, ite_eq_right (show ¬ (α s).suffix = true from hsuf), ite_eq_right hc45,
            ite_eq_left (show 1 < (α s).dashes from h2)]
        exact ⟨_, _, hb, by rw [hst]; exact ⟨_, rfl⟩⟩
      · have hgt : ¬ s.boundary.dashes > 1#usize := by scalar_tac
        have hst : astep (α s) (UInt8.ofNat b.val) =
            match dash (α s) with
            | none => none
            | some σ₁ => char σ₁ (UInt8.ofNat b.val) := by
          rw [astep, ite_eq_right (show ¬ (α s).suffix = true from hsuf), ite_eq_right hc45,
            ite_eq_right (show ¬ 1 < (α s).dashes from h2)]
        obtain ⟨r, s₁, hr, hrel⟩ := label_dash_spec s hlen
        rw [hst]
        generalize hda : dash (α s) = o at hrel ⊢
        cases o with
        | none =>
          obtain ⟨e, rfl⟩ := hrel
          have hb : x509.PemBlocks.impl.boundary s b «at» = ok (.Err e, s₁) := by
            simp [x509.PemBlocks.impl.boundary, hn, hsuf', hb45, hgt, hr,
              Library.result_branch_err, Library.result_residual_same]
          exact ⟨_, _, hb, ⟨e, rfl⟩⟩
        | some σ₁ =>
          obtain ⟨rfl, hα, hst₁, hpre⟩ := hrel
          have hd₁ : Done s₁ := by
            unfold Done
            rw [hst₁, hpre]
            exact hd
          have hlen₁ : s₁.boundary.label_len.val ≤ 65 := by
            have h1 := dash_len _ _ hda
            have e1 : s₁.boundary.label_len.val = σ₁.len := by rw [← hα]; rfl
            simp only [α] at h1
            omega
          subst hα
          have v32 : (32#u8).val = 32 := rfl
          by_cases hbad : (s₁.boundary.label_len.val = 0 ∧ b.val = 32) ∨
              (s₁.boundary.separator = true ∧ b.val = 32) ∨ b.val ≤ 31 ∨ 127 ≤ b.val
          · have href : x509.label_byte_refused s₁.boundary.label_len s₁.boundary.separator b =
                ok true := by
              rw [refused_spec]
              simp only [decide_eq_true hbad]
            have hb : x509.PemBlocks.impl.boundary s b «at» = ok (.Err .Pem, s₁) := by
              simp [x509.PemBlocks.impl.boundary, hn, hsuf', hb45, hgt, hr,
                Library.result_branch_ok, href]
            have hch : char (α s₁) (UInt8.ofNat b.val) = none := by
              simp only [char, α, hc]
              rw [ite_eq_left hbad]
            exact ⟨_, _, hb, by
              show R (char (α s₁) (UInt8.ofNat b.val)) _ _
              rw [hch]
              exact ⟨_, rfl⟩⟩
          · have href : x509.label_byte_refused s₁.boundary.label_len s₁.boundary.separator b =
                ok false := by
              rw [refused_spec]
              simp only [decide_eq_false hbad]
            obtain ⟨z, hz, hzv⟩ := add_one s₁.boundary.label_len (by omega)
            have hmax : (x509.MAX_PEM_LABEL).val = 64 := by
              simp only [x509.MAX_PEM_LABEL]
              rfl
            by_cases hlim : 64 < s₁.boundary.label_len.val + 1
            · have hgtz : z > x509.MAX_PEM_LABEL := by scalar_tac
              have hgtv : x509.MAX_PEM_LABEL.val < z.val := by omega
              have hb : x509.PemBlocks.impl.boundary s b «at» =
                  ok (.Err .Limit, { s₁ with boundary := { s₁.boundary with label_len := z } }) := by
                simp [x509.PemBlocks.impl.boundary, hn, hsuf', hb45, hgt, hr,
                  Library.result_branch_ok, href, lift, hz, hgtz, hgtv]
              have hch : char (α s₁) (UInt8.ofNat b.val) = none := by
                simp only [char, α, hc]
                rw [ite_eq_right hbad, ite_eq_left hlim]
              exact ⟨_, _, hb, by
                show R (char (α s₁) (UInt8.ofNat b.val)) _ _
                rw [hch]
                exact ⟨_, rfl⟩⟩
            · have hgtz : ¬ z > x509.MAX_PEM_LABEL := by scalar_tac
              have hgtv : z.val ≤ x509.MAX_PEM_LABEL.val := by omega
              have hb : x509.PemBlocks.impl.boundary s b «at» =
                  ok (.Ok false, { s₁ with boundary :=
                    { s₁.boundary with label_len := z, separator := decide (b = 32#u8) } }) := by
                simp [x509.PemBlocks.impl.boundary, hn, hsuf', hb45, hgt, hr,
                  Library.result_branch_ok, href, lift, hz, hgtz, hgtv]
              have hch : char (α s₁) (UInt8.ofNat b.val) =
                  some (false, ⟨s₁.boundary.label_len.val + 1, s₁.boundary.dashes.val,
                    decide (b.val = 32), s₁.boundary.suffix⟩) := by
                simp only [char, α, hc]
                rw [ite_eq_right hbad, ite_eq_right hlim]
              refine ⟨_, _, hb, ?_⟩
              show R (char (α s₁) (UInt8.ofNat b.val)) _ _
              rw [hch]
              exact R_some rfl (by simp [α, hzv, litU b 32#u8, v32]) hd₁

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
    Inv (α s) →
    ((∃ s', l.foldlM (cstep «at») (.Ok t, s) = ok (.Ok true, s')) ↔
      ∃ σ', afold (some (t, α s)) (l.map fun b => UInt8.ofNat b.val) = some (true, σ'))
  | [], s, t, _, _ => by
    simp only [List.foldlM_nil, pure_tc_eq, ok.injEq, Prod.mk.injEq, List.map_nil, afold,
      Option.some.injEq]
    constructor
    · rintro ⟨s', h, -⟩
      cases h
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨σ', h, -⟩
      cases h
      exact ⟨_, rfl, rfl⟩
  | b :: l, s, t, hd, hi => by
    obtain ⟨r, s', hb, hR⟩ := sim s b «at» hd hi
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
      rw [fold_sim «at» l s' t' hd' hi', hα]

/-- RFC 7468 section 3 (`label = [ labelchar *( ["-" / SP] labelchar ) ]`,
`labelchar = %x21-2C / %x2E-7E`, `preeb = "-----BEGIN " label "-----"`,
`posteb = "-----END " label "-----"`) and section 2 (exactly five
hyphen-minuses end a boundary; labels have no consecutive, leading or
trailing spaces or hyphen-minuses): once the parser has read a boundary's
prefix, its boundary step, run over a label and five hyphen-minuses,
finishes the boundary at the last of them exactly when the label is an
RFC 7468 label of at most 64 bytes, the crate's label limit. -/
theorem pem_label_parser_rfc (s : x509.PemBlocks)
    (hprefix : (s.state = 2#u8 ∧ s.boundary.«prefix» = 9#usize) ∨
      (s.state ≠ 2#u8 ∧ s.boundary.«prefix» = 11#usize))
    (hsuffix : s.boundary.suffix = false) (hdashes : s.boundary.dashes = 0#usize)
    (hlen : s.boundary.label_len = 0#usize) (hsep : s.boundary.separator = false)
    («at» : Usize) (l : List U8) :
    (∃ s', (l ++ [45#u8, 45#u8, 45#u8, 45#u8, 45#u8]).foldlM
        (fun (acc : core.result.Result Bool x509.Error × x509.PemBlocks) (b : U8) =>
          match acc.1 with
          | .Ok _ => x509.PemBlocks.impl.boundary acc.2 b «at»
          | .Err e => ok (.Err e, acc.2))
        (.Ok false, s) = ok (.Ok true, s')) ↔
      l.length ≤ 64 ∧ Label (l.map fun b => UInt8.ofNat b.val) := by
  have hα : α s = ⟨0, 0, false, false⟩ := by
    simp only [α, hsuffix, hsep, hdashes, hlen]
    rfl
  change (∃ s', (l ++ _).foldlM (cstep «at») _ = _) ↔ _
  rw [fold_sim «at» _ s false hprefix (by rw [hα]; exact ⟨by simp, by simp⟩), hα,
    List.map_append]
  have h5 : [45#u8, 45#u8, 45#u8, 45#u8, 45#u8].map (fun b : U8 => UInt8.ofNat b.val) =
      [45, 45, 45, 45, 45] := by decide
  rw [h5, abstract_label, List.length_map, and_comm]

/-- The emitter (`valid_label`) and the parser (`pem_label_parser_rfc`) both
hold labels to RFC 7468: each accepts exactly the RFC 7468 labels of at
most 64 bytes, the crate's label limit. -/
theorem pem_label_both_rfc (l : Slice U8) (s : x509.PemBlocks)
    (hprefix : (s.state = 2#u8 ∧ s.boundary.«prefix» = 9#usize) ∨
      (s.state ≠ 2#u8 ∧ s.boundary.«prefix» = 11#usize))
    (hsuffix : s.boundary.suffix = false) (hdashes : s.boundary.dashes = 0#usize)
    (hlen : s.boundary.label_len = 0#usize) (hsep : s.boundary.separator = false)
    («at» : Usize) :
    (x509.valid_label l = ok true ↔
      l.val.length ≤ 64 ∧ Label (l.val.map fun b => UInt8.ofNat b.val)) ∧
    ((∃ s', (l.val ++ [45#u8, 45#u8, 45#u8, 45#u8, 45#u8]).foldlM
        (fun (acc : core.result.Result Bool x509.Error × x509.PemBlocks) (b : U8) =>
          match acc.1 with
          | .Ok _ => x509.PemBlocks.impl.boundary acc.2 b «at»
          | .Err e => ok (.Err e, acc.2))
        (.Ok false, s) = ok (.Ok true, s')) ↔
      l.val.length ≤ 64 ∧ Label (l.val.map fun b => UInt8.ofNat b.val)) :=
  ⟨X509CodecPem.pem_label_rfc l,
    pem_label_parser_rfc s hprefix hsuffix hdashes hlen hsep «at» l.val⟩

/-! ### Witness and mutant -/

/-- A parser that has just read `-----BEGIN `. -/
def begun : x509.PemBlocks where
  state := 0#u8
  position := 0#usize
  line_len := 0#usize
  boundary := ⟨11#usize, false, 0#usize, 0#usize, 0#usize, false, false⟩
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

theorem space_not_label : ¬ Label (space.val.map fun b => UInt8.ofNat b.val) := by
  rw [show space.val = [32#u8] from Slice.from_val _ _]
  decide

theorem label_mutant_refuted
    (claim : ∀ (l : Slice U8) (s : x509.PemBlocks)
      (_ : (s.state = 2#u8 ∧ s.boundary.«prefix» = 9#usize) ∨
        (s.state ≠ 2#u8 ∧ s.boundary.«prefix» = 11#usize))
      (_ : s.boundary.suffix = false) (_ : s.boundary.dashes = 0#usize)
      (_ : s.boundary.label_len = 0#usize) (_ : s.boundary.separator = false)
      («at» : Usize),
      (x509.valid_label l = ok true ↔
        l.val.length ≤ 64 ∧ Label (l.val.map fun b => UInt8.ofNat b.val)) ∧
      ((∃ s', (l.val ++ [45#u8, 45#u8, 45#u8, 45#u8, 45#u8]).foldlM
          (fun (acc : core.result.Result Bool x509.Error × x509.PemBlocks) (b : U8) =>
            match acc.1 with
            | .Ok _ => (fun (s : x509.PemBlocks) (_ : U8) (_ : Usize) =>
                (ok (.Ok true, s) : Result (core.result.Result Bool x509.Error ×
                  x509.PemBlocks))) acc.2 b «at»
            | .Err e => ok (.Err e, acc.2))
          (.Ok false, s) = ok (.Ok true, s')) ↔
        l.val.length ≤ 64 ∧ Label (l.val.map fun b => UInt8.ofNat b.val))) : False := by
  have h := ((claim space begun (Or.inr ⟨begun_state, rfl⟩) rfl rfl rfl rfl 0#usize).2.mp
    ⟨begun, by rw [show space.val = [32#u8] from Slice.from_val _ _]; simp⟩).2
  exact space_not_label h

end X509CodecPemParse
