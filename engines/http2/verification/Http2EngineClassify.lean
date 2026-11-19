import Http2EngineArena

/-! # What a field list says: lemmas toward `fields::classify`

The engine's `fields::classify` (engines/http2/src/fields.rs) is meant to
classify a field list as the spec's `Interface.classify` does, with the
shared section checks of `HttpSemantics.sectionValid` for HTTP/2 (RFC 9113
sections 8.1.1, 8.2 and 8.3, RFC 9110 and RFC 3986). This file holds lemmas
toward that theorem, from the octet ranges up. It does not prove it yet.
Each lemma states its result with the spec's own definitions
(`Interface.tokenByte`, `Interface.fieldValid`, `Interface.hexValue`, the
digit test of `Interface.decimal`), or is bridged to them here, so the
local predicates cannot drift from the spec.

What is proved against the spec so far: the first test of `classify`,
`fs.all fieldValid`, as `all_valid_spec` (RFC 9113 section 8.2.1), and
the response arm: `classify_response` unfolds the spec's `classify` on a
response site to `responseStatus`, and `response_spec` gives the engine's
`fields::response` that same answer.

The field list the translated function reads is `fieldsOf octets lengths`:
each field takes its name and then its value from what is left of the
octets, and a length past the end stops there.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena

namespace Http2EngineClassify

/-! ## The field list the octets and lengths stand for -/

/-- Fields from `octets`, each `(name, value)` length pair taking its name
and then its value from what is left; a length past the end stops there. -/
def decode : List UInt8 → List (Nat × Nat) → List Http2Spec.Interface.Field
  | _, [] => []
  | octets, (n, v) :: rest =>
    ⟨octets.take n, (octets.drop n).take v⟩ :: decode ((octets.drop n).drop v) rest

/-- The field list of a translated octet slice and length slice. -/
def fieldsOf (octets : Slice U8) (lengths : Slice fictionet_engine_http2.FieldLengths) :
    List Http2Spec.Interface.Field :=
  decode (octets.val.map octet) (lengths.val.map fun l => (l.name.val, l.value.val))

/-! ## Octet ranges -/

/-- The octets `o[a..b]`. -/
def seg (o : Slice U8) (a b : Nat) : List U8 := (o.val.drop a).take (b - a)

theorem sindex_ok (o : Slice U8) (i : Usize) (h : i.val < o.val.length) :
    Slice.index_usize o i = ok o.val[i.val] := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec o i (by simpa using h))
  rw [hx, hxv]

theorem seg_cons (o : Slice U8) (a b : Nat) (h : a < b) (hb : b ≤ o.val.length) :
    seg o a b = o.val[a]'(by omega) :: seg o (a + 1) b := by
  simp only [seg]
  rw [List.drop_eq_getElem_cons (by omega)]
  have : b - a = (b - (a + 1)) + 1 := by omega
  rw [this, List.take_succ_cons]

theorem seg_nil (o : Slice U8) (a b : Nat) (h : b ≤ a) : seg o a b = [] := by
  simp [seg, Nat.sub_eq_zero_of_le h]

/-! ## `find` -/

/-- The first `sep` from `a` on, before `b`, is at `r`; `r = b` when there
is none. -/
def FindsAt (o : Slice U8) (a b : Nat) (sep : U8) (r : Nat) : Prop :=
  a ≤ r ∧ r ≤ b ∧ (∀ k (hk : k < o.val.length), a ≤ k → k < r → o.val[k] ≠ sep) ∧
    ∀ (hr : r < b) (hl : r < o.val.length), o.val[r] = sep

theorem find_loop_spec (o : Slice U8) (b : Usize) (sep : U8) (hb : b.val ≤ o.val.length) :
    ∀ (n : Nat) (at0 : Usize), b.val - at0.val ≤ n → at0.val ≤ b.val →
      ∃ r : Usize, fictionet_engine_http2.fields.find_loop o b sep at0 = ok r ∧
        FindsAt o at0.val b.val sep r.val := by
  intro n
  induction n with
  | zero =>
    intro at0 hn hab
    have he : at0.val = b.val := by omega
    rw [fictionet_engine_http2.fields.find_loop]
    have hlt : ¬ at0 < b := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨b, rfl, by omega, le_rfl, fun k _ h1 h2 => absurd h2 (by omega),
      fun hr => absurd hr (by omega)⟩
  | succ n ih =>
    intro at0 hn hab
    rw [fictionet_engine_http2.fields.find_loop]
    by_cases hlt : at0 < b
    · have hltv : at0.val < b.val := (UScalar.lt_equiv _ _).mp hlt
      have hl : at0.val < o.val.length := by omega
      simp only [hlt, ↓reduceIte, sindex_ok o at0 hl, bind_ok]
      by_cases hs : o.val[at0.val] = sep
      · simp only [hs, ↓reduceIte]
        refine ⟨at0, rfl, le_rfl, by omega, fun k _ h1 h2 => absurd h2 (by omega), fun _ _ => hs⟩
      · simp only [hs, ↓reduceIte]
        obtain ⟨a1, ha1, ha1v⟩ := usize_add at0 1#usize (by have := b.hBounds; scalar_tac)
        simp only [ha1, bind_ok]
        obtain ⟨r, hr, h1, h2, h3, h4⟩ := ih a1 (by rw [ha1v]; simp; omega)
          (by rw [ha1v]; simp; omega)
        have ha1v' : a1.val = at0.val + 1 := by rw [ha1v]; rfl
        rw [ha1v'] at h1 h3
        refine ⟨r, hr, by omega, h2, ?_, h4⟩
        intro k hk hk1 hk2
        rcases Nat.lt_or_ge k (at0.val + 1) with h | h
        · have : k = at0.val := by omega
          subst this; exact hs
        · exact h3 k hk h hk2
    · have hge : b.val ≤ at0.val := by
        have := (UScalar.lt_equiv at0 b).not.mp hlt; omega
      simp only [hlt, ↓reduceIte]
      exact ⟨b, rfl, hab, le_rfl, fun k _ h1 h2 => absurd h2 (by omega),
        fun hr => absurd hr (by omega)⟩

theorem find_spec (o : Slice U8) (a b : Usize) (sep : U8) (hab : a.val ≤ b.val)
    (hb : b.val ≤ o.val.length) :
    ∃ r : Usize, fictionet_engine_http2.fields.find o a b sep = ok r ∧
      FindsAt o a.val b.val sep r.val := by
  unfold fictionet_engine_http2.fields.find
  exact find_loop_spec o b sep hb _ a le_rfl hab

/-! ## Every octet of a range -/

/-- A loop that tests each octet of `o[at..b]` with a test that cannot
fail, stopping at the first that fails it, decides `(seg o at b).all`. -/
theorem all_loop_spec (o : Slice U8) (b : Usize) (test : U8 → Result Bool) (p : U8 → Bool)
    (htest : ∀ x, test x = ok (p x))
    (loop : Usize → Result Bool) (hb : b.val ≤ o.val.length)
    (unfold_loop : ∀ at0 : Usize, loop at0 =
      if at0 < b then do
        let x ← Slice.index_usize o at0
        let t ← test x
        if t then do let at1 ← at0 + 1#usize; loop at1 else ok false
      else ok true) :
    ∀ (n : Nat) (at0 : Usize), b.val - at0.val ≤ n →
      loop at0 = ok ((seg o at0.val b.val).all p) := by
  intro n
  induction n with
  | zero =>
    intro at0 hn
    rw [unfold_loop]
    have hlt : ¬ at0 < b := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [hlt, ↓reduceIte]
    rw [seg_nil o _ _ (by omega)]
    rfl
  | succ n ih =>
    intro at0 hn
    rw [unfold_loop]
    by_cases hlt : at0 < b
    · have hltv : at0.val < b.val := (UScalar.lt_equiv _ _).mp hlt
      have hl : at0.val < o.val.length := by omega
      simp only [hlt, ↓reduceIte, sindex_ok o at0 hl, bind_ok, htest, seg_cons o _ _ hltv hb,
        List.all_cons]
      by_cases hp : p o.val[at0.val]
      · obtain ⟨a1, ha1, ha1v⟩ := usize_add at0 1#usize (by have := b.hBounds; scalar_tac)
        simp only [hp, ↓reduceIte, ha1, bind_ok, Bool.true_and]
        rw [ih a1 (by rw [ha1v]; simp; omega), ha1v]
        simp
      · simp [hp]
    · have hge : b.val ≤ at0.val := by
        have := (UScalar.lt_equiv at0 b).not.mp hlt; omega
      simp only [hlt, ↓reduceIte]
      rw [seg_nil o _ _ hge]
      rfl

/-! ## Octet classes -/

/-- RFC 5234 appendix B.1: DIGIT. -/
def isDigit (x : U8) : Bool := decide (48 ≤ x.val ∧ x.val ≤ 57)

theorem digit_spec (x : U8) : fictionet_engine_http2.fields.digit x = ok (isDigit x) := by
  simp only [fictionet_engine_http2.fields.digit, isDigit, ok.injEq]
  simp [UScalar.le_equiv]

theorem digits_spec (o : Slice U8) (a b : Usize) (hb : b.val ≤ o.val.length) :
    fictionet_engine_http2.fields.digits o a b = ok ((seg o a.val b.val).all isDigit) := by
  unfold fictionet_engine_http2.fields.digits
  exact all_loop_spec o b _ isDigit digit_spec _ hb
    (fun at0 => by rw [fictionet_engine_http2.fields.digits_loop]) _ a le_rfl

/-- RFC 3986 section 2.1: HEXDIG, either case. -/
def isHex (x : U8) : Bool :=
  isDigit x || decide (65 ≤ x.val ∧ x.val ≤ 70) || decide (97 ≤ x.val ∧ x.val ≤ 102)

theorem hexdig_spec (x : U8) : fictionet_engine_http2.fields.hexdig x = ok (isHex x) := by
  simp only [fictionet_engine_http2.fields.hexdig, digit_spec, bind_ok, isHex, ok.injEq]
  simp [UScalar.le_equiv]

theorem all_hex_spec (o : Slice U8) (a b : Usize) (hb : b.val ≤ o.val.length) :
    fictionet_engine_http2.fields.all_hex o a b = ok ((seg o a.val b.val).all isHex) := by
  unfold fictionet_engine_http2.fields.all_hex
  exact all_loop_spec o b _ isHex hexdig_spec _ hb
    (fun at0 => by rw [fictionet_engine_http2.fields.all_hex_loop]) _ a le_rfl

/-! ## Octets as the spec reads them -/

theorem octet_toNat (x : U8) : (octet x).toNat = x.val := by simp [octet]

theorem u8_mk_val (v : BitVec 8) : (UScalar.mk v : U8).val = v.toNat := rfl

theorem octet_beq (x : U8) (n : UInt8) : (octet x == n) = (x.val == n.toNat) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, ← UInt8.toNat_inj, octet_toNat]

/-- A statement about every octet, checked on the 256 values. -/
theorem octet_all (P : UInt8 → Prop) (h : ∀ n : Fin 256, P (UInt8.ofNat n)) (x : U8) :
    P (octet x) := by
  have := h ⟨x.val, by have := x.hBounds; simpa using this⟩
  simpa [octet] using this

/-- `isDigit` is the digit test of the spec's `decimal` (RFC 9113 section
8.1.1). -/
theorem isDigit_octet (x : U8) :
    isDigit x = (48 ≤ (octet x).toNat && (octet x).toNat ≤ 57) := by
  simp [isDigit, octet_toNat]

/-- `isHex` holds exactly where the spec's `hexValue` is defined (RFC 3986
section 2.1). -/
theorem isHex_octet (x : U8) : isHex x = (Http2Spec.Interface.hexValue (octet x)).isSome := by
  have h := octet_all (fun b => (Http2Spec.Interface.hexValue b).isSome =
    ((48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 70) ||
      (97 ≤ b.toNat && b.toNat ≤ 102))) (by decide +kernel) x
  rw [h]
  simp [isHex, isDigit, octet_toNat]

/-- `digits` decides the digit test of the spec's `decimal` on the range. -/
theorem digits_decimal (o : Slice U8) (a b : Usize) (hb : b.val ≤ o.val.length) :
    fictionet_engine_http2.fields.digits o a b =
      ok (((seg o a.val b.val).map octet).all fun c => 48 ≤ c.toNat && c.toNat ≤ 57) := by
  rw [digits_spec o a b hb, List.all_map]
  congr 2
  funext x
  simp [isDigit_octet]

theorem marks_eq : Http2Spec.Interface.ascii "!#$%&'*+-.^_`|~" =
    [33, 35, 36, 37, 38, 39, 42, 43, 45, 46, 94, 95, 96, 124, 126] := by
  decide +kernel

/-- The tchar marks of RFC 9110 section 5.6.2, by value. -/
def tcharMark (n : Nat) : Bool :=
  n == 33 || n == 35 || n == 36 || n == 37 || n == 38 || n == 39 || n == 42 || n == 43 ||
  n == 45 || n == 46 || n == 94 || n == 95 || n == 96 || n == 124 || n == 126

theorem tokenByte_nat (x : U8) : Http2Spec.Interface.tokenByte (octet x) =
    ((48 ≤ x.val && x.val ≤ 57) || (65 ≤ x.val && x.val ≤ 90) || (97 ≤ x.val && x.val ≤ 122) ||
      tcharMark x.val) := by
  have h := octet_all (fun b =>
    ((48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
      (97 ≤ b.toNat && b.toNat ≤ 122) ||
      [(33 : UInt8), 35, 36, 37, 38, 39, 42, 43, 45, 46, 94, 95, 96, 124, 126].contains b) =
    ((48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
      (97 ≤ b.toNat && b.toNat ≤ 122) || tcharMark b.toNat)) (by decide +kernel) x
  simpa [Http2Spec.Interface.tokenByte, marks_eq, octet_toNat] using h

/-- RFC 9110 section 5.6.2: `tchar` is the spec's `tokenByte`. -/
theorem tchar_spec (x : U8) :
    fictionet_engine_http2.fields.tchar x = ok (Http2Spec.Interface.tokenByte (octet x)) := by
  rw [tokenByte_nat]
  unfold fictionet_engine_http2.fields.tchar
  split <;> simp_all [fictionet_engine_http2.fields.digit, fictionet_engine_http2.fields.alpha,
    fictionet_engine_http2.fields.upper, tcharMark, UScalar.le_equiv]
  all_goals simp only [u8_mk_val, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
  all_goals first | decide | (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega)

theorem upper_spec (x : U8) :
    fictionet_engine_http2.fields.upper x =
      ok (65 ≤ (octet x).toNat && (octet x).toNat ≤ 90) := by
  simp [fictionet_engine_http2.fields.upper, octet_toNat, UScalar.le_equiv]

/-- SP or HTAB, as the spec's `fieldValid` tests the ends of a value. -/
theorem wsp_spec (x : U8) :
    fictionet_engine_http2.fields.wsp x = ok (octet x == 32 || octet x == 9) := by
  simp only [fictionet_engine_http2.fields.wsp, octet_beq, ok.injEq]
  rw [Bool.eq_iff_iff]
  simp [UScalar.eq_equiv]

/-! ## Every octet of a range, with the test inline -/

/-- `all_loop_spec` for a loop whose test is written inline: `cont x` is
`true` exactly when the loop goes on past `x`. -/
theorem all_inline_spec (o : Slice U8) (b : Usize) (p : U8 → Bool)
    (loop : Usize → Result Bool) (hb : b.val ≤ o.val.length)
    (unfold_loop : ∀ at0 : Usize, loop at0 =
      if at0 < b then do
        let x ← Slice.index_usize o at0
        if p x then do let at1 ← at0 + 1#usize; loop at1 else ok false
      else ok true) :
    ∀ (n : Nat) (at0 : Usize), b.val - at0.val ≤ n →
      loop at0 = ok ((seg o at0.val b.val).all p) :=
  all_loop_spec o b (fun x => ok (p x)) p (fun _ => rfl) loop hb
    (fun at0 => by rw [unfold_loop at0]; simp only [bind_ok])

/-- The name test of `fieldValid`: a token octet, not uppercase. -/
def nameOctet (c : UInt8) : Bool :=
  Http2Spec.Interface.tokenByte c && !(65 ≤ c.toNat && c.toNat ≤ 90)

/-- The value test of `fieldValid`: HTAB, SP, VCHAR or obs-text. -/
def valueOctet (c : UInt8) : Bool := c == 9 || 32 ≤ c.toNat && c != 127

theorem lower_token_spec (o : Slice U8) (a b : Usize) (hb : b.val ≤ o.val.length) :
    fictionet_engine_http2.fields.lower_token o a b =
      ok (((seg o a.val b.val).map octet).all nameOctet) := by
  rw [List.all_map]
  unfold fictionet_engine_http2.fields.lower_token
  refine all_inline_spec o b (nameOctet ∘ octet) _ hb (fun at0 => ?_) _ a le_rfl
  rw [fictionet_engine_http2.fields.lower_token_loop]
  by_cases h : at0 < b <;> simp only [h, ↓reduceIte]
  congr 1
  funext x
  simp only [tchar_spec, upper_spec, bind_ok, Function.comp, nameOctet]
  by_cases ht : Http2Spec.Interface.tokenByte (octet x) = true <;>
    by_cases hu : (65 ≤ (octet x).toNat ∧ (octet x).toNat ≤ 90) <;> simp_all
  all_goals split_ifs <;> first | rfl | omega

theorem value_octets_spec (o : Slice U8) (a b : Usize) (hb : b.val ≤ o.val.length) :
    fictionet_engine_http2.fields.value_octets o a b =
      ok (((seg o a.val b.val).map octet).all valueOctet) := by
  rw [List.all_map]
  unfold fictionet_engine_http2.fields.value_octets
  refine all_inline_spec o b (valueOctet ∘ octet) _ hb (fun at0 => ?_) _ a le_rfl
  rw [fictionet_engine_http2.fields.value_octets_loop]
  by_cases h : at0 < b <;> simp only [h, ↓reduceIte]
  congr 1
  funext x
  have hv : ((x = 9#u8) || ((32#u8 <= x) && (x != 127#u8))) = (valueOctet ∘ octet) x := by
    simp only [Function.comp, valueOctet, octet_beq, bne, octet_toNat]
    rw [Bool.eq_iff_iff]
    simp [UScalar.eq_equiv, UScalar.le_equiv]
  simp only [hv]

/-! ## One field -/

/-- The field with name `o[s..ne]` and value `o[ne..ve]`. -/
def fieldAt (o : Slice U8) (s ne ve : Nat) : Http2Spec.Interface.Field :=
  ⟨(seg o s ne).map octet, (seg o ne ve).map octet⟩

theorem seg_length (o : Slice U8) (a b : Nat) (hb : b ≤ o.val.length) :
    (seg o a b).length = b - a := by
  simp [seg]; omega

theorem seg_getLast (o : Slice U8) (a b : Nat) (h : a < b) (hb : b ≤ o.val.length) :
    (seg o a b).getLast? = some (o.val[b - 1]'(by omega)) := by
  rw [List.getLast?_eq_getElem?, seg_length o a b hb]
  simp only [seg, List.getElem?_take, List.getElem?_drop]
  simp only [show b - a - 1 < b - a from by omega, ↓reduceIte]
  have : a + (b - a - 1) = b - 1 := by omega
  rw [this, List.getElem?_eq_getElem]

theorem pseudo_spec (o : Slice U8) (f : fictionet_engine_http2.fields.Bounds)
    (h1 : f.start.val ≤ f.name_end.val) (h2 : f.name_end.val ≤ o.val.length) :
    fictionet_engine_http2.fields.pseudo o f =
      ok (Http2Spec.Interface.pseudo (fieldAt o f.start f.name_end f.value_end)) := by
  unfold fictionet_engine_http2.fields.pseudo Http2Spec.Interface.pseudo fieldAt
  by_cases he : f.start = f.name_end
  · simp only [he, ↓reduceIte, seg_nil o _ _ le_rfl]
    rfl
  · have hlt : f.start.val < f.name_end.val := by
      have : f.start.val ≠ f.name_end.val := fun h => he (UScalar.eq_of_val_eq h)
      omega
    simp only [he, ↓reduceIte, sindex_ok o f.start (by omega), bind_ok,
      seg_cons o _ _ hlt h2, List.map_cons, List.head?_cons]
    simp only [Option.some_beq_some, octet_beq, ok.injEq]
    rw [Bool.eq_iff_iff]
    simp [UScalar.eq_equiv]

/-- `fieldValid` with its two octet tests named. -/
theorem fieldValid_eq (f : Http2Spec.Interface.Field) :
    Http2Spec.Interface.fieldValid f =
      let «name» := if Http2Spec.Interface.pseudo f then f.name.drop 1 else f.name
      (!«name».isEmpty && «name».all nameOctet && f.value.all valueOctet &&
        !(f.value.head?.any (fun b => b == 32 || b == 9)) &&
        !(f.value.getLast?.any (fun b => b == 32 || b == 9))) := rfl

/-- The name less a pseudo-header's ":" is `o[first..name_end]`. -/
theorem first_spec (o : Slice U8) (f : fictionet_engine_http2.fields.Bounds)
    (h1 : f.start.val ≤ f.name_end.val) (h2 : f.name_end.val ≤ o.val.length) :
    ∃ first : Usize,
      (if Http2Spec.Interface.pseudo (fieldAt o f.start f.name_end f.value_end) then
        f.start + 1#usize else ok f.start) = ok first ∧ first.val ≤ f.name_end.val ∧
      (if Http2Spec.Interface.pseudo (fieldAt o f.start f.name_end f.value_end) then
        (fieldAt o f.start f.name_end f.value_end).name.drop 1
        else (fieldAt o f.start f.name_end f.value_end).name) =
        (seg o first.val f.name_end.val).map octet := by
  by_cases hp : Http2Spec.Interface.pseudo (fieldAt o f.start f.name_end f.value_end) = true
  · have hlt : f.start.val < f.name_end.val := by
      rcases Nat.lt_or_ge f.start.val f.name_end.val with h | h
      · exact h
      · simp [Http2Spec.Interface.pseudo, fieldAt, seg_nil o _ _ h] at hp
    obtain ⟨s1, hs1, hs1v⟩ := usize_add f.start 1#usize
      (by have := f.name_end.hBounds; scalar_tac)
    have hs1v' : s1.val = f.start.val + 1 := by rw [hs1v]; simp
    refine ⟨s1, by simp only [hp, ↓reduceIte, hs1], by omega, ?_⟩
    simp only [hp, ↓reduceIte]
    simp only [fieldAt, seg_cons o _ _ hlt h2, List.map_cons, List.drop_succ_cons,
      List.drop_zero, hs1v']
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    exact ⟨f.start, rfl, h1, rfl⟩

/-- RFC 9113 section 8.2.1: `field_valid` is the spec's `fieldValid` of the
field at `f`. -/
theorem field_valid_spec (o : Slice U8) (f : fictionet_engine_http2.fields.Bounds)
    (h1 : f.start.val ≤ f.name_end.val) (h2 : f.name_end.val ≤ f.value_end.val)
    (h3 : f.value_end.val ≤ o.val.length) :
    fictionet_engine_http2.fields.field_valid o f =
      ok (Http2Spec.Interface.fieldValid (fieldAt o f.start f.name_end f.value_end)) := by
  unfold fictionet_engine_http2.fields.field_valid
  rw [pseudo_spec o f h1 (by omega), bind_ok, fieldValid_eq]
  obtain ⟨first, hfirst, hfn, hname⟩ := first_spec o f h1 (by omega)
  simp only [hfirst, bind_ok, hname]
  have hvalue : (fieldAt o f.start f.name_end f.value_end).value =
      (seg o f.name_end.val f.value_end.val).map octet := rfl
  simp only [hvalue]
  by_cases hfe : first = f.name_end
  · simp only [hfe, ↓reduceIte]
    simp [seg_nil o _ _ le_rfl]
  have hfl : first.val < f.name_end.val := by
    have : first.val ≠ f.name_end.val := fun h => hfe (UScalar.eq_of_val_eq h)
    omega
  simp only [hfe, ↓reduceIte, lower_token_spec o first f.name_end (by omega), bind_ok]
  have hne : ((seg o first.val f.name_end.val).map octet).isEmpty = false := by
    rw [seg_cons o _ _ hfl (by omega)]; rfl
  simp only [hne, Bool.not_false, Bool.true_and]
  by_cases hn : ((seg o first.val f.name_end.val).map octet).all nameOctet = true
  swap
  · simp only [Bool.not_eq_true] at hn
    simp [hn]
  simp only [hn, ↓reduceIte, Bool.true_and, value_octets_spec o f.name_end f.value_end h3,
    bind_ok]
  by_cases hv : ((seg o f.name_end.val f.value_end.val).map octet).all valueOctet = true
  swap
  · simp only [Bool.not_eq_true] at hv
    simp [hv]
  simp only [hv, ↓reduceIte, Bool.true_and]
  by_cases hve : f.name_end = f.value_end
  · simp only [hve, ↓reduceIte]
    simp [seg_nil o _ _ le_rfl]
  have hvl : f.name_end.val < f.value_end.val := by
    have : f.name_end.val ≠ f.value_end.val := fun h => hve (UScalar.eq_of_val_eq h)
    omega
  obtain ⟨l1, hl1, hl1v⟩ := usize_sub f.value_end 1#usize (by simp; omega)
  have hl1v' : l1.val = f.value_end.val - 1 := by rw [hl1v]; simp
  simp only [hve, ↓reduceIte, sindex_ok o f.name_end (by omega), bind_ok, wsp_spec,
    hl1, sindex_ok o l1 (by omega), hl1v']
  rw [List.head?_map, List.getLast?_map, seg_getLast o _ _ hvl h3,
    seg_cons o _ _ hvl h3, List.head?_cons]
  simp only [Option.map_some, Option.any_some]
  cases (octet o.val[f.name_end.val] == 32 || octet o.val[f.name_end.val] == 9) <;>
    cases (octet o.val[f.value_end.val - 1] == 32 || octet o.val[f.value_end.val - 1] == 9) <;>
    rfl

/-! ## The field list -/

theorem cast_u32_usize (v : U32) : (UScalar.cast .Usize v).val = v.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
  have := v.hBounds
  simp [UScalarTy.numBits] at this
  omega

/-- `bounds` cuts field `i` from `start` on as `decode` does: a length past
the end of the octets stops there. -/
theorem bounds_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (start i : Usize) (hs : start.val ≤ o.val.length) (hi : i.val < l.val.length) :
    ∃ f, fictionet_engine_http2.fields.bounds o l start i = ok f ∧ f.start = start ∧
      f.name_end.val = start.val + min l.val[i.val].name.val (o.val.length - start.val) ∧
      f.value_end.val = f.name_end.val +
        min l.val[i.val].value.val (o.val.length - f.name_end.val) := by
  unfold fictionet_engine_http2.fields.bounds
  obtain ⟨d1, hd1, hd1v⟩ := usize_sub (Slice.len o) start (by simp; omega)
  have hidx : Slice.index_usize l i = ok l.val[i.val] := by
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec l i (by simpa using hi))
    rw [hx, hxv]
  simp only [hidx, bind_ok, lift, hd1]
  have hn := cast_u32_usize l.val[i.val].name
  have hv := cast_u32_usize l.val[i.val].value
  have hd1v' : d1.val = o.val.length - start.val := by rw [hd1v]; simp
  obtain ⟨ne, hne, hnev⟩ : ∃ ne : Usize,
      (if UScalar.cast .Usize l.val[i.val].name ≤ d1 then start + UScalar.cast .Usize l.val[i.val].name
        else ok (Slice.len o)) = ok ne ∧
      ne.val = start.val + min l.val[i.val].name.val (o.val.length - start.val) := by
    by_cases hc : UScalar.cast .Usize l.val[i.val].name ≤ d1
    · have hcv : (UScalar.cast .Usize l.val[i.val].name).val ≤ d1.val := (UScalar.le_equiv _ _).mp hc
      obtain ⟨s, hs', hsv⟩ := usize_add start (UScalar.cast .Usize l.val[i.val].name)
        (by have := o.property; scalar_tac)
      refine ⟨s, by simp only [hc, ↓reduceIte, hs'], ?_⟩
      rw [hsv]; simp; omega
    · have hcv : ¬ (UScalar.cast .Usize l.val[i.val].name).val ≤ d1.val :=
        fun h => hc ((UScalar.le_equiv _ _).mpr h)
      refine ⟨Slice.len o, by simp only [hc, ↓reduceIte], ?_⟩
      simp; omega
  simp only [hne, bind_ok]
  obtain ⟨d2, hd2, hd2v⟩ := usize_sub (Slice.len o) ne (by simp; omega)
  have hd2v' : d2.val = o.val.length - ne.val := by rw [hd2v]; simp
  simp only [hd2, bind_ok]
  by_cases hc : UScalar.cast .Usize l.val[i.val].value ≤ d2
  · have hcv : (UScalar.cast .Usize l.val[i.val].value).val ≤ d2.val := (UScalar.le_equiv _ _).mp hc
    obtain ⟨s, hs', hsv⟩ := usize_add ne (UScalar.cast .Usize l.val[i.val].value)
      (by have := o.property; scalar_tac)
    simp only [hc, ↓reduceIte, hs', bind_ok]
    refine ⟨_, rfl, rfl, hnev, ?_⟩
    simp only [hsv]; simp; omega
  · have hcv : ¬ (UScalar.cast .Usize l.val[i.val].value).val ≤ d2.val :=
      fun h => hc ((UScalar.le_equiv _ _).mpr h)
    simp only [hc, ↓reduceIte]
    refine ⟨_, rfl, rfl, hnev, ?_⟩
    simp; omega

theorem take_min (l : List α) (n : Nat) : l.take n = l.take (min n l.length) := by
  rcases Nat.le_total n l.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.take_of_length_le h, List.take_of_length_le le_rfl]

/-- One step of `decode`, read at `start`: the field `bounds` cuts, then the
rest from its end. -/
theorem decode_at (o : Slice U8) (start ne ve : Nat) (n v : Nat) (rest : List (Nat × Nat))
    (hne : ne = start + min n (o.val.length - start))
    (hve : ve = ne + min v (o.val.length - ne)) :
    decode ((o.val.map octet).drop start) ((n, v) :: rest) =
      fieldAt o start ne ve :: decode ((o.val.map octet).drop ve) rest := by
  simp only [decode, fieldAt, seg, List.map_take, List.map_drop, List.drop_drop]
  have h1 : (List.drop start (List.map octet o.val)).take n =
      (List.drop start (List.map octet o.val)).take (ne - start) := by
    rw [take_min]; congr 1; simp; omega
  have h2 : (List.drop (start + n) (List.map octet o.val)).take v =
      (List.drop ne (List.map octet o.val)).take (ve - ne) := by
    rcases Nat.le_total n (o.val.length - start) with h | h
    · rw [show start + n = ne by omega, take_min]; congr 1; simp; omega
    · have d1 : List.drop (start + n) (List.map octet o.val) = [] :=
        List.drop_of_length_le (by simp; omega)
      have d2 : List.drop ne (List.map octet o.val) = [] :=
        List.drop_of_length_le (by simp; omega)
      rw [d1, d2]; simp
  have h3 : List.drop (start + n + v) (List.map octet o.val) =
      List.drop ve (List.map octet o.val) := by
    rcases Nat.le_total (start + n + v) o.val.length with h | h
    · rw [show start + n + v = ve by omega]
    · have d1 : List.drop (start + n + v) (List.map octet o.val) = [] :=
        List.drop_of_length_le (by simp; omega)
      have d2 : List.drop ve (List.map octet o.val) = [] :=
        List.drop_of_length_le (by simp; omega)
      rw [d1, d2]
  rw [h1, h2, h3]

theorem all_valid_loop_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths) :
    ∀ (n : Nat) (start i : Usize), l.val.length - i.val ≤ n → start.val ≤ o.val.length →
      fictionet_engine_http2.fields.all_valid_loop o l start i =
        ok ((decode ((o.val.map octet).drop start.val)
          ((l.val.drop i.val).map fun x => (x.name.val, x.value.val))).all
            Http2Spec.Interface.fieldValid) := by
  intro n
  induction n with
  | zero =>
    intro start i hn hs
    rw [fictionet_engine_http2.fields.all_valid_loop]
    have hlt : ¬ i < Slice.len l := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; simp at this; omega
    simp only [hlt, ↓reduceIte, List.drop_of_length_le (show l.val.length ≤ i.val by omega),
      List.map_nil, decode, List.all_nil]
  | succ n ih =>
    intro start i hn hs
    rw [fictionet_engine_http2.fields.all_valid_loop]
    by_cases hlt : i < Slice.len l
    · have hi : i.val < l.val.length := by have := (UScalar.lt_equiv _ _).mp hlt; simpa using this
      obtain ⟨f, hf, hfs, hfn, hfv⟩ := bounds_spec o l start i hs hi
      have h1 : f.start.val ≤ f.name_end.val := by rw [hfn, hfs]; omega
      have h2 : f.name_end.val ≤ f.value_end.val := by rw [hfv]; omega
      have h3 : f.value_end.val ≤ o.val.length := by rw [hfv]; omega
      simp only [hlt, ↓reduceIte, hf, bind_ok, field_valid_spec o f h1 h2 h3]
      rw [List.drop_eq_getElem_cons hi, List.map_cons,
        decode_at o start.val f.name_end.val f.value_end.val _ _ _ hfn hfv, List.all_cons]
      rw [hfs] at h1 ⊢
      by_cases hv : Http2Spec.Interface.fieldValid (fieldAt o start.val f.name_end.val f.value_end.val)
      · obtain ⟨i1, hi1, hi1v⟩ := usize_add i 1#usize (by have := l.property; scalar_tac)
        simp only [hv, ↓reduceIte, hi1, bind_ok, Bool.true_and]
        rw [ih f.value_end i1 (by rw [hi1v]; simp; omega) h3, hi1v]
        simp
      · simp only [Bool.not_eq_true] at hv
        simp [hv]
    · have hge : l.val.length ≤ i.val := by
        have := (UScalar.lt_equiv i (Slice.len l)).not.mp hlt; simp at this; omega
      simp only [hlt, ↓reduceIte, List.drop_of_length_le hge, List.map_nil, decode, List.all_nil]

/-- RFC 9113 section 8.2.1: the first test of the spec's `classify`,
`fs.all fieldValid`, on the field list the octets and lengths stand for. -/
theorem all_valid_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths) :
    fictionet_engine_http2.fields.all_valid o l =
      ok ((fieldsOf o l).all Http2Spec.Interface.fieldValid) := by
  unfold fictionet_engine_http2.fields.all_valid
  rw [all_valid_loop_spec o l _ 0#usize 0#usize le_rfl (by simp)]
  simp [fieldsOf]

/-! ## Names compared with a word -/

/-- The text of each word, as the spec writes the names and values it
compares with. -/
def wordText : fictionet_engine_http2.fields.Word → String
  | .Method => ":method"
  | .Scheme => ":scheme"
  | .Authority => ":authority"
  | .Path => ":path"
  | .Status => ":status"
  | .Te => "te"
  | .Connection => "connection"
  | .ProxyConnection => "proxy-connection"
  | .KeepAlive => "keep-alive"
  | .TransferEncoding => "transfer-encoding"
  | .Upgrade => "upgrade"
  | .ContentLength => "content-length"
  | .Host => "host"
  | .Http => "http"
  | .Https => "https"
  | .Connect => "CONNECT"
  | .Head => "HEAD"
  | .Options => "OPTIONS"
  | .Trailers => "trailers"

/-- `WORDS[a..b]`. -/
def wseg (a b : Nat) : List U8 := (fictionet_engine_http2.fields.WORDS.val.drop a).take (b - a)

/-- Each word's row in `WORDS` holds exactly its text. -/
theorem row_spec (w : fictionet_engine_http2.fields.Word) :
    ∃ at0 len : Usize, fictionet_engine_http2.fields.Word.row w = ok (at0, len) ∧
      at0.val + len.val ≤ 151 ∧
      (wseg at0.val (at0.val + len.val)).map octet = Http2Spec.Interface.ascii (wordText w) := by
  cases w <;> refine ⟨_, _, rfl, by decide, ?_⟩ <;> decide +kernel

theorem words_length : fictionet_engine_http2.fields.WORDS.val.length = 151 := by
  have h := fictionet_engine_http2.fields.WORDS.property
  exact h

theorem windex_ok (i : Usize) (h : i.val < 151) :
    Array.index_usize fictionet_engine_http2.fields.WORDS i =
      ok (fictionet_engine_http2.fields.WORDS.val[i.val]'(by
        rw [words_length]; omega)) := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec fictionet_engine_http2.fields.WORDS i
    (by show i.val < fictionet_engine_http2.fields.WORDS.val.length; rw [words_length]; omega))
  rw [hx, hxv]

theorem wseg_cons (a b : Nat) (h : a < b) (hb : b ≤ 151) :
    wseg a b = (fictionet_engine_http2.fields.WORDS.val[a]'(by
        rw [words_length]; omega)) ::
      wseg (a + 1) b := by
  simp only [wseg]
  rw [List.drop_eq_getElem_cons (by
    rw [words_length]; omega)]
  have : b - a = (b - (a + 1)) + 1 := by omega
  rw [this, List.take_succ_cons]

theorem octet_inj (x y : U8) : (octet x == octet y) = decide (x = y) := by
  rw [Bool.eq_iff_iff]
  simp [← UInt8.toNat_inj, octet_toNat, UScalar.eq_equiv]

theorem is_loop_spec (o : Slice U8) (start at0 len : Usize)
    (ho : start.val + len.val ≤ o.val.length) (hw : at0.val + len.val ≤ 151) :
    ∀ (n : Nat) (k : Usize), len.val - k.val ≤ n → k.val ≤ len.val →
      fictionet_engine_http2.fields.is_loop o start at0 len k =
        ok (((seg o (start.val + k.val) (start.val + len.val)).map octet) ==
          ((wseg (at0.val + k.val) (at0.val + len.val)).map octet)) := by
  intro n
  induction n with
  | zero =>
    intro k hn hk
    rw [fictionet_engine_http2.fields.is_loop]
    have hlt : ¬ k < len := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [hlt, ↓reduceIte, seg_nil o _ _ (by omega : start.val + len.val ≤ start.val + k.val)]
    simp [wseg, show at0.val + len.val - (at0.val + k.val) = 0 by omega]
  | succ n ih =>
    intro k hn hk
    rw [fictionet_engine_http2.fields.is_loop]
    by_cases hlt : k < len
    · have hkv : k.val < len.val := (UScalar.lt_equiv _ _).mp hlt
      obtain ⟨i, hi, hiv⟩ := usize_add start k (by have := o.property; scalar_tac)
      obtain ⟨j, hj, hjv⟩ := usize_add at0 k (by have := len.hBounds; scalar_tac)
      have hiv' : i.val = start.val + k.val := by rw [hiv]
      have hjv' : j.val = at0.val + k.val := by rw [hjv]
      have hwb : at0.val + k.val < fictionet_engine_http2.fields.WORDS.val.length := by
        rw [words_length]; omega
      simp only [hlt, ↓reduceIte, hi, bind_ok, sindex_ok o i (by omega), hj,
        windex_ok j (by omega)]
      rw [seg_cons o _ _ (by omega) ho, wseg_cons _ _ (by omega) hw, List.map_cons, List.map_cons,
        List.cons_beq_cons, octet_inj]
      simp only [hiv', hjv']
      by_cases he : o.val[start.val + k.val] = fictionet_engine_http2.fields.WORDS.val[at0.val + k.val]
      · obtain ⟨k1, hk1, hk1v⟩ := usize_add k 1#usize (by have := len.hBounds; scalar_tac)
        have hk1v' : k1.val = k.val + 1 := by rw [hk1v]; simp
        simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hk1, bind_ok,
          decide_true, Bool.true_and]
        rw [ih k1 (by omega) (by omega), hk1v']
        simp only [Nat.add_assoc]
      · have hne : (o.val[start.val + k.val] != fictionet_engine_http2.fields.WORDS.val[at0.val + k.val]) = true := by
          simpa using he
        simp [hne, he]
    · have : k.val = len.val := by
        have := (UScalar.lt_equiv k len).not.mp hlt; omega
      simp only [hlt, ↓reduceIte, this, seg_nil o _ _ le_rfl]
      simp [wseg]

/-- `is` compares a range with a word exactly (the spec's `==` on names, as
in `values`). -/
theorem is_spec (o : Slice U8) (a b : Usize) (w : fictionet_engine_http2.fields.Word)
    (hab : a.val ≤ b.val) (hb : b.val ≤ o.val.length) :
    fictionet_engine_http2.fields.is o a b w =
      ok ((seg o a.val b.val).map octet == Http2Spec.Interface.ascii (wordText w)) := by
  obtain ⟨at0, len, hrow, hw, htext⟩ := row_spec w
  unfold fictionet_engine_http2.fields.is
  obtain ⟨d, hd, hdv⟩ := usize_sub b a (by omega)
  have hdv' : d.val = b.val - a.val := by rw [hdv]
  simp only [hrow, bind_ok, hd]
  show (if (d != len) = true then ok false else fictionet_engine_http2.fields.is_loop o a at0 len 0#usize) = _
  by_cases hl : d = len
  · have hlv : b.val - a.val = len.val := by rw [← hdv', hl]
    simp only [hl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [is_loop_spec o a at0 len (by omega) hw _ 0#usize le_rfl (by simp)]
    simp only [show (0#usize : Usize).val = 0 from rfl, Nat.add_zero, htext,
      show a.val + len.val = b.val by omega]
  · have hlv : b.val - a.val ≠ len.val := fun h => hl (UScalar.eq_of_val_eq (by rw [hdv', h]))
    have hne : (d != len) = true := by simpa using hl
    simp only [hne, ↓reduceIte, ok.injEq]
    symm
    rw [beq_eq_false_iff_ne]
    intro h
    have := congrArg List.length h
    rw [← htext, List.length_map, List.length_map, seg_length o _ _ hb, wseg,
      List.length_take, List.length_drop] at this
    have hwl := words_length
    simp at hwl this
    omega

/-! ## The values of one name -/

/-- What a `Found` says about a list of values: none, exactly the octets
`o[a..b]`, or at least two. -/
def FoundIs (o : Slice U8) :
    fictionet_engine_http2.fields.Found → List Http2Spec.Interface.Bytes → Prop
  | .Absent, vs => vs = []
  | .One a b, vs => a.val ≤ b.val ∧ b.val ≤ o.val.length ∧ vs = [(seg o a.val b.val).map octet]
  | .Many, vs => 2 ≤ vs.length

theorem values_cons (f : Http2Spec.Interface.Field) (fs : List Http2Spec.Interface.Field)
    (n : String) :
    Http2Spec.Interface.values (f :: fs) n =
      (if f.name == Http2Spec.Interface.ascii n then [f.value] else []) ++
        Http2Spec.Interface.values fs n := by
  simp only [Http2Spec.Interface.values, List.filter_cons]
  split <;> simp

theorem one_loop_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (w : fictionet_engine_http2.fields.Word) :
    ∀ (n : Nat) (found : fictionet_engine_http2.fields.Found) (start i : Usize)
      (vs : List Http2Spec.Interface.Bytes),
      l.val.length - i.val ≤ n → start.val ≤ o.val.length → FoundIs o found vs →
      ∃ r, fictionet_engine_http2.fields.one_loop o l w found start i = ok r ∧
        FoundIs o r (vs ++ Http2Spec.Interface.values
          (decode ((o.val.map octet).drop start.val)
            ((l.val.drop i.val).map fun x => (x.name.val, x.value.val))) (wordText w)) := by
  intro n
  induction n with
  | zero =>
    intro found start i vs hn hs hf
    rw [fictionet_engine_http2.fields.one_loop]
    have hlt : ¬ i < Slice.len l := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; simp at this; omega
    simp only [hlt, ↓reduceIte, List.drop_of_length_le (show l.val.length ≤ i.val by omega),
      List.map_nil, decode]
    exact ⟨found, rfl, by simpa [Http2Spec.Interface.values] using hf⟩
  | succ n ih =>
    intro found start i vs hn hs hf
    rw [fictionet_engine_http2.fields.one_loop]
    by_cases hlt : i < Slice.len l
    · have hi : i.val < l.val.length := by have := (UScalar.lt_equiv _ _).mp hlt; simpa using this
      obtain ⟨f, hf', hfs, hfn, hfv⟩ := bounds_spec o l start i hs hi
      have h1 : f.start.val ≤ f.name_end.val := by rw [hfn, hfs]; omega
      have h2 : f.name_end.val ≤ f.value_end.val := by rw [hfv]; omega
      have h3 : f.value_end.val ≤ o.val.length := by rw [hfv]; omega
      obtain ⟨i1, hi1, hi1v⟩ := usize_add i 1#usize (by have := l.property; scalar_tac)
      simp only [hlt, ↓reduceIte, hf', bind_ok, is_spec o f.start f.name_end w h1 (by omega), hi1]
      rw [List.drop_eq_getElem_cons hi, List.map_cons,
        decode_at o start.val f.name_end.val f.value_end.val _ _ _ hfn hfv, values_cons]
      have hname : (fieldAt o start.val f.name_end.val f.value_end.val).name =
          (seg o f.start.val f.name_end.val).map octet := by rw [hfs]; rfl
      have hvalue : (fieldAt o start.val f.name_end.val f.value_end.val).value =
          (seg o f.name_end.val f.value_end.val).map octet := rfl
      rw [hname, hvalue, ← List.append_assoc]
      have cont : ∀ (found1 : fictionet_engine_http2.fields.Found)
          (vs' : List Http2Spec.Interface.Bytes), FoundIs o found1 vs' →
          ∃ r, fictionet_engine_http2.fields.one_loop o l w found1 f.value_end i1 = ok r ∧
            FoundIs o r (vs' ++
              Http2Spec.Interface.values
                (decode (List.drop f.value_end.val (List.map octet o.val))
                  (List.map (fun x => (x.name.val, x.value.val)) (List.drop (i.val + 1) l.val)))
                (wordText w)) := by
        intro found1 vs' hfi
        have := ih found1 f.value_end i1 _ (by rw [hi1v]; simp; omega) h3 hfi
        rw [hi1v] at this
        simpa using this
      by_cases hb : ((seg o f.start.val f.name_end.val).map octet ==
          Http2Spec.Interface.ascii (wordText w)) = true
      · simp only [hb, ↓reduceIte]
        cases found with
        | Absent =>
          simp only [bind_ok]
          refine cont _ _ ⟨h2, h3, ?_⟩
          simp only [FoundIs] at hf
          simp [hf]
        | One a b =>
          simp only [bind_ok]
          refine cont _ _ ?_
          obtain ⟨_, _, hvs⟩ := hf
          simp [FoundIs, hvs]
        | Many =>
          simp only [bind_ok]
          refine cont _ _ ?_
          simp only [FoundIs] at hf ⊢
          simp; omega
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, bind_ok]
        refine cont found _ ?_
        simpa using hf
    · have hge : l.val.length ≤ i.val := by
        have := (UScalar.lt_equiv i (Slice.len l)).not.mp hlt; simp at this; omega
      simp only [hlt, ↓reduceIte, List.drop_of_length_le hge, List.map_nil, decode]
      exact ⟨found, rfl, by simpa [Http2Spec.Interface.values] using hf⟩

/-- `one` tells the spec's `values` of a word's name apart: none, exactly
one (where its octets are), or more. -/
theorem one_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (w : fictionet_engine_http2.fields.Word) :
    ∃ r, fictionet_engine_http2.fields.one o l w = ok r ∧
      FoundIs o r (Http2Spec.Interface.values (fieldsOf o l) (wordText w)) := by
  unfold fictionet_engine_http2.fields.one
  obtain ⟨r, hr, hri⟩ := one_loop_spec o l w _ .Absent 0#usize 0#usize [] le_rfl (by simp) rfl
  exact ⟨r, hr, by simpa [fieldsOf] using hri⟩

/-- The one value a `Found` names, if it names exactly one. -/
def foundValue (o : Slice U8) : fictionet_engine_http2.fields.Found → Option Http2Spec.Interface.Bytes
  | .One a b => some ((seg o a.val b.val).map octet)
  | _ => none

/-- In the spec's terms: `one` finds exactly one value where the spec's
`one` does, and it is that value. -/
theorem one_some (o : Slice U8) (fs : List Http2Spec.Interface.Field) (n : String)
    (r : fictionet_engine_http2.fields.Found)
    (h : FoundIs o r (Http2Spec.Interface.values fs n)) :
    Http2Spec.Interface.one fs n = foundValue o r := by
  unfold Http2Spec.Interface.one
  cases r with
  | Absent => simp only [FoundIs] at h; rw [h]; rfl
  | One a b => obtain ⟨_, _, h⟩ := h; rw [h]; rfl
  | Many =>
    simp only [FoundIs] at h
    split
    · rename_i v hv; rw [hv] at h; simp at h
    · rfl

/-! ## A response's status -/

theorem scalar_add {ty : UScalarTy} (a b : UScalar ty) (h : a.val + b.val ≤ UScalar.max ty) :
    ∃ c : UScalar ty, a + b = ok c ∧ c.val = a.val + b.val :=
  ok_of_spec (UScalar.add_spec h)

theorem scalar_sub {ty : UScalarTy} (a b : UScalar ty) (h : b.val ≤ a.val) :
    ∃ c : UScalar ty, a - b = ok c ∧ c.val = a.val - b.val := by
  obtain ⟨c, hc, hv⟩ := ok_of_spec (UScalar.sub_spec h)
  exact ⟨c, hc, hv.1⟩

theorem scalar_mul {ty : UScalarTy} (a b : UScalar ty) (h : a.val * b.val ≤ UScalar.max ty) :
    ∃ c : UScalar ty, a * b = ok c ∧ c.val = a.val * b.val :=
  ok_of_spec (UScalar.mul_spec h)

theorem cast_u8_u32 (p : U8) : (UScalar.cast .U32 p).val = p.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq; simp [UScalarTy.numBits]

/-- RFC 9110 section 15 and RFC 9113 section 8.3.2: the status code the
spec's `classify` reads from a `:status` value, or 0 where it makes the
response malformed. Tied to `classify` itself by `classify_response`. -/
def statusOf (s : Http2Spec.Interface.Bytes) : Nat :=
  match Http2Spec.Interface.decimal s with
  | some n => if s.length != 3 || n < 100 || 599 < n || n == 101 then 0 else n
  | none => 0


theorem status_spec (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ o.val.length) :
    ∃ v : U32, fictionet_engine_http2.fields.status o a b = ok v ∧
      v.val = statusOf ((seg o a.val b.val).map octet) := by
  unfold fictionet_engine_http2.fields.status
  obtain ⟨d, hd, hdv⟩ := usize_sub b a hab
  simp only [hd, bind_ok, digits_spec o a b hb]
  by_cases h3 : b.val - a.val = 3
  swap
  · have hne : (d != 3#usize) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h; apply h3; rw [← hdv, h]; rfl
    simp only [hne, Bool.true_or, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    have hl : (seg o a.val b.val).length ≠ 3 := by
      rw [seg_length o _ _ hb]; exact h3
    unfold statusOf
    split
    · simp [hl]
    · rfl
  have hd3 : (d != 3#usize) = false := by
    simp only [bne_eq_false_iff_eq]
    exact UScalar.eq_of_val_eq (by rw [hdv, h3]; rfl)
  simp only [hd3, Bool.false_or]
  have hs : seg o a.val b.val = [o.val[a.val]'(by omega), o.val[a.val + 1]'(by omega),
      o.val[a.val + 2]'(by omega)] := by
    rw [seg_cons o _ _ (by omega) hb, seg_cons o _ _ (by omega) hb, seg_cons o _ _ (by omega) hb,
      seg_nil o _ _ (by omega)]
  by_cases hall : (seg o a.val b.val).all isDigit = true
  swap
  · simp only [Bool.not_eq_true] at hall
    simp only [hall]
    refine ⟨_, rfl, ?_⟩
    unfold statusOf Http2Spec.Interface.decimal
    have : ((seg o a.val b.val).map octet).all (fun c => 48 ≤ c.toNat && c.toNat ≤ 57) = false := by
      rw [List.all_map]
      rw [← hall]; congr 1; funext x; simp [isDigit_octet]
    simp [this]
  simp only [hall]
  rw [hs] at hall
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, isDigit,
    decide_eq_true_eq] at hall
  obtain ⟨⟨d0l, d0h⟩, ⟨d1l, d1h⟩, ⟨d2l, d2h⟩⟩ := hall
  obtain ⟨a1, ha1, ha1v⟩ := usize_add a 1#usize (by have := o.property; scalar_tac)
  have ha1v' : a1.val = a.val + 1 := by rw [ha1v]; simp
  obtain ⟨a2, ha2, ha2v⟩ := usize_add a 2#usize (by have := o.property; scalar_tac)
  have ha2v' : a2.val = a.val + 2 := by rw [ha2v]; simp
  have x1 : o.val[a1.val]'(by omega) = o.val[a.val + 1]'(by omega) := by simp only [ha1v']
  have x2 : o.val[a2.val]'(by omega) = o.val[a.val + 2]'(by omega) := by simp only [ha2v']
  obtain ⟨y0, hy0, hy0v⟩ := scalar_sub (o.val[a.val]'(by omega)) 48#u8 (by simpa using d0l)
  obtain ⟨y1, hy1, hy1v⟩ := scalar_sub (o.val[a1.val]'(by omega)) 48#u8
    (by rw [x1]; simpa using d1l)
  obtain ⟨y2, hy2, hy2v⟩ := scalar_sub (o.val[a2.val]'(by omega)) 48#u8
    (by rw [x2]; simpa using d2l)
  have c0 := cast_u8_u32 y0
  have c1 := cast_u8_u32 y1
  have c2 := cast_u8_u32 y2
  rw [x1] at hy1v
  rw [x2] at hy2v
  simp only [show (48#u8 : U8).val = 48 from rfl] at hy0v hy1v hy2v
  obtain ⟨m0, hm0, hm0v⟩ := scalar_mul (UScalar.cast .U32 y0) 100#u32
    (by rw [c0, hy0v]; simp [U32.max, U32.numBits]; omega)
  obtain ⟨m1, hm1, hm1v⟩ := scalar_mul (UScalar.cast .U32 y1) 10#u32
    (by rw [c1, hy1v]; simp [U32.max, U32.numBits]; omega)
  obtain ⟨s0, hs0, hs0v⟩ := scalar_add m0 m1
    (by rw [hm0v, hm1v, c0, c1, hy0v, hy1v]; simp [U32.max, U32.numBits]; omega)
  obtain ⟨s1, hs1, hs1v⟩ := scalar_add s0 (UScalar.cast .U32 y2)
    (by rw [hs0v, hm0v, hm1v, c0, c1, c2, hy0v, hy1v, hy2v]; simp [U32.max, U32.numBits]; omega)
  have hval : s1.val = (o.val[a.val].val - 48) * 100 + (o.val[a.val + 1].val - 48) * 10 +
      (o.val[a.val + 2].val - 48) := by
    rw [hs1v, hs0v, hm0v, hm1v, c0, c1, c2, hy0v, hy1v, hy2v]; simp
  simp only [sindex_ok o a (by omega), bind_ok, hy0, lift, hm0, ha1, sindex_ok o a1 (by omega),
    hy1, hm1, hs0, ha2, sindex_ok o a2 (by omega), hy2, hs1]
  -- The spec side: three digits, read as one decimal number.
  have hdec : Http2Spec.Interface.decimal ((seg o a.val b.val).map octet) =
      some ((o.val[a.val].val - 48) * 100 + (o.val[a.val + 1].val - 48) * 10 +
        (o.val[a.val + 2].val - 48)) := by
    rw [hs]
    simp only [Http2Spec.Interface.decimal, List.map_cons, List.map_nil, List.isEmpty_cons,
      List.all_cons, List.all_nil, octet_toNat, List.foldl_cons, List.foldl_nil]
    simp only [show 48 ≤ o.val[a.val].val from d0l, show o.val[a.val].val ≤ 57 from d0h,
      show 48 ≤ o.val[a.val + 1].val from d1l, show o.val[a.val + 1].val ≤ 57 from d1h,
      show 48 ≤ o.val[a.val + 2].val from d2l, show o.val[a.val + 2].val ≤ 57 from d2h,
      decide_true, Bool.and_true, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    omega
  have hlen : ((seg o a.val b.val).map octet).length = 3 := by
    rw [List.length_map, seg_length o _ _ hb]; exact h3
  unfold statusOf
  rw [hdec]
  simp only [hlen, bne_self_eq_false, Bool.false_or]
  by_cases hc : (s1.val < 100 ∨ 599 < s1.val) ∨ s1.val = 101
  · have hcr : ((s1 < 100#u32) || (599#u32 < s1)) || (s1 = 101#u32) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.lt_equiv, UScalar.eq_equiv]
      simpa using hc
    simp only [hcr, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rw [hval] at hc
    split
    · rfl
    · rename_i hh
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
      omega
  · have hcr : (((s1 < 100#u32) || (599#u32 < s1)) || (s1 = 101#u32)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, UScalar.lt_equiv,
        UScalar.eq_equiv]
      simp at hc ⊢; omega
    simp only [hcr, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rw [hval] at hc
    split
    · rename_i hh
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
      omega
    · exact hval

/-- The status the spec's response arm of `classify` reads from the
`:status` field, or 0 where that arm returns `.malformed`. -/
def responseStatus (fs : List Http2Spec.Interface.Field) : Nat :=
  match Http2Spec.Interface.one fs ":status" with
  | some s => statusOf s
  | none => 0

/-- `responseStatus` is the spec's own response arm: past the field and
section tests, with the content-length the spec reads, `classify` on a
response site answers malformed exactly where `responseStatus` is 0, and
otherwise that status with the length. -/
theorem classify_response (c : Http2Spec.Connection) (sending : Bool) (id : Nat)
    (promise : Bool) (fs : List Http2Spec.Interface.Field) (length : Option Nat)
    (hv : fs.all Http2Spec.Interface.fieldValid = true)
    (hsite : Http2Spec.Interface.sectionSite c sending id promise = .response)
    (hs : HttpSemantics.sectionValid .http2 .response (fun _ => false) (fun _ => false)
        (fs.map Http2Spec.Interface.semanticField) = true)
    (hl : Http2Spec.Interface.contentLength fs = some length) :
    Http2Spec.Interface.classify c sending id promise fs =
      if responseStatus fs = 0 then .malformed else .response (responseStatus fs) length := by
  have ht : (HttpSemantics.Section.response == HttpSemantics.Section.trailers) = false := by
    decide
  have hr : (HttpSemantics.Section.response == HttpSemantics.Section.request) = false := by
    decide
  unfold Http2Spec.Interface.classify responseStatus
  simp only [hv, hsite, hs, hl, ht, hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run]
  cases hone : Http2Spec.Interface.one fs ":status" with
  | none => rfl
  | some s =>
    simp only [statusOf]
    rcases Option.eq_none_or_eq_some (Http2Spec.Interface.decimal s) with hd | ⟨n, hd⟩
    · simp only [hd]; rfl
    · simp only [hd]
      by_cases hc : ((s.length != 3 || n < 100) || 599 < n) || n == 101
      · simp only [hc, ↓reduceIte]
        rfl
      · simp only [Bool.not_eq_true] at hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not,
          beq_eq_false_iff_ne] at hc
        have hn0 : n ≠ 0 := by omega
        simp only [hn0, ↓reduceIte]
        rfl

/-- The response arm of `fields::classify`, past the section checks: it
answers malformed exactly where the spec's arm does (`responseStatus` is
that arm by `classify_response`), and otherwise the spec's status with the
content-length it was given. -/
theorem response_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (len : fictionet_engine_http2.fields.Declared) :
    ∃ r, fictionet_engine_http2.fields.response o l len = ok r ∧
      if responseStatus (fieldsOf o l) = 0 then r = .Malformed
      else ∃ v : U32, r = .Response v len ∧ v.val = responseStatus (fieldsOf o l) := by
  unfold fictionet_engine_http2.fields.response
  obtain ⟨r, hr, hri⟩ := one_spec o l .Status
  have hone := one_some o (fieldsOf o l) (wordText .Status) r hri
  simp only [wordText] at hone
  simp only [hr, bind_ok, responseStatus, hone]
  cases r with
  | Absent => exact ⟨_, rfl, by simp [foundValue]⟩
  | Many => exact ⟨_, rfl, by simp [foundValue]⟩
  | One a b =>
    obtain ⟨hab, hb, _⟩ := hri
    obtain ⟨v, hv, hvv⟩ := status_spec o a b hab hb
    simp only [hv, bind_ok, foundValue]
    by_cases h0 : v = 0#u32
    · have : statusOf ((seg o a.val b.val).map octet) = 0 := by rw [← hvv, h0]; rfl
      simp only [h0, ↓reduceIte, this]
      exact ⟨_, rfl, rfl⟩
    · have : statusOf ((seg o a.val b.val).map octet) ≠ 0 := by
        rw [← hvv]; intro h; exact h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      simp only [h0, ↓reduceIte, this]
      exact ⟨_, rfl, v, rfl, hvv⟩

#print axioms find_spec
#print axioms all_hex_spec
#print axioms digits_spec
#print axioms tchar_spec
#print axioms lower_token_spec
#print axioms value_octets_spec
#print axioms field_valid_spec
#print axioms all_valid_spec
#print axioms is_spec
#print axioms one_spec
#print axioms one_some
#print axioms status_spec
#print axioms response_spec
#print axioms classify_response

end Http2EngineClassify
