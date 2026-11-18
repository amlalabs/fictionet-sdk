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
`fs.all fieldValid`, as `all_valid_spec` (RFC 9113 section 8.2.1).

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

#print axioms find_spec
#print axioms all_hex_spec
#print axioms digits_spec
#print axioms tchar_spec
#print axioms lower_token_spec
#print axioms value_octets_spec
#print axioms field_valid_spec
#print axioms all_valid_spec

end Http2EngineClassify
