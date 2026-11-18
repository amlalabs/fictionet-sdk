import Http2EngineArena

/-! # What a field list says: the translated `fields::classify`

The engine classifies a field list (engines/http2/src/fields.rs) as the
spec's `Interface.classify` does, with the shared section checks of
`HttpSemantics.sectionValid` for HTTP/2 (RFC 9113 sections 8.1.1, 8.2 and
8.3, RFC 9110 and RFC 3986). This file proves it part by part, from the
octet ranges up.

The field list the translated function reads is `decode octets lengths`:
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

#print axioms find_spec
#print axioms all_hex_spec
#print axioms digits_spec

end Http2EngineClassify
