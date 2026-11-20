import Http2EngineSection

/-! # The URI grammar of a request: lemmas toward `request_pseudo`

The request site of the spec's `classify` checks the request pseudo-header
fields with the shared `HttpSemantics.requestPseudo .http2` (RFC 9113
section 8.3.1), whose values follow the URI grammar of RFC 3986 section 3.
This file proves the engine's parts of that grammar in `fields.rs` against
the shared definitions in `HttpSemantics/Control.lean`, on engine octets
(`seg o a b`):
- octet classes: `allowed_spec` (`classOf`), `hexdig_sem`, `alpha_sem`;
- `uri_chars_spec` (`uriChars`, RFC 3986 sections 2.1 and 3) and
  `all_in_spec`;
- `decimal_below_spec`, `dec_octet_spec` (`decOctet`), `ipv4_spec`
  (`ipv4`), `h16_spec` (`h16`), `ipv6_pieces_spec` (`ipv6Pieces`),
  `ipv6_spec` (`ipv6`), `ipv_future_spec` (`ipvFuture`), `host_spec`
  (`host`) (RFC 3986 section 3.2.2);
- `host_port_spec` (`hostPort`), `authority_spec` (`authority`),
  `connect_authority_spec` (`connectAuthority`, RFC 9110 section 9.3.6),
  `scheme_spec` (`scheme`, RFC 3986 section 3.1), `request_path_spec`
  (`requestPath .http2`) and `http_authority_spec`;
- `request_pseudo_spec`: `request_pseudo` is `requestPseudo .http2 (fun _
  => false)` on the field list (RFC 9113 section 8.3.1), with `token_spec`,
  `authorities_connect_spec` and `authorities_valid_spec`;
- `section_valid_request_spec`: `section_valid` on a request is the shared
  `sectionValid .http2 .request`.

`hmax : o.val.length < Usize.max` appears where the engine adds one to an
index that may be the end of the octets; every Rust slice of octets is at
most `isize::MAX` long. `hroom : 2 * o.val.length + 2 ≤ Usize.max` appears
where the engine adds two IPv6 piece counts; the field octets of one
`sendHeaders` are at most the output budget (2^28).
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineClassify Http2EngineLength Http2EngineSection

namespace Http2EngineUri

/-! ## Octet classes -/

/-- A statement about every engine octet, checked on the 256 values. -/
theorem u8_all (P : U8 → Prop) (h : ∀ n : Fin 256, P ⟨BitVec.ofNat 8 n.val⟩) (x : U8) : P x := by
  have hx := h ⟨x.val, by have := x.hBounds; simpa using this⟩
  have : (⟨BitVec.ofNat 8 x.val⟩ : U8) = x := by
    apply UScalar.eq_of_val_eq
    simp [u8_mk_val]
  rwa [this] at hx

theorem nat_beq (a b : Nat) : (a == b) = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp

theorem alpha_sem (x : U8) : fictionet_engine_http2.fields.alpha x = ok (HttpSemantics.alpha x) := by
  simp [fictionet_engine_http2.fields.alpha, fictionet_engine_http2.fields.upper,
    HttpSemantics.alpha, UScalar.le_equiv]

theorem digit_sem (x : U8) : fictionet_engine_http2.fields.digit x = ok (HttpSemantics.digit x) := by
  rw [digit_spec, digit_isDigit]

theorem hexdig_sem (x : U8) :
    fictionet_engine_http2.fields.hexdig x = ok (HttpSemantics.hexdig x) := by
  simp [fictionet_engine_http2.fields.hexdig, digit_sem, HttpSemantics.hexdig, UScalar.le_equiv]

theorem marks_unreserved : HttpSemantics.ascii "-._~" = [45#u8, 46#u8, 95#u8, 126#u8] := by
  decide +kernel

theorem marks_subdelim :
    HttpSemantics.ascii "!$&'()*+,;=" =
      [33#u8, 36#u8, 38#u8, 39#u8, 40#u8, 41#u8, 42#u8, 43#u8, 44#u8, 59#u8, 61#u8] := by
  decide +kernel

theorem unreserved_sem (x : U8) :
    fictionet_engine_http2.fields.unreserved x = ok (HttpSemantics.unreserved x) := by
  unfold fictionet_engine_http2.fields.unreserved HttpSemantics.unreserved
  rw [marks_unreserved]
  split <;> simp_all [alpha_sem, digit_sem, UScalar.eq_equiv, HttpSemantics.alpha, HttpSemantics.digit]
  all_goals simp only [u8_mk_val, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
  all_goals first | simp | omega

theorem subdelim_sem (x : U8) :
    fictionet_engine_http2.fields.subdelim x = ok (HttpSemantics.subdelim x) := by
  unfold fictionet_engine_http2.fields.subdelim HttpSemantics.subdelim
  rw [marks_subdelim]
  split <;> simp_all [UScalar.eq_equiv]
  all_goals simp only [u8_mk_val, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
  all_goals first | simp | omega

theorem pchar_sem (x : U8) :
    fictionet_engine_http2.fields.pchar x = ok (HttpSemantics.pchar x) := by
  simp [fictionet_engine_http2.fields.pchar, HttpSemantics.pchar, unreserved_sem, subdelim_sem,
    UScalar.eq_equiv, nat_beq]

/-- The octet test each `Class` stands for, written as the shared
definitions write it at their call sites. -/
def classOf : fictionet_engine_http2.fields.Class → U8 → Bool
  | .Name => fun c => HttpSemantics.unreserved c || HttpSemantics.subdelim c
  | .User => fun b => HttpSemantics.unreserved b || HttpSemantics.subdelim b || b.val == 58
  | .Path => fun b => HttpSemantics.pchar b || b.val == 47
  | .Query => fun b => HttpSemantics.pchar b || b.val == 47 || b.val == 63

theorem allowed_spec (c : fictionet_engine_http2.fields.Class) (x : U8) :
    fictionet_engine_http2.fields.allowed c x = ok (classOf c x) := by
  cases c <;>
    simp only [fictionet_engine_http2.fields.allowed, classOf, unreserved_sem, subdelim_sem,
      pchar_sem, bind_ok, ok.injEq] <;>
    simp [UScalar.eq_equiv, nat_beq]

theorem u8_eq_37 (x : U8) : decide (x = 37#u8) = (x.val == 37) := by
  rw [nat_beq]; simp [UScalar.eq_equiv]

/-! ## `uri_chars` and `all_in` -/

theorem uriChars_pct (p : U8 → Bool) (b a c : U8) (tail : List U8) (h : b.val = 37) :
    HttpSemantics.uriChars p (b :: a :: c :: tail) =
      (HttpSemantics.hexdig a && HttpSemantics.hexdig c && HttpSemantics.uriChars p tail) := by
  simp [HttpSemantics.uriChars, h]

theorem uriChars_short (p : U8 → Bool) (b : U8) (r : List U8) (h : b.val = 37)
    (hr : r.length < 2) : HttpSemantics.uriChars p (b :: r) = false := by
  rcases r with _ | ⟨a, _ | ⟨c, t⟩⟩
  · simp [HttpSemantics.uriChars, h]
  · simp [HttpSemantics.uriChars, h]
  · simp at hr

theorem uriChars_other (p : U8 → Bool) (b : U8) (r : List U8) (h : b.val ≠ 37) :
    HttpSemantics.uriChars p (b :: r) = (p b && HttpSemantics.uriChars p r) := by
  rcases r with _ | ⟨a, _ | ⟨c, t⟩⟩ <;> simp [HttpSemantics.uriChars, h]

theorem uri_chars_loop_spec (o : Slice U8) (e : Usize) (c : fictionet_engine_http2.fields.Class)
    (he : e.val ≤ o.val.length) :
    ∀ (n : Nat) (at0 : Usize), e.val - at0.val ≤ n → at0.val ≤ e.val →
      fictionet_engine_http2.fields.uri_chars_loop o e c at0 =
        ok (HttpSemantics.uriChars (classOf c) (seg o at0.val e.val)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro at0 hn hae
    rw [fictionet_engine_http2.fields.uri_chars_loop]
    by_cases hlt : at0 < e
    · have hltv : at0.val < e.val := (UScalar.lt_equiv _ _).mp hlt
      simp only [hlt, ↓reduceIte, sindex_ok o at0 (by omega), bind_ok]
      rw [seg_cons o _ _ hltv he]
      by_cases h37 : o.val[at0.val]'(by omega) = 37#u8
      · have hv : (o.val[at0.val]'(by omega)).val = 37 := by rw [h37]; rfl
        obtain ⟨i, hi, hiv⟩ := usize_sub e at0 (by omega)
        by_cases h3 : i < 3#usize
        · have h3v : e.val - at0.val < 3 := by
            have := (UScalar.lt_equiv _ _).mp h3; rw [hiv] at this; simpa using this
          rw [uriChars_short _ _ _ hv (by rw [seg_length o _ _ he]; omega)]
          simp only [h37, ↓reduceIte, hi, bind_ok, h3]
        · have h3v : 3 ≤ e.val - at0.val := by
            have := (UScalar.lt_equiv i 3#usize).not.mp h3; rw [hiv] at this; simpa using this
          rw [seg_cons o (at0.val + 1) e.val (by omega) he,
            seg_cons o (at0.val + 1 + 1) e.val (by omega) he, uriChars_pct _ _ _ _ _ hv]
          obtain ⟨i1, hi1, hi1v⟩ := usize_add at0 1#usize (by have := e.hBounds; scalar_tac)
          obtain ⟨i3, hi3, hi3v⟩ := usize_add at0 2#usize (by have := e.hBounds; scalar_tac)
          have hi1v' : i1.val = at0.val + 1 := by rw [hi1v]; simp
          have hi3v' : i3.val = at0.val + 2 := by rw [hi3v]; simp
          have x1 : o.val[i1.val]'(by omega) = o.val[at0.val + 1]'(by omega) := by
            simp only [hi1v']
          have x3 : o.val[i3.val]'(by omega) = o.val[at0.val + 1 + 1]'(by omega) := by
            simp only [hi3v']
          simp only [h37, ↓reduceIte, hi, bind_ok, h3, hi1,
            sindex_ok o i1 (by omega), hexdig_sem, hi3, sindex_ok o i3 (by omega), x1, x3]
          by_cases hh : (HttpSemantics.hexdig (o.val[at0.val + 1]'(by omega)) &&
              HttpSemantics.hexdig (o.val[at0.val + 1 + 1]'(by omega))) = true
          · obtain ⟨a3, ha3, ha3v⟩ := usize_add at0 3#usize (by have := e.hBounds; scalar_tac)
            have ha3v' : a3.val = at0.val + 3 := by rw [ha3v]; simp
            simp only [hh, ↓reduceIte, ha3, bind_ok]
            rw [ih (e.val - a3.val) (by omega) a3 le_rfl (by omega), ha3v']
            simp
          · simp only [Bool.not_eq_true] at hh
            simp only [hh, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      · have hv : (o.val[at0.val]'(by omega)).val ≠ 37 := by
          intro h; exact h37 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        rw [uriChars_other _ _ _ hv]
        simp only [h37, ↓reduceIte, allowed_spec, bind_ok]
        by_cases ha : classOf c (o.val[at0.val]'(by omega)) = true
        · obtain ⟨a1, ha1, ha1v⟩ := usize_add at0 1#usize (by have := e.hBounds; scalar_tac)
          have ha1v' : a1.val = at0.val + 1 := by rw [ha1v]; simp
          simp only [ha, ↓reduceIte, ha1, bind_ok, Bool.true_and]
          rw [ih (e.val - a1.val) (by omega) a1 le_rfl (by omega), ha1v']
        · simp only [Bool.not_eq_true] at ha
          simp [ha]
    · have hge : e.val ≤ at0.val := by have := (UScalar.lt_equiv at0 e).not.mp hlt; omega
      simp only [hlt, ↓reduceIte]
      rw [seg_nil o _ _ hge]
      rfl

/-- RFC 3986 sections 2.1 and 3: `uri_chars` is the shared `uriChars` of
the class. -/
theorem uri_chars_spec (o : Slice U8) (a b : Usize) (c : fictionet_engine_http2.fields.Class)
    (hab : a.val ≤ b.val) (hb : b.val ≤ o.val.length) :
    fictionet_engine_http2.fields.uri_chars o a b c =
      ok (HttpSemantics.uriChars (classOf c) (seg o a.val b.val)) := by
  unfold fictionet_engine_http2.fields.uri_chars
  exact uri_chars_loop_spec o b c hb _ a le_rfl hab

theorem all_in_spec (o : Slice U8) (a b : Usize) (c : fictionet_engine_http2.fields.Class)
    (hb : b.val ≤ o.val.length) :
    fictionet_engine_http2.fields.all_in o a b c = ok ((seg o a.val b.val).all (classOf c)) := by
  unfold fictionet_engine_http2.fields.all_in
  exact all_loop_spec o b _ (classOf c) (allowed_spec c) _ hb
    (fun at0 => by rw [fictionet_engine_http2.fields.all_in_loop]) _ a le_rfl

/-! ## Decimal numbers below a limit -/

theorem decimal_below_loop_spec (o : Slice U8) (e : Usize) (limit : U64)
    (he : e.val ≤ o.val.length) (hl : 10 ≤ limit.val) :
    ∀ (n : Nat) (value : U64) (at0 : Usize), e.val - at0.val ≤ n → at0.val ≤ e.val →
      value.val < limit.val → (seg o at0.val e.val).all isDigit = true →
      ∃ r, fictionet_engine_http2.fields.decimal_below_loop o e limit value at0 = ok r ∧
        r.isSome = decide (num value.val (seg o at0.val e.val) < limit.val) ∧
        ∀ v, r = some v → v.val = num value.val (seg o at0.val e.val) := by
  intro n
  induction n with
  | zero =>
    intro value at0 hn hae hv _
    rw [fictionet_engine_http2.fields.decimal_below_loop]
    have hlt : ¬ at0 < e := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [hlt, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rw [seg_nil o _ _ (by omega), num_nil]
    simp [hv]
  | succ n ih =>
    intro value at0 hn hae hv hd
    rw [fictionet_engine_http2.fields.decimal_below_loop]
    by_cases hlt : at0 < e
    · have hltv : at0.val < e.val := (UScalar.lt_equiv _ _).mp hlt
      rw [seg_cons o _ _ hltv he, List.all_cons, Bool.and_eq_true] at hd
      have hx := digit_of _ hd.1
      obtain ⟨i1, hi1, hi1v⟩ := scalar_sub (o.val[at0.val]'(by omega)) 48#u8 (by simpa using hx.1)
      have hc := cast_u8_u64 i1
      simp only [show (48#u8 : U8).val = 48 from rfl] at hi1v
      obtain ⟨i2, hi2, hi2v⟩ := scalar_sub limit (UScalar.cast .U64 i1)
        (by rw [hc, hi1v]; omega)
      rw [hc, hi1v] at hi2v
      obtain ⟨i3, hi3, hi3v⟩ := UScalar.div_spec i2 (y := 10#u64) (by simp)
      simp only [show (10#u64 : U64).val = 10 from rfl] at hi3v
      simp only [hlt, ↓reduceIte, sindex_ok o at0 (by omega), bind_ok, hi1, lift, hi2, hi3]
      rw [seg_cons o _ _ hltv he, num_cons]
      have hge := num_ge_acc _ hd.2 (value.val * 10 + (o.val[at0.val]'(by omega)).val - 48)
      by_cases hover : value > i3
      · have hov : i3.val < value.val := (UScalar.lt_equiv _ _).mp hover
        simp only [hover, ↓reduceIte]
        refine ⟨_, rfl, ?_, by simp⟩
        rw [hi3v, hi2v] at hov
        rw [Option.isSome_none, eq_comm, decide_eq_false_iff_not, Nat.not_lt]
        omega
      · have hov : value.val ≤ i3.val := by
          have := (UScalar.lt_equiv i3 value).not.mp hover; omega
        rw [hi3v, hi2v] at hov
        simp only [hover, ↓reduceIte]
        have hlm : limit.val ≤ 18446744073709551615 := by scalar_tac
        have hd9 : (o.val[at0.val]'(by omega)).val - 48 ≤ 9 := by omega
        have hg : limit.val - ((o.val[at0.val]'(by omega)).val - 48) + ((o.val[at0.val]'(by omega)).val - 48) = limit.val := Nat.sub_add_cancel (by omega)
        have hq := Nat.mul_div_le (limit.val - ((o.val[at0.val]'(by omega)).val - 48)) 10
        obtain ⟨i4, hi4, hi4v⟩ := scalar_mul value 10#u64
          (by simp only [show (10#u64 : U64).val = 10 from rfl, UScalar.max_UScalarTy_U64_eq,
            U64.max_eq]; omega)
        simp only [show (10#u64 : U64).val = 10 from rfl] at hi4v
        obtain ⟨v1, hv1, hv1v⟩ := scalar_add i4 (UScalar.cast .U64 i1)
          (by rw [hi4v, hc, hi1v]; simp only [UScalar.max_UScalarTy_U64_eq, U64.max_eq]
              omega)
        rw [hi4v, hc, hi1v] at hv1v
        simp only [hi4, bind_ok, hv1]
        by_cases hlim : v1 >= limit
        · have hlimv : limit.val ≤ v1.val := (UScalar.le_equiv _ _).mp hlim
          simp only [hlim, ↓reduceIte]
          refine ⟨_, rfl, ?_, by simp⟩
          rw [Option.isSome_none, eq_comm, decide_eq_false_iff_not, Nat.not_lt]
          omega
        · have hlimv : v1.val < limit.val := by
            have := (UScalar.le_equiv limit v1).not.mp hlim; omega
          obtain ⟨a1, ha1, ha1v⟩ := usize_add at0 1#usize (by have := e.hBounds; scalar_tac)
          have ha1v' : a1.val = at0.val + 1 := by rw [ha1v]; simp
          simp only [hlim, ↓reduceIte, ha1, bind_ok]
          obtain ⟨r, hr, hri, hrv⟩ := ih v1 a1 (by omega) (by omega) hlimv
            (by rw [ha1v']; exact hd.2)
          have : value.val * 10 + (o.val[at0.val].val - 48) =
              value.val * 10 + o.val[at0.val].val - 48 := by omega
          refine ⟨r, hr, ?_, ?_⟩
          · rw [hri, hv1v, ha1v', this]
          · intro v hv'
            rw [hrv v hv', hv1v, ha1v', this]
    · have hge : at0.val = e.val := by have := (UScalar.lt_equiv at0 e).not.mp hlt; omega
      simp only [hlt, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      rw [seg_nil o _ _ (by omega), num_nil]
      simp [hv]

/-- `decimal_below` on a digit range: a number exactly when the number
`decimal` reads is below `limit`. -/
theorem decimal_below_spec (o : Slice U8) (a b : Usize) (limit : U64) (hab : a.val ≤ b.val)
    (hb : b.val ≤ o.val.length) (hl : 10 ≤ limit.val)
    (hd : (seg o a.val b.val).all isDigit = true) :
    ∃ r, fictionet_engine_http2.fields.decimal_below o a b limit = ok r ∧
      r.isSome = decide (num 0 (seg o a.val b.val) < limit.val) := by
  unfold fictionet_engine_http2.fields.decimal_below
  obtain ⟨r, hr, hri, _⟩ :=
    decimal_below_loop_spec o b limit hb hl _ 0#u64 a le_rfl hab (by simp; omega) hd
  exact ⟨r, hr, hri⟩

/-- `decimal_below` on a digit range returns the number `num` reads. -/
theorem decimal_below_val (o : Slice U8) (a b : Usize) (limit : U64) (hab : a.val ≤ b.val)
    (hb : b.val ≤ o.val.length) (hl : 10 ≤ limit.val)
    (hd : (seg o a.val b.val).all isDigit = true) :
    ∃ r, fictionet_engine_http2.fields.decimal_below o a b limit = ok r ∧
      r.isSome = decide (num 0 (seg o a.val b.val) < limit.val) ∧
      ∀ v, r = some v → v.val = num 0 (seg o a.val b.val) := by
  unfold fictionet_engine_http2.fields.decimal_below
  exact decimal_below_loop_spec o b limit hb hl _ 0#u64 a le_rfl hab (by simp; omega) hd

/-! ## Splitting a range at a separator -/

/-- `splitOn` of a range whose first separator is at `r` (RFC 3986's
"." and ":" splits). -/
theorem split_seg (o : Slice U8) (a r e : Nat) (sep : U8) (he : e ≤ o.val.length)
    (hf : FindsAt o a e sep r) :
    (seg o a e).splitOn sep =
      if r < e then seg o a r :: (seg o (r + 1) e).splitOn sep else [seg o a e] := by
  have hf' := hf
  obtain ⟨har, hre, _, hsep⟩ := hf
  have hno : ∀ x ∈ seg o a r, (x == sep) = false := seg_no_sep o _ _ _ _ hf' he
  rw [List.splitOn_eq_splitOnP]
  by_cases hlt : r < e
  · rw [seg_split o a r e har (by omega), seg_cons o r e hlt he,
      List.splitOnP_append_cons_of_forall_mem hno (o.val[r]'(by omega))
        (by rw [hsep hlt (by omega)]; simp)]
    simp only [hlt, ↓reduceIte, List.splitOn_eq_splitOnP]
  · have hre' : r = e := by omega
    subst hre'
    rw [List.splitOnP_eq_singleton hno]
    simp

/-- `splitFirst` of a range whose first separator is at `r`. -/
theorem splitFirst_seg (o : Slice U8) (sep : U8) (e : Nat) (he : e ≤ o.val.length) :
    ∀ (n a r : Nat), e - a ≤ n → FindsAt o a e sep r →
      HttpSemantics.splitFirst sep (seg o a e) =
        (seg o a r, if r < e then some (seg o (r + 1) e) else none) := by
  intro n
  induction n with
  | zero =>
    intro a r hn hf
    obtain ⟨har, hre, _, _⟩ := hf
    have : a = e ∧ r = e := by omega
    obtain ⟨rfl, rfl⟩ := this
    rw [seg_nil o _ _ le_rfl]
    simp [HttpSemantics.splitFirst]
  | succ n ih =>
    intro a r hn hf
    have hf' := hf
    obtain ⟨har, hre, hne, hsep⟩ := hf
    by_cases hae : a < e
    · rw [seg_cons o a e hae he, HttpSemantics.splitFirst]
      by_cases har' : a = r
      · subst har'
        have hs := hsep hae (by omega)
        simp only [hs, beq_self_eq_true, ↓reduceIte, hae, seg_nil o a a le_rfl]
      · have hns : o.val[a]'(by omega) ≠ sep := hne a (by omega) le_rfl (by omega)
        have hb : (o.val[a]'(by omega) == sep) = false := by simpa using hns
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rw [ih (a + 1) r (by omega) ⟨by omega, hre, fun k hk h1 h2 => hne k hk (by omega) h2, hsep⟩,
          seg_cons o a r (by omega) (by omega)]
    · have : a = e ∧ r = e := by omega
      obtain ⟨rfl, rfl⟩ := this
      rw [seg_nil o _ _ le_rfl]
      simp [HttpSemantics.splitFirst]

/-! ## dec-octet, IPv4address and h16 (RFC 3986 section 3.2.2) -/

theorem byte46 : Wire.byte 46 = 46#u8 := rfl
theorem byte48 : Wire.byte 48 = 48#u8 := rfl
theorem byte58 : Wire.byte 58 = 58#u8 := rfl

theorem hexdig_isHex (x : U8) : HttpSemantics.hexdig x = isHex x := by
  have h := hexdig_sem x
  rw [hexdig_spec] at h
  simp only [ok.injEq] at h
  exact h.symm

/-- The shared `decimal` of a digit range is `num`. -/
theorem sem_decimal_seg (l : List U8) :
    HttpSemantics.decimal l = if l.isEmpty || !l.all isDigit then none else some (num 0 l) := by
  rw [sem_decimal, decimal_octets]

/-- `decOctet` as the tests the engine makes, in its order. -/
theorem decOctet_eq (l : List U8) :
    HttpSemantics.decOctet l =
      (decide (1 ≤ l.length) && decide (l.length ≤ 3) &&
        (l.length == 1 || l.head? != some 48#u8) && l.all isDigit && decide (num 0 l < 256)) := by
  unfold HttpSemantics.decOctet
  rw [sem_decimal_seg, byte48]
  by_cases hd : l.all isDigit = true
  · by_cases he : l.isEmpty = true
    · simp [List.isEmpty_iff.mp he]
    · simp only [Bool.not_eq_true] at he
      have hlt : decide (num 0 l ≤ 255) = decide (num 0 l < 256) := by
        simp only [decide_eq_decide]; omega
      simp [he, hd, hlt]
  · simp only [Bool.not_eq_true] at hd
    simp [hd]

theorem and_false_of (p q : Prop) [Decidable p] [Decidable q] (h : ¬(p ∧ q)) :
    (decide p && decide q) = false := by
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto

theorem dec_octet_spec (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ o.val.length) :
    fictionet_engine_http2.fields.dec_octet o a b = ok (HttpSemantics.decOctet (seg o a.val b.val)) := by
  rw [decOctet_eq, seg_length o _ _ hb]
  unfold fictionet_engine_http2.fields.dec_octet
  obtain ⟨len, hl, hlv⟩ := usize_sub b a hab
  simp only [hl, bind_ok]
  by_cases hbad : len = 0#usize ∨ 3#usize < len
  · have hc : (decide (len = 0#usize) || decide (3#usize < len)) = true := by
      rcases hbad with h | h <;> simp [h]
    simp only [hc, ↓reduceIte]
    have hn : ¬ (1 ≤ b.val - a.val ∧ b.val - a.val ≤ 3) := by
      rcases hbad with h | h
      · have := congrArg UScalar.val h; simp at this; omega
      · have := (UScalar.lt_equiv _ _).mp h; simp at this; omega
    rw [and_false_of _ _ hn]
    simp
  · have hc : (decide (len = 0#usize) || decide (3#usize < len)) = false := by
      simp only [not_or] at hbad; simp [hbad.1, hbad.2]
    have hlen : 1 ≤ b.val - a.val ∧ b.val - a.val ≤ 3 := by
      simp only [not_or] at hbad
      have h1 : len.val ≠ 0 := fun h => hbad.1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      have h2 := (UScalar.lt_equiv 3#usize len).not.mp hbad.2
      simp at h2; omega
    have hhead : (seg o a.val b.val).head? = some (o.val[a.val]'(by omega)) := by
      rw [seg_cons o a.val b.val (by omega) hb]; rfl
    simp only [hc, Bool.false_eq_true, ↓reduceIte, sindex_ok o a (by omega), bind_ok, hhead,
      decide_eq_true hlen.1, decide_eq_true hlen.2, Bool.true_and]
    have hlen1 : (decide (1#usize < len)) = decide (1 < b.val - a.val) := by
      simp [UScalar.lt_equiv, hlv]
    by_cases hz : 1 < b.val - a.val ∧ o.val[a.val]'(by omega) = 48#u8
    · have hc2 : (decide (1#usize < len) && decide (o.val[a.val]'(by omega) = 48#u8)) = true := by
        rw [hlen1]; simp [hz.1, hz.2]
      have hf : ((b.val - a.val == 1) || some (o.val[a.val]'(by omega)) != some 48#u8) = false := by
        rw [hz.2]; simp; omega
      simp only [hc2, ↓reduceIte, hf, Bool.false_and]
    · have hc2 : (decide (1#usize < len) && decide (o.val[a.val]'(by omega) = 48#u8)) = false := by
        rw [hlen1]; exact and_false_of _ _ hz
      have hf : ((b.val - a.val == 1) || some (o.val[a.val]'(by omega)) != some 48#u8) = true := by
        by_cases h1 : b.val - a.val = 1
        · simp [h1]
        · have : o.val[a.val]'(by omega) ≠ 48#u8 := fun h => hz ⟨by omega, h⟩
          simp [this]
      simp only [hc2, Bool.false_eq_true, ↓reduceIte, hf, Bool.true_and, digits_spec o a b hb,
        bind_ok]
      by_cases hd : (seg o a.val b.val).all isDigit = true
      · obtain ⟨r, hr, hri⟩ := decimal_below_spec o a b 256#u64 hab hb (by simp) hd
        simp only [hd, ↓reduceIte, hr, bind_ok, Bool.true_and]
        rw [show (256#u64 : U64).val = 256 from rfl] at hri
        cases r with
        | none => simp only [Option.isSome_none] at hri; rw [← hri]
        | some v => simp only [Option.isSome_some] at hri; rw [← hri]
      · simp only [Bool.not_eq_true] at hd
        simp [hd]

theorem h16_spec (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ o.val.length) :
    fictionet_engine_http2.fields.h16 o a b = ok (HttpSemantics.h16 (seg o a.val b.val)) := by
  unfold fictionet_engine_http2.fields.h16 HttpSemantics.h16
  obtain ⟨len, hl, hlv⟩ := usize_sub b a hab
  have hall : (seg o a.val b.val).all HttpSemantics.hexdig = (seg o a.val b.val).all isHex := by
    exact congrArg _ (funext hexdig_isHex)
  rw [hall, seg_length o _ _ hb]
  simp only [hl, bind_ok]
  by_cases hbad : len = 0#usize ∨ 4#usize < len
  · have hc : (decide (len = 0#usize) || decide (4#usize < len)) = true := by
      rcases hbad with h | h <;> simp [h]
    have hn : ¬ (1 ≤ b.val - a.val ∧ b.val - a.val ≤ 4) := by
      rcases hbad with h | h
      · have := congrArg UScalar.val h; simp at this; omega
      · have := (UScalar.lt_equiv _ _).mp h; simp at this; omega
    simp only [hc, ↓reduceIte]
    rw [and_false_of _ _ hn]
    simp
  · have hc : (decide (len = 0#usize) || decide (4#usize < len)) = false := by
      simp only [not_or] at hbad; simp [hbad.1, hbad.2]
    have hlen : 1 ≤ b.val - a.val ∧ b.val - a.val ≤ 4 := by
      simp only [not_or] at hbad
      have h1 : len.val ≠ 0 := fun h => hbad.1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      have h2 := (UScalar.lt_equiv 4#usize len).not.mp hbad.2
      simp at h2; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte, all_hex_spec o a b hb,
      decide_eq_true hlen.1, decide_eq_true hlen.2, Bool.true_and]

theorem i32_add_one (p : I32) (h : p.val < 4) (h0 : 0 ≤ p.val) :
    ∃ q : I32, p + 1#i32 = ok q ∧ q.val = p.val + 1 := by
  obtain ⟨q, hq, hqv⟩ := ok_of_spec (IScalar.add_spec (x := p) (y := 1#i32)
    (by simp; scalar_tac) (by simp; scalar_tac))
  exact ⟨q, hq, by rw [hqv]; simp⟩

/-- What `ipv4_loop` decides from `at` with `k` parts already read. -/
def ipv4From (l : List U8) (k : Nat) : Bool :=
  (l.splitOn 46#u8).length + k == 4 && (l.splitOn 46#u8).all HttpSemantics.decOctet

theorem ipv4_loop_spec (o : Slice U8) (e : Usize) (he : e.val ≤ o.val.length) :
    ∀ (n : Nat) (parts : I32) (at0 : Usize), e.val - at0.val ≤ n → at0.val ≤ e.val →
      0 ≤ parts.val → parts.val < 4 →
      fictionet_engine_http2.fields.ipv4_loop o e parts at0 =
        ok (ipv4From (seg o at0.val e.val) parts.val.toNat) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro parts at0 hn hae hp0 hp4
    rw [fictionet_engine_http2.fields.ipv4_loop]
    have hle : at0 ≤ e := (UScalar.le_equiv _ _).mpr hae
    obtain ⟨r, hr, hfr⟩ := find_spec o at0 e 46#u8 hae he
    have hfr' := hfr
    obtain ⟨har, hre, _, _⟩ := hfr
    simp only [hle, ↓reduceIte, hr, bind_ok, dec_octet_spec o at0 r har (by omega)]
    unfold ipv4From
    rw [split_seg o at0.val r.val e.val 46#u8 he hfr']
    by_cases hd : HttpSemantics.decOctet (seg o at0.val r.val) = true
    · obtain ⟨p1, hp1, hp1v⟩ := i32_add_one parts hp4 hp0
      simp only [hd, ↓reduceIte, hp1, bind_ok]
      by_cases hre' : r = e
      · have hrv : r.val = e.val := by rw [hre']
        have hnl : ¬ r.val < e.val := by omega
        simp only [eq_true hre', ↓reduceIte]
        simp only [↓reduceIte, hnl, List.length_singleton, List.all_cons, List.all_nil,
          Bool.and_true]
        rw [← hrv, hd, Bool.and_true]
        congr 1
        rw [nat_beq, decide_eq_decide]
        constructor
        · intro h; have := congrArg IScalar.val h; simp at this; omega
        · intro h; apply IScalar.eq_of_val_eq; simp; omega
      · have hrlt : r.val < e.val := by
          have : r.val ≠ e.val := fun h => hre' (UScalar.eq_of_val_eq h)
          omega
        simp only [hre', ↓reduceIte, hrlt, List.length_cons, List.all_cons, hd, Bool.true_and]
        have hne := List.splitOn_ne_nil 46#u8 (seg o (r.val + 1) e.val)
        have hpos : 1 ≤ ((seg o (r.val + 1) e.val).splitOn 46#u8).length := by
          rcases h : (seg o (r.val + 1) e.val).splitOn 46#u8 with _ | ⟨x, xs⟩
          · exact absurd h hne
          · simp
        by_cases h4 : p1 = 4#i32
        · have h4v : p1.val = 4 := by rw [h4]; rfl
          simp only [h4, ↓reduceIte]
          have : ((seg o (r.val + 1) e.val).splitOn 46#u8).length + 1 + parts.val.toNat ≠ 4 := by
            omega
          simp [this]
        · have h4v : p1.val ≠ 4 := fun h => h4 (IScalar.eq_of_val_eq (by rw [h]; rfl))
          obtain ⟨a1, ha1, ha1v⟩ := usize_add r 1#usize (by
            have : r.val < Usize.max := by have := e.hBounds; scalar_tac
            scalar_tac)
          have ha1v' : a1.val = r.val + 1 := by rw [ha1v]; simp
          simp only [h4, ↓reduceIte, ha1, bind_ok]
          rw [ih (e.val - a1.val) (by omega) p1 a1 le_rfl (by omega) (by omega) (by omega), ha1v']
          unfold ipv4From
          have hk : p1.val.toNat = parts.val.toNat + 1 := by rw [hp1v]; omega
          rw [hk, Nat.add_assoc, Nat.add_comm 1]
    · simp only [Bool.not_eq_true] at hd
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : r.val < e.val
      · simp [hlt, hd]
      · have hre2 : r.val = e.val := by omega
        rw [← hre2]
        simp [hd]

/-- RFC 3986 section 3.2.2: `ipv4` is the shared `ipv4`. -/
theorem ipv4_spec (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ o.val.length) :
    fictionet_engine_http2.fields.ipv4 o a b = ok (HttpSemantics.ipv4 (seg o a.val b.val)) := by
  unfold fictionet_engine_http2.fields.ipv4
  rw [ipv4_loop_spec o b hb _ 0#i32 a le_rfl hab (by simp) (by simp)]
  simp [ipv4From, HttpSemantics.ipv4, byte46]

/-! ## IPv6address (RFC 3986 section 3.2.2) -/

/-- An h16 holds no "." (HEXDIG only), so it is never an IPv4address. -/
theorem h16_not_ipv4 (s : List U8) (h : HttpSemantics.h16 s = true) : HttpSemantics.ipv4 s = false := by
  unfold HttpSemantics.h16 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hno : ∀ x ∈ s, (x == Wire.byte 46) = false := by
    intro x hx
    have := List.all_eq_true.mp h.2 x hx
    rw [byte46]
    simp only [beq_eq_false_iff_ne]
    intro hx46; rw [hx46] at this; revert this; decide
  unfold HttpSemantics.ipv4
  rw [List.splitOn_eq_splitOnP, List.splitOnP_eq_singleton hno]
  simp

/-- The pieces of `ipv6Pieces` past its empty test, on the list of parts
split at ":". -/
def piecesOf (parts : List (List U8)) (last : Bool) : Option Nat :=
  match parts.getLast? with
  | none => none
  | some p => if last && HttpSemantics.ipv4 p && parts.dropLast.all HttpSemantics.h16 then
      some (parts.length + 1)
    else if parts.all HttpSemantics.h16 then some parts.length else none

theorem ipv6Pieces_eq (l : List U8) (last : Bool) :
    HttpSemantics.ipv6Pieces l last = if l.isEmpty then some 0 else piecesOf (l.splitOn 58#u8) last := by
  rfl

theorem piecesOf_cons (x : List U8) (P : List (List U8)) (hP : P ≠ []) (last : Bool) :
    piecesOf (x :: P) last =
      if HttpSemantics.h16 x then (piecesOf P last).map (· + 1) else none := by
  rcases P with _ | ⟨y, P'⟩
  · exact absurd rfl hP
  unfold piecesOf
  rw [List.getLast?_cons_cons, List.dropLast_cons_cons]
  rcases hl : (y :: P').getLast? with _ | p
  · simp at hl
  · by_cases hx : HttpSemantics.h16 x = true
    · simp only [hx, ↓reduceIte]
      split_ifs <;> simp_all
    · simp only [Bool.not_eq_true] at hx
      simp [hx]

theorem piecesOf_single (s : List U8) (last : Bool) :
    piecesOf [s] last =
      if HttpSemantics.h16 s then some 1 else if last && HttpSemantics.ipv4 s then some 2 else none := by
  unfold piecesOf
  by_cases hh : HttpSemantics.h16 s = true
  · simp [hh, h16_not_ipv4 s hh]
  · simp only [Bool.not_eq_true] at hh
    simp [hh]

theorem ipv6_pieces_loop_spec (o : Slice U8) (e : Usize) (last : Bool) (he : e.val ≤ o.val.length)
    (hmax : o.val.length < Usize.max) :
    ∀ (n : Nat) (count at0 : Usize), e.val - at0.val ≤ n → at0.val ≤ e.val → count.val ≤ at0.val →
      ∃ r, fictionet_engine_http2.fields.ipv6_pieces_loop o e last count at0 = ok r ∧
        r.map (·.val) = (piecesOf ((seg o at0.val e.val).splitOn 58#u8) last).map (· + count.val) ∧
        ∀ k, r = some k → k.val ≤ e.val + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro count at0 hn hae hc
    rw [fictionet_engine_http2.fields.ipv6_pieces_loop]
    have hle : at0 ≤ e := (UScalar.le_equiv _ _).mpr hae
    obtain ⟨r, hr, hfr⟩ := find_spec o at0 e 58#u8 hae he
    have hfr' := hfr
    obtain ⟨har, hre, _, _⟩ := hfr
    simp only [hle, ↓reduceIte, hr, bind_ok, h16_spec o at0 r har (by omega)]
    rw [split_seg o at0.val r.val e.val 58#u8 he hfr']
    by_cases hre' : r = e
    · have hrv : r.val = e.val := by rw [hre']
      have hnl : ¬ r.val < e.val := by omega
      simp only [eq_true hre', ↓reduceIte, hnl, piecesOf_single]
      rw [← hrv]
      by_cases hh : HttpSemantics.h16 (seg o at0.val r.val) = true
      · obtain ⟨c1, hc1, hc1v⟩ := usize_add count 1#usize (by scalar_tac)
        simp only [hh, ↓reduceIte, hc1, bind_ok, Option.map_some]
        refine ⟨_, rfl, by simp [hc1v]; omega, ?_⟩
        intro k hk; simp only [Option.some.injEq] at hk; rw [← hk, hc1v]; simp; omega
      · simp only [Bool.not_eq_true] at hh
        simp only [hh, Bool.false_eq_true, ↓reduceIte, ipv4_spec o at0 r har (by omega), bind_ok]
        by_cases h4 : (last && HttpSemantics.ipv4 (seg o at0.val r.val)) = true
        · have hlt : at0.val < r.val := by
            by_contra hlt
            have : seg o at0.val r.val = [] := seg_nil o _ _ (by omega)
            simp [this, HttpSemantics.ipv4] at h4
          obtain ⟨c2, hc2, hc2v⟩ := usize_add count 2#usize (by scalar_tac)
          simp only [h4, ↓reduceIte, hc2, bind_ok, Option.map_some]
          refine ⟨_, rfl, by simp [hc2v]; omega, ?_⟩
          intro k hk; simp only [Option.some.injEq] at hk; rw [← hk, hc2v]; simp; omega
        · simp only [Bool.not_eq_true] at h4
          simp only [h4, Bool.false_eq_true, ↓reduceIte, Option.map_none]
          exact ⟨_, rfl, rfl, fun k hk => by simp at hk⟩
    · have hrlt : r.val < e.val := by
        have : r.val ≠ e.val := fun h => hre' (UScalar.eq_of_val_eq h)
        omega
      simp only [hre', ↓reduceIte, hrlt]
      rw [piecesOf_cons _ _ (List.splitOn_ne_nil _ _)]
      by_cases hh : HttpSemantics.h16 (seg o at0.val r.val) = true
      · obtain ⟨c1, hc1, hc1v⟩ := usize_add count 1#usize (by scalar_tac)
        obtain ⟨a1, ha1, ha1v⟩ := usize_add r 1#usize (by scalar_tac)
        have ha1v' : a1.val = r.val + 1 := by rw [ha1v]; simp
        have hc1v' : c1.val = count.val + 1 := by rw [hc1v]; simp
        simp only [hh, ↓reduceIte, hc1, bind_ok, ha1]
        obtain ⟨q, hq, hqv, hqb⟩ := ih (e.val - a1.val) (by omega) c1 a1 le_rfl (by omega)
          (by omega)
        refine ⟨q, hq, ?_, hqb⟩
        rw [hqv, ha1v', hc1v', Option.map_map]
        congr 1
        funext k
        simp only [Function.comp]
        omega
      · simp only [Bool.not_eq_true] at hh
        simp only [hh, Bool.false_eq_true, ↓reduceIte, Option.map_none]
        exact ⟨_, rfl, rfl, fun k hk => by simp at hk⟩

/-- RFC 3986 section 3.2.2: `ipv6_pieces` is the shared `ipv6Pieces`. -/
theorem ipv6_pieces_spec (o : Slice U8) (a b : Usize) (last : Bool) (hab : a.val ≤ b.val)
    (hb : b.val ≤ o.val.length) (hmax : o.val.length < Usize.max) :
    ∃ r, fictionet_engine_http2.fields.ipv6_pieces o a b last = ok r ∧
      r.map (·.val) = HttpSemantics.ipv6Pieces (seg o a.val b.val) last ∧
      ∀ k, r = some k → k.val ≤ b.val + 1 := by
  unfold fictionet_engine_http2.fields.ipv6_pieces
  rw [ipv6Pieces_eq]
  by_cases hab' : a = b
  · have hv : a.val = b.val := by rw [hab']
    simp only [hab', ↓reduceIte]
    rw [← hv, seg_nil o _ _ le_rfl]
    exact ⟨_, rfl, rfl, fun k hk => by simp at hk; rw [← hk]; simp⟩
  · have hlt : a.val < b.val := by
      have : a.val ≠ b.val := fun h => hab' (UScalar.eq_of_val_eq h)
      omega
    have hne : (seg o a.val b.val).isEmpty = false := by
      rw [seg_cons o _ _ hlt hb]; rfl
    simp only [hab', ↓reduceIte, hne, Bool.false_eq_true]
    obtain ⟨r, hr, hrv, hrb⟩ := ipv6_pieces_loop_spec o b last hb hmax _ 0#usize a le_rfl hab
      (by simp)
    refine ⟨r, hr, ?_, hrb⟩
    rw [hrv]
    simp

/-- `doubleColon` at one position: a "::" there, or the octet and the rest. -/
theorem doubleColon_at (o : Slice U8) (a e : Nat) (he : e ≤ o.val.length) (h : a + 1 < e) :
    HttpSemantics.doubleColon (seg o a e) =
      if (o.val[a]'(by omega)).val == 58 && (o.val[a + 1]'(by omega)).val == 58 then
        some ([], seg o (a + 2) e)
      else (HttpSemantics.doubleColon (seg o (a + 1) e)).map
        (fun p => (o.val[a]'(by omega) :: p.1, p.2)) := by
  rw [seg_cons o a e (by omega) he, seg_cons o (a + 1) e h he]
  rfl

theorem doubleColon_short (o : Slice U8) (a e : Nat) (he : e ≤ o.val.length) (h : e ≤ a + 1) :
    HttpSemantics.doubleColon (seg o a e) = none := by
  by_cases ha : a < e
  · rw [seg_cons o a e ha he, seg_nil o (a + 1) e h]; rfl
  · rw [seg_nil o _ _ (by omega)]; rfl

theorem u8_dec (x y : U8) : decide (x = y) = (x.val == y.val) := by
  rw [nat_beq]; simp [UScalar.eq_equiv]

/-- `ipv6` past its `doubleColon` split. -/
def ipv6Of (whole : List U8) : Option (List U8 × List U8) → Bool
  | none => HttpSemantics.ipv6Pieces whole true == some 8
  | some (a, b) =>
    match HttpSemantics.ipv6Pieces a false, HttpSemantics.ipv6Pieces b true with
    | some n, some m => decide (n + m ≤ 7)
    | _, _ => false

theorem ipv6_eq (l : List U8) : HttpSemantics.ipv6 l = ipv6Of l (HttpSemantics.doubleColon l) := by
  unfold HttpSemantics.ipv6 ipv6Of
  rcases HttpSemantics.doubleColon l with _ | ⟨a, b⟩ <;> rfl

theorem seg_succ (o : Slice U8) (s a : Nat) (hs : s ≤ a) (ha : a < o.val.length) :
    seg o s (a + 1) = seg o s a ++ [o.val[a]] := by
  rw [seg_split o s a (a + 1) hs (by omega), seg_cons o a (a + 1) (by omega) (by omega),
    seg_nil o (a + 1) (a + 1) le_rfl]

theorem ipv6_loop_spec (o : Slice U8) (start e : Usize) (he : e.val ≤ o.val.length)
    (hroom : 2 * o.val.length + 2 ≤ Usize.max) :
    ∀ (n : Nat) (at0 : Usize), e.val - at0.val ≤ n → start.val ≤ at0.val → at0.val ≤ e.val →
      fictionet_engine_http2.fields.ipv6_loop o start e at0 =
        ok (ipv6Of (seg o start.val e.val) ((HttpSemantics.doubleColon (seg o at0.val e.val)).map
          (fun p => (seg o start.val at0.val ++ p.1, p.2)))) := by
  have hmax : o.val.length < Usize.max := by omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro at0 hn hsa hae
    rw [fictionet_engine_http2.fields.ipv6_loop]
    obtain ⟨i, hi, hiv⟩ := usize_add at0 1#usize (by scalar_tac)
    have hiv' : i.val = at0.val + 1 := by rw [hiv]; simp
    simp only [hi, bind_ok]
    by_cases hlt : i < e
    · have hltv : at0.val + 1 < e.val := by have := (UScalar.lt_equiv _ _).mp hlt; omega
      rw [doubleColon_at o at0.val e.val he hltv]
      simp only [hlt, ↓reduceIte, sindex_ok o at0 (by omega), sindex_ok o i (by omega), bind_ok,
        u8_dec]
      have xi : o.val[i.val]'(by omega) = o.val[at0.val + 1]'(by omega) := by simp only [hiv']
      rw [xi]
      by_cases hcc : ((o.val[at0.val]'(by omega)).val == 58 &&
          (o.val[at0.val + 1]'(by omega)).val == 58) = true
      · have hcc' : ((o.val[at0.val]'(by omega)).val == (58#u8 : U8).val &&
            (o.val[at0.val + 1]'(by omega)).val == (58#u8 : U8).val) = true := hcc
        simp only [hcc', ↓reduceIte, hcc, Option.map_some, List.append_nil]
        obtain ⟨l, hl, hlv, hlb⟩ := ipv6_pieces_spec o start at0 false hsa (by omega) hmax
        obtain ⟨i3, hi3, hi3v⟩ := usize_add at0 2#usize (by scalar_tac)
        have hi3v' : i3.val = at0.val + 2 := by rw [hi3v]; simp
        obtain ⟨r, hr, hrv, hrb⟩ := ipv6_pieces_spec o i3 e true (by omega) he hmax
        rw [hi3v'] at hrv
        simp only [hl, bind_ok, hi3, hr, ipv6Of, ← hlv, ← hrv]
        rcases l with _ | nl
        · rfl
        · rcases r with _ | nr
          · rfl
          · have h1 := hlb nl rfl
            have h2 := hrb nr rfl
            obtain ⟨s, hs, hsv⟩ := usize_add nl nr (by scalar_tac)
            simp only [Option.map_some, hs, bind_ok, ok.injEq]
            simp [UScalar.le_equiv, hsv]
      · have hcc' : ((o.val[at0.val]'(by omega)).val == (58#u8 : U8).val &&
            (o.val[at0.val + 1]'(by omega)).val == (58#u8 : U8).val) = false := by
          simpa using hcc
        simp only [hcc', Bool.false_eq_true, ↓reduceIte]
        rw [ih (e.val - i.val) (by omega) i le_rfl (by omega) (by omega), hiv']
        simp only [Bool.not_eq_true] at hcc
        simp only [hcc, Bool.false_eq_true, ↓reduceIte, Option.map_map]
        have hf : (fun p : List U8 × List U8 => (seg o start.val at0.val ++ p.1, p.2)) ∘
            (fun p : List U8 × List U8 => (o.val[at0.val]'(by omega) :: p.1, p.2)) =
            (fun p => (seg o start.val (at0.val + 1) ++ p.1, p.2)) := by
          funext p
          simp only [Function.comp, seg_succ o start.val at0.val hsa (by omega), List.append_assoc,
            List.singleton_append]
        rw [hf]
    · have hge : e.val ≤ at0.val + 1 := by
        have := (UScalar.lt_equiv i e).not.mp hlt; omega
      rw [doubleColon_short o at0.val e.val he hge]
      obtain ⟨r, hr, hrv, _⟩ := ipv6_pieces_spec o start e true (by omega) he hmax
      simp only [hlt, ↓reduceIte, hr, bind_ok, Option.map_none, ipv6Of, ← hrv]
      rcases r with _ | k
      · rfl
      · simp only [Option.map_some, ok.injEq]
        rw [Bool.eq_iff_iff]; simp [UScalar.eq_equiv]

/-- RFC 3986 section 3.2.2: `ipv6` is the shared `ipv6`, all nine forms. -/
theorem ipv6_spec (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ o.val.length)
    (hroom : 2 * o.val.length + 2 ≤ Usize.max) :
    fictionet_engine_http2.fields.ipv6 o a b = ok (HttpSemantics.ipv6 (seg o a.val b.val)) := by
  unfold fictionet_engine_http2.fields.ipv6
  rw [ipv6_loop_spec o a b hb hroom _ a le_rfl le_rfl hab, ipv6_eq, seg_nil o a.val a.val le_rfl]
  congr 2
  rcases HttpSemantics.doubleColon (seg o a.val b.val) with _ | ⟨x, y⟩ <;> rfl

/-- RFC 3986 section 3.2.2: `ipv_future` is the shared `ipvFuture`. -/
theorem ipv_future_spec (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ o.val.length) (hmax : o.val.length < Usize.max) :
    fictionet_engine_http2.fields.ipv_future o a b =
      ok (HttpSemantics.ipvFuture (seg o a.val b.val)) := by
  unfold fictionet_engine_http2.fields.ipv_future
  by_cases hab' : a = b
  · have hv : a.val = b.val := by rw [hab']
    simp only [hab', ↓reduceIte]
    rw [← hv, seg_nil o _ _ le_rfl]; rfl
  · have hlt : a.val < b.val := by
      have : a.val ≠ b.val := fun h => hab' (UScalar.eq_of_val_eq h)
      omega
    rw [seg_cons o _ _ hlt hb]
    simp only [hab', ↓reduceIte, sindex_ok o a (by omega), bind_ok, HttpSemantics.ipvFuture]
    have hbne : ((o.val[a.val]'(by omega) != 118#u8) && (o.val[a.val]'(by omega) != 86#u8)) =
        !((o.val[a.val]'(by omega)).val == 118 || (o.val[a.val]'(by omega)).val == 86) := by
      rw [Bool.eq_iff_iff]; simp [UScalar.eq_equiv]
    rw [hbne]
    by_cases hv : ((o.val[a.val]'(by omega)).val == 118 || (o.val[a.val]'(by omega)).val == 86) = true
    · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      obtain ⟨i, hi, hiv⟩ := usize_add a 1#usize (by scalar_tac)
      have hiv' : i.val = a.val + 1 := by rw [hiv]; simp
      obtain ⟨d, hd, hfd⟩ := find_spec o i b 46#u8 (by omega) hb
      have hfd' := hfd
      obtain ⟨hid, hdb, _, _⟩ := hfd
      obtain ⟨d1, hd1, hd1v⟩ := usize_add d 1#usize (by scalar_tac)
      have hd1v' : d1.val = d.val + 1 := by rw [hd1v]; simp
      rw [hiv'] at hfd'
      rw [byte46, splitFirst_seg o 46#u8 b.val hb _ (a.val + 1) d.val le_rfl hfd']
      simp only [hi, bind_ok, hd, hd1]
      by_cases hbad : d = b ∨ d = i ∨ d1 = b
      · have hc : (decide (d = b) || decide (d = i) || decide (d1 = b)) = true := by
          rcases hbad with h | h | h <;> simp [h]
        simp only [hc, ↓reduceIte]
        rcases hbad with h | h | h
        · have : d.val = b.val := by rw [h]
          simp [this]
        · have : d.val = a.val + 1 := by rw [h, hiv']
          rw [this, seg_nil o _ _ le_rfl]
          split <;> simp_all
        · have h1 : d.val + 1 = b.val := by rw [← hd1v', h]
          have : d.val < b.val := by omega
          rw [h1, seg_nil o _ _ le_rfl]; simp [this]
      · have hc : (decide (d = b) || decide (d = i) || decide (d1 = b)) = false := by
          simp only [not_or] at hbad; simp [hbad.1, hbad.2.1, hbad.2.2]
        simp only [not_or] at hbad
        have h1 : d.val ≠ b.val := fun h => hbad.1 (UScalar.eq_of_val_eq h)
        have h2 : d.val ≠ a.val + 1 := fun h => hbad.2.1 (UScalar.eq_of_val_eq (by rw [h, hiv']))
        have h3 : d.val + 1 ≠ b.val := fun h => hbad.2.2 (UScalar.eq_of_val_eq (by rw [hd1v', h]))
        have hdb' : d.val < b.val := by omega
        have hne1 : (seg o (a.val + 1) d.val).isEmpty = false := by
          rw [seg_cons o _ _ (by omega) (by omega)]; rfl
        have hne2 : (seg o (d.val + 1) b.val).isEmpty = false := by
          rw [seg_cons o _ _ (by omega) hb]; rfl
        simp only [hc, Bool.false_eq_true, ↓reduceIte, hdb', all_hex_spec o i d (by omega),
          all_in_spec o d1 b .User hb, bind_ok, hiv', hd1v', hne1, hne2, Bool.not_false,
          Bool.true_and, Bool.and_true]
        rw [show (seg o (a.val + 1) d.val).all HttpSemantics.hexdig =
          (seg o (a.val + 1) d.val).all isHex from congrArg _ (funext hexdig_isHex)]
        rfl
    · simp only [Bool.not_eq_true] at hv
      simp only [hv, Bool.not_false, ↓reduceIte, Bool.false_and]

/-! ## host, host and port, authority (RFC 3986 sections 3.2 and 3.2.2) -/

theorem byte91 : Wire.byte 91 = 91#u8 := rfl
theorem byte93 : Wire.byte 93 = 93#u8 := rfl
theorem byte63 : Wire.byte 63 = 63#u8 := rfl
theorem byte64 : Wire.byte 64 = 64#u8 := rfl
theorem byte47 : Wire.byte 47 = 47#u8 := rfl

theorem seg_dropLast (o : Slice U8) (a b : Nat) (h : a < b) (hb : b ≤ o.val.length) :
    (seg o a b).dropLast = seg o a (b - 1) := by
  rw [seg_snoc o a b h hb, List.dropLast_concat]

/-- RFC 3986 section 3.2.2: `host` is the shared `host` (reg-name,
IPv4address, or a bracketed IPv6address or IPvFuture). -/
theorem host_spec (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ o.val.length)
    (hroom : 2 * o.val.length + 2 ≤ Usize.max) :
    fictionet_engine_http2.fields.host o a b = ok (HttpSemantics.host (seg o a.val b.val)) := by
  have hmax : o.val.length < Usize.max := by omega
  unfold fictionet_engine_http2.fields.host
  by_cases hab' : a = b
  · have hv : a.val = b.val := by rw [hab']
    simp only [hab', ↓reduceIte]
    rw [← hv, seg_nil o _ _ le_rfl]; rfl
  · have hlt : a.val < b.val := by
      have : a.val ≠ b.val := fun h => hab' (UScalar.eq_of_val_eq h)
      omega
    have hcons := seg_cons o _ _ hlt hb
    simp only [hab', ↓reduceIte, sindex_ok o a (by omega), bind_ok]
    by_cases h91 : o.val[a.val]'(by omega) = 91#u8
    · have hv91 : ((o.val[a.val]'(by omega)).val == 91) = true := by rw [h91]; rfl
      rw [hcons]
      simp only [HttpSemantics.host, ↓reduceIte, h91]
      obtain ⟨i1, hi1, hi1v⟩ := usize_sub b a hab
      simp only [hi1, bind_ok]
      by_cases h2 : i1 < 2#usize
      · have h2v : b.val - a.val < 2 := by
          have := (UScalar.lt_equiv _ _).mp h2; rw [hi1v] at this; simpa using this
        rw [seg_nil o (a.val + 1) b.val (by omega)]
        simp [h2]
      · have h2v : 2 ≤ b.val - a.val := by
          have := (UScalar.lt_equiv i1 2#usize).not.mp h2; rw [hi1v] at this; simp at this; omega
        obtain ⟨i2, hi2, hi2v⟩ := usize_sub b 1#usize (by simp; omega)
        have hi2v' : i2.val = b.val - 1 := by rw [hi2v]; simp
        have hx : o.val[i2.val]'(by omega) = o.val[b.val - 1]'(by omega) := by simp only [hi2v']
        rw [seg_getLast o _ _ (by omega) hb, seg_dropLast o _ _ (by omega) hb, byte93]
        simp only [h2, ↓reduceIte, hi2, bind_ok, sindex_ok o i2 (by omega), hx]
        by_cases h93 : o.val[b.val - 1]'(by omega) = 93#u8
        · obtain ⟨i4, hi4, hi4v⟩ := usize_add a 1#usize (by scalar_tac)
          have hi4v' : i4.val = a.val + 1 := by rw [hi4v]; simp
          simp only [h93, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hi4, bind_ok,
            ipv6_spec o i4 i2 (by omega) (by omega) hroom,
            ipv_future_spec o i4 i2 (by omega) (by omega) hmax, hi4v', hi2v']
          simp
        · have hne : (o.val[b.val - 1]'(by omega) != 93#u8) = true := by simpa using h93
          simp only [hne, ↓reduceIte]
          simp [h93]
    · have hv91 : ((o.val[a.val]'(by omega)).val == 91) = false := by
        rw [nat_beq]; simp only [decide_eq_false_iff_not]
        intro h; exact h91 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      simp only [h91, ↓reduceIte, uri_chars_spec o a b .Name hab hb]
      rw [hcons]
      simp only [HttpSemantics.host, hv91, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- What `host_port` returns, against the shared `hostPort`: the host is
`o[a..h]`; the port is `o[p..e]` when `p ≤ e` and absent when `p = e + 1`. -/
def HostPortIs (o : Slice U8) (a e : Nat) :
    Option (Usize × Usize) → Option (List U8 × Option (List U8)) → Prop
  | none, none => True
  | some (h, p), some (hs, ps) => a ≤ h.val ∧ h.val ≤ e ∧ hs = seg o a h.val ∧
      ((h.val < p.val ∧ p.val ≤ e ∧ ps = some (seg o p.val e)) ∨ (p.val = e + 1 ∧ ps = none))
  | _, _ => False

theorem host_port_spec (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ o.val.length) (hmax : o.val.length < Usize.max) :
    ∃ r, fictionet_engine_http2.fields.host_port o a b = ok r ∧
      HostPortIs o a.val b.val r (HttpSemantics.hostPort (seg o a.val b.val)) := by
  unfold fictionet_engine_http2.fields.host_port
  obtain ⟨b1, hb1, hb1v⟩ := usize_add b 1#usize (by scalar_tac)
  have hb1v' : b1.val = b.val + 1 := by rw [hb1v]; simp
  by_cases hab' : a = b
  · have hv : a.val = b.val := by rw [hab']
    simp only [hab', ↓reduceIte, hb1, bind_ok]
    rw [← hv, seg_nil o _ _ le_rfl]
    refine ⟨_, rfl, ?_⟩
    unfold HttpSemantics.hostPort HostPortIs
    exact ⟨hab, by omega, by rw [seg_nil o _ _ (by omega)], Or.inr ⟨by rw [hb1v', hv], rfl⟩⟩
  · have hlt : a.val < b.val := by
      have : a.val ≠ b.val := fun h => hab' (UScalar.eq_of_val_eq h)
      omega
    have hcons := seg_cons o _ _ hlt hb
    simp only [hab', ↓reduceIte, sindex_ok o a (by omega), bind_ok]
    by_cases h91 : o.val[a.val]'(by omega) = 91#u8
    · have hv91 : ((o.val[a.val]'(by omega)).val == 91) = true := by rw [h91]; rfl
      obtain ⟨i1, hi1, hi1v⟩ := usize_add a 1#usize (by scalar_tac)
      have hi1v' : i1.val = a.val + 1 := by rw [hi1v]; simp
      obtain ⟨c, hc, hfc⟩ := find_spec o i1 b 93#u8 (by omega) hb
      have hfc' := hfc
      obtain ⟨hic, hcb, _, hsep⟩ := hfc
      rw [hi1v'] at hfc'
      rw [hcons]
      simp only [HttpSemantics.hostPort, hv91, ↓reduceIte, byte93,
        splitFirst_seg o 93#u8 b.val hb _ (a.val + 1) c.val le_rfl hfc']
      simp only [h91, ↓reduceIte, hi1, bind_ok, hc]
      by_cases hce : c = b
      · have hcv : c.val = b.val := by rw [hce]
        simp only [hce, ↓reduceIte, lt_irrefl]
        exact ⟨_, rfl, trivial⟩
      · have hclt : c.val < b.val := by
          have : c.val ≠ b.val := fun h => hce (UScalar.eq_of_val_eq h)
          omega
        have hc93 : o.val[c.val]'(by omega) = 93#u8 := hsep hclt (by omega)
        have hhost : (91#u8 : U8) :: (seg o (a.val + 1) c.val ++ [93#u8]) =
            seg o a.val (c.val + 1) := by
          rw [seg_cons o a.val (c.val + 1) (by omega) (by omega),
            seg_succ o (a.val + 1) c.val (by omega) (by omega), hc93, h91]
        obtain ⟨c1, hc1, hc1v⟩ := usize_add c 1#usize (by scalar_tac)
        have hc1v' : c1.val = c.val + 1 := by rw [hc1v]; simp
        simp only [hce, ↓reduceIte, hclt, hc1, bind_ok]
        by_cases hce1 : c1 = b
        · have hcv1 : c.val + 1 = b.val := by rw [← hc1v', hce1]
          simp only [hce1, ↓reduceIte, hb1, bind_ok, hcv1, seg_nil o b.val b.val le_rfl]
          refine ⟨_, rfl, ?_⟩
          unfold HostPortIs
          exact ⟨by omega, le_rfl, hhost.trans (congrArg (seg o a.val) hcv1), Or.inr ⟨hb1v', rfl⟩⟩
        · have hc1lt : c.val + 1 < b.val := by
            have : c1.val ≠ b.val := fun h => hce1 (UScalar.eq_of_val_eq h)
            omega
          have hx : o.val[c1.val]'(by omega) = o.val[c.val + 1]'(by omega) := by
            simp only [hc1v']
          rw [seg_cons o (c.val + 1) b.val hc1lt hb]
          simp only [hce1, ↓reduceIte, sindex_ok o c1 (by omega), bind_ok, hx]
          by_cases h58 : o.val[c.val + 1]'(by omega) = 58#u8
          · have hv58 : ((o.val[c.val + 1]'(by omega)).val == 58) = true := by rw [h58]; rfl
            obtain ⟨c2, hc2, hc2v⟩ := usize_add c 2#usize (by scalar_tac)
            have hc2v' : c2.val = c.val + 2 := by rw [hc2v]; simp
            simp only [h58, ↓reduceIte, hc2, bind_ok]
            refine ⟨_, rfl, ?_⟩
            unfold HostPortIs
            exact ⟨by omega, by omega, hhost.trans (by rw [hc1v']), Or.inl ⟨by omega, by omega, by rw [hc2v']⟩⟩
          · have hv58 : ((o.val[c.val + 1]'(by omega)).val == 58) = false := by
              rw [nat_beq]; simp only [decide_eq_false_iff_not]
              intro h; exact h58 (UScalar.eq_of_val_eq (by rw [h]; rfl))
            simp only [h58, ↓reduceIte, hv58, Bool.false_eq_true]
            exact ⟨_, rfl, trivial⟩
    · have hv91 : ((o.val[a.val]'(by omega)).val == 91) = false := by
        rw [nat_beq]; simp only [decide_eq_false_iff_not]
        intro h; exact h91 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      obtain ⟨c, hc, hfc⟩ := find_spec o a b 58#u8 hab hb
      have hfc' := hfc
      obtain ⟨hac, hcb, _, _⟩ := hfc
      have hsplit := splitFirst_seg o 58#u8 b.val hb _ a.val c.val le_rfl hfc'
      have hspec : HttpSemantics.hostPort (seg o a.val b.val) =
          some (HttpSemantics.splitFirst (Wire.byte 58) (seg o a.val b.val)) := by
        rw [hcons]; simp only [HttpSemantics.hostPort, hv91, Bool.false_eq_true, ↓reduceIte]
      rw [hspec, byte58, hsplit]
      simp only [h91, ↓reduceIte, hc, bind_ok]
      by_cases hce : c = b
      · have hcv : c.val = b.val := by rw [hce]
        simp only [hce, ↓reduceIte, hb1, bind_ok, lt_irrefl]
        refine ⟨_, rfl, ?_⟩
        unfold HostPortIs
        exact ⟨hab, le_rfl, rfl, Or.inr ⟨hb1v', rfl⟩⟩
      · have hclt : c.val < b.val := by
          have : c.val ≠ b.val := fun h => hce (UScalar.eq_of_val_eq h)
          omega
        obtain ⟨c1, hc1, hc1v⟩ := usize_add c 1#usize (by scalar_tac)
        have hc1v' : c1.val = c.val + 1 := by rw [hc1v]; simp
        simp only [hce, ↓reduceIte, hc1, bind_ok, hclt]
        refine ⟨_, rfl, ?_⟩
        unfold HostPortIs
        exact ⟨hac, by omega, rfl, Or.inl ⟨by omega, by omega, by rw [hc1v']⟩⟩

theorem digit_fun : HttpSemantics.digit = isDigit := funext digit_isDigit

/-- The host-and-port test that `authority` makes after the userinfo. -/
theorem authority_tail (o : Slice U8) (a e : Usize) (_hae : a.val ≤ e.val) (he : e.val ≤ o.val.length)
    (hroom : 2 * o.val.length + 2 ≤ Usize.max) (h : Usize) (p : Usize)
    (hs : List U8) (ps : Option (List U8))
    (hr : HostPortIs o a.val e.val (some (h, p)) (some (hs, ps))) :
    (do
      let port_ok ← if p ≤ e then fictionet_engine_http2.fields.digits o p e else ok true
      let b ← fictionet_engine_http2.fields.host o a h
      ok (b && port_ok)) =
    ok (HttpSemantics.host hs && ps.all (fun v => v.all HttpSemantics.digit)) := by
  obtain ⟨hah, hhe, hhs, hp⟩ := hr
  rw [hhs, digit_fun]
  rcases hp with ⟨hhp, hpe, hps⟩ | ⟨hpe, hps⟩
  · have hle : p ≤ e := (UScalar.le_equiv _ _).mpr hpe
    simp only [hle, ↓reduceIte, digits_spec o p e he, bind_ok, host_spec o a h hah (by omega) hroom,
      hps, Option.all_some]
  · have hle : ¬ p ≤ e := by intro hh; have := (UScalar.le_equiv _ _).mp hh; omega
    simp only [hle, ↓reduceIte, bind_ok, host_spec o a h hah (by omega) hroom, hps,
      Option.all_none, Bool.and_true]

/-- RFC 3986 section 3.2: `authority` is the shared `authority`. -/
theorem authority_spec (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ o.val.length) (hroom : 2 * o.val.length + 2 ≤ Usize.max) :
    fictionet_engine_http2.fields.authority o a b =
      ok (HttpSemantics.authority (seg o a.val b.val)) := by
  have hmax : o.val.length < Usize.max := by omega
  unfold fictionet_engine_http2.fields.authority HttpSemantics.authority
  obtain ⟨t, ht, hft⟩ := find_spec o a b 64#u8 hab hb
  have hft' := hft
  obtain ⟨hat, htb, _, _⟩ := hft
  rw [byte64, splitFirst_seg o 64#u8 b.val hb _ a.val t.val le_rfl hft']
  simp only [ht, bind_ok]
  by_cases hte : t = b
  · simp only [hte, ↓reduceIte, lt_irrefl, Bool.true_and]
    obtain ⟨r, hr, hri⟩ := host_port_spec o a b hab hb hmax
    rw [hr, bind_ok]
    generalize HttpSemantics.hostPort (seg o a.val b.val) = q at hri ⊢
    rcases r with _ | ⟨h, p⟩ <;> rcases q with _ | ⟨hs, ps⟩
    · rfl
    · exact (hri : False).elim
    · exact (hri : False).elim
    · exact authority_tail o a b hab hb hroom h p hs ps hri
  · have htlt : t.val < b.val := by
      have : t.val ≠ b.val := fun h => hte (UScalar.eq_of_val_eq h)
      omega
    simp only [hte, ↓reduceIte, htlt, uri_chars_spec o a t .User hat (by omega)]
    have hu' : HttpSemantics.uriChars
        (fun b => HttpSemantics.unreserved b || HttpSemantics.subdelim b || b.val == 58)
        (seg o a.val t.val) = HttpSemantics.uriChars (classOf .User) (seg o a.val t.val) := rfl
    rw [hu']
    by_cases hu : HttpSemantics.uriChars (classOf .User) (seg o a.val t.val) = true
    · obtain ⟨f, hf, hfv⟩ := usize_add t 1#usize (by scalar_tac)
      have hfv' : f.val = t.val + 1 := by rw [hfv]; simp
      simp only [hu, ↓reduceIte, hf, bind_ok, Bool.true_and]
      obtain ⟨r, hr, hri⟩ := host_port_spec o f b (by omega) hb hmax
      rw [hr, bind_ok, ← hfv']
      generalize HttpSemantics.hostPort (seg o f.val b.val) = q at hri ⊢
      rcases r with _ | ⟨h, p⟩ <;> rcases q with _ | ⟨hs, ps⟩
      · rfl
      · exact (hri : False).elim
      · exact (hri : False).elim
      · exact authority_tail o f b (by omega) hb hroom h p hs ps hri
    · simp only [Bool.not_eq_true] at hu
      simp only [hu, bind_ok, Bool.false_eq_true, ↓reduceIte, Bool.false_and]

/-- RFC 9110 section 9.3.6: `connect_authority` is the shared
`connectAuthority` (a nonempty host and an explicit port below 65536). -/
theorem connect_authority_spec (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ o.val.length) (hroom : 2 * o.val.length + 2 ≤ Usize.max) :
    fictionet_engine_http2.fields.connect_authority o a b =
      ok (HttpSemantics.connectAuthority (seg o a.val b.val)) := by
  have hmax : o.val.length < Usize.max := by omega
  unfold fictionet_engine_http2.fields.connect_authority HttpSemantics.connectAuthority
  obtain ⟨r, hr, hri⟩ := host_port_spec o a b hab hb hmax
  rw [hr, bind_ok]
  generalize HttpSemantics.hostPort (seg o a.val b.val) = q at hri ⊢
  rcases r with _ | ⟨h, p⟩ <;> rcases q with _ | ⟨hs, ps⟩
  · rfl
  · exact (hri : False).elim
  · exact (hri : False).elim
  · obtain ⟨hah, hhb, hhs, hp⟩ := hri
    rcases hp with ⟨hhp, hpb, hps⟩ | ⟨hpe, hps⟩
    · have hgt : ¬ p > b := by intro hh; have := (UScalar.lt_equiv _ _).mp hh; omega
      subst hps hhs
      show (if (decide (p > b) || decide (h = a)) = true then ok false else _) = _
      by_cases hha : h = a
      · have hv : h.val = a.val := by rw [hha]
        simp only [hha, decide_true, Bool.or_true, ↓reduceIte]
        rw [seg_nil o _ _ le_rfl]; rfl
      · have hv : h.val ≠ a.val := fun hh => hha (UScalar.eq_of_val_eq hh)
        have hne : (seg o a.val h.val).isEmpty = false := by
          rw [seg_cons o _ _ (by omega) (by omega)]; rfl
        simp only [hgt, hha, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          digits_spec o p b hb, bind_ok]
        show _ = ok (!(seg o a.val h.val).isEmpty && HttpSemantics.host (seg o a.val h.val) &&
          (HttpSemantics.decimal (seg o p.val b.val)).any (fun n => decide (n < 65536)))
        rw [hne, sem_decimal_seg]
        by_cases hbad : p = b ∨ (seg o p.val b.val).all isDigit = false
        · have hc : (decide (p = b) || decide ¬((seg o p.val b.val).all isDigit = true)) = true := by
            rcases hbad with hh | hh <;> simp [hh]
          have hnone : ((seg o p.val b.val).isEmpty || !(seg o p.val b.val).all isDigit) = true := by
            rcases hbad with hh | hh
            · have : p.val = b.val := by rw [hh]
              rw [this, seg_nil o _ _ le_rfl]; rfl
            · simp [hh]
          simp only [hc, ↓reduceIte, hnone, Option.any_none, Bool.and_false]
        · simp only [not_or, Bool.not_eq_false] at hbad
          have hpv : p.val ≠ b.val := fun hh => hbad.1 (UScalar.eq_of_val_eq hh)
          have hc : (decide (p = b) || decide ¬((seg o p.val b.val).all isDigit = true)) = false := by
            simp [hbad.1, hbad.2]
          have hnone : ((seg o p.val b.val).isEmpty || !(seg o p.val b.val).all isDigit) = false := by
            rw [seg_cons o _ _ (by omega) hb] at *
            simp [hbad.2]
          obtain ⟨d, hd, hdv⟩ := decimal_below_spec o p b 65536#u64 (by omega) hb (by simp) hbad.2
          simp only [hc, Bool.false_eq_true, ↓reduceIte, hnone, hd, bind_ok,
            host_spec o a h hah (by omega) hroom, Option.any_some, Bool.not_false, Bool.true_and]
          rw [show (65536#u64 : U64).val = 65536 from rfl] at hdv
          rcases d with _ | v
          · simp only [Option.isSome_none] at hdv
            simp only [← hdv, bind_ok, Bool.false_and, Bool.and_false]
          · simp only [Option.isSome_some] at hdv
            simp only [← hdv, bind_ok, Bool.true_and, Bool.and_true]
    · have hgt : p > b := by
        show b < p
        exact (UScalar.lt_equiv _ _).mpr (by omega)
      subst hps
      show (if (decide (p > b) || decide (h = a)) = true then ok false else _) = _
      simp only [hgt, decide_true, Bool.true_or, ↓reduceIte]

/-! ## scheme, path and the http authority (RFC 3986 sections 3.1 and 3.3, RFC 9113 section 8.3.1) -/

theorem marks_scheme : HttpSemantics.ascii "+-." = [43#u8, 45#u8, 46#u8] := by decide +kernel

theorem ascii_star : HttpSemantics.ascii "*" = [42#u8] := by decide +kernel

/-- The octet test after the first octet of a scheme. -/
def schemeOctet (c : U8) : Bool :=
  HttpSemantics.alpha c || HttpSemantics.digit c || (HttpSemantics.ascii "+-.").contains c

theorem scheme_octet_eq (c : U8) :
    (HttpSemantics.alpha c || HttpSemantics.digit c || decide (c = 43#u8) || decide (c = 45#u8) ||
      decide (c = 46#u8)) = schemeOctet c := by
  rw [schemeOctet, marks_scheme]
  simp [Bool.or_assoc]

/-- RFC 3986 section 3.1: `scheme` is the shared `scheme`. -/
theorem scheme_spec (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ o.val.length) :
    fictionet_engine_http2.fields.scheme o a b = ok (HttpSemantics.scheme (seg o a.val b.val)) := by
  unfold fictionet_engine_http2.fields.scheme
  by_cases hab' : a = b
  · have hv : a.val = b.val := by rw [hab']
    simp only [hab', ↓reduceIte]
    rw [← hv, seg_nil o _ _ le_rfl]; rfl
  · have hlt : a.val < b.val := by
      have : a.val ≠ b.val := fun h => hab' (UScalar.eq_of_val_eq h)
      omega
    rw [seg_cons o _ _ hlt hb]
    simp only [hab', ↓reduceIte, sindex_ok o a (by omega), bind_ok, alpha_sem, HttpSemantics.scheme]
    by_cases ha : HttpSemantics.alpha (o.val[a.val]'(by omega)) = true
    · obtain ⟨a1, ha1, ha1v⟩ := usize_add a 1#usize (by scalar_tac)
      have ha1v' : a1.val = a.val + 1 := by rw [ha1v]; simp
      simp only [ha, ↓reduceIte, ha1, bind_ok, Bool.true_and]
      have hloop := all_inline_spec o b (fun x => HttpSemantics.alpha x || HttpSemantics.digit x ||
          decide (x = 43#u8) || decide (x = 45#u8) || decide (x = 46#u8))
        (fictionet_engine_http2.fields.scheme_loop o b) hb
        (fun at0 => by
          rw [fictionet_engine_http2.fields.scheme_loop]
          simp only [alpha_sem, digit_sem, bind_ok]) _ a1 le_rfl
      rw [hloop, ha1v']
      congr 1
      exact congrArg _ (funext scheme_octet_eq)
    · simp only [Bool.not_eq_true] at ha
      simp only [ha, Bool.false_eq_true, ↓reduceIte, Bool.false_and]

/-- RFC 9113 section 8.3.1: `request_path` is the shared `requestPath
.http2`. -/
theorem request_path_spec (o : Slice U8) (p0 p1 m0 m1 : Usize) (http : Bool)
    (hp : p0.val ≤ p1.val) (hp1 : p1.val ≤ o.val.length) (hm : m0.val ≤ m1.val)
    (hm1 : m1.val ≤ o.val.length) :
    fictionet_engine_http2.fields.request_path o (p0, p1) (m0, m1) http =
      ok (HttpSemantics.requestPath .http2 http (seg o m0.val m1.val) (seg o p0.val p1.val)) := by
  unfold fictionet_engine_http2.fields.request_path
  show (if p0 = p1 then ok (decide ¬(http = true)) else do
      let i ← p1 - p0
      let i1 ← Slice.index_usize o p0
      if (i = 1#usize) && (i1 = 42#u8)
      then fictionet_engine_http2.fields.is o m0 m1 fictionet_engine_http2.fields.Word.Options
      else do
        let question ← fictionet_engine_http2.fields.find o p0 p1 63#u8
        if i1 != 47#u8 then ok false
        else do
          let b ← fictionet_engine_http2.fields.uri_chars o p0 question
            fictionet_engine_http2.fields.Class.Path
          if b then
            if question = p1 then ok true
            else do
              let i2 ← question + 1#usize
              fictionet_engine_http2.fields.uri_chars o i2 p1 fictionet_engine_http2.fields.Class.Query
          else ok false) = _
  unfold HttpSemantics.requestPath
  by_cases hpe : p0 = p1
  · have hv : p0.val = p1.val := by rw [hpe]
    simp only [hpe]
    rw [← hv, seg_nil o _ _ le_rfl]
    simp [ascii_star]
  · have hlt : p0.val < p1.val := by
      have : p0.val ≠ p1.val := fun h => hpe (UScalar.eq_of_val_eq h)
      omega
    obtain ⟨i, hi, hiv⟩ := usize_sub p1 p0 hp
    have hcons := seg_cons o _ _ hlt hp1
    simp only [hpe, ↓reduceIte, hi, bind_ok, sindex_ok o p0 (by omega)]
    by_cases hstar : p1.val - p0.val = 1 ∧ o.val[p0.val]'(by omega) = 42#u8
    · have hc : (decide (i = 1#usize) && decide (o.val[p0.val]'(by omega) = 42#u8)) = true := by
        have : i = 1#usize := UScalar.eq_of_val_eq (by rw [hiv, hstar.1]; rfl)
        simp [this, hstar.2]
      have hseg : seg o p0.val p1.val = [42#u8] := by
        rw [hcons, seg_nil o (p0.val + 1) p1.val (by omega), hstar.2]
      have hs1 : (seg o p0.val p1.val == HttpSemantics.ascii "*") = true := by rw [hseg, ascii_star]; rfl
      simp only [hc, ↓reduceIte, hs1]
      rw [is_sem o m0 m1 .Options hm hm1]
      simp [wordText]
    · have hc : (decide (i = 1#usize) && decide (o.val[p0.val]'(by omega) = 42#u8)) = false := by
        have : decide (i = 1#usize) = decide (p1.val - p0.val = 1) := by
          rw [decide_eq_decide]; constructor
          · intro h; rw [← hiv, h]; rfl
          · intro h; exact UScalar.eq_of_val_eq (by rw [hiv, h]; rfl)
        rw [this]; exact and_false_of _ _ hstar
      have hnstar : (seg o p0.val p1.val == HttpSemantics.ascii "*") = false := by
        rw [ascii_star, hcons]
        simp only [beq_eq_false_iff_ne, ne_eq, List.cons.injEq, not_and]
        intro h0 h1
        apply hstar
        refine ⟨?_, h0⟩
        have := congrArg List.length h1
        rw [seg_length o _ _ hp1] at this; simp at this; omega
      have hne : (seg o p0.val p1.val).isEmpty = false := by rw [hcons]; rfl
      obtain ⟨q, hq, hfq⟩ := find_spec o p0 p1 63#u8 hp hp1
      have hfq' := hfq
      obtain ⟨hpq, hqp, _, hsep⟩ := hfq
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hnstar, hne, hq, bind_ok, byte63,
        splitFirst_seg o 63#u8 p1.val hp1 _ p0.val q.val le_rfl hfq', byte47]
      by_cases h47 : o.val[p0.val]'(by omega) = 47#u8
      · have hq0 : p0.val < q.val := by
          by_contra hh
          have hqe : q.val = p0.val := by omega
          have := hsep (by omega) (by omega)
          simp only [hqe] at this
          rw [this] at h47; revert h47; decide
        have hhead : (seg o p0.val q.val).head? = some 47#u8 := by
          rw [seg_cons o _ _ hq0 (by omega), h47]; rfl
        simp only [h47, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hhead, beq_self_eq_true,
          Bool.true_and, uri_chars_spec o p0 q .Path hpq (by omega)]
        have hv3 : ((HttpSemantics.Version.http2 != HttpSemantics.Version.http3) = true) := by decide
        simp only [hv3, Bool.true_or, Bool.true_and]
        by_cases hu : HttpSemantics.uriChars (classOf .Path) (seg o p0.val q.val) = true
        · have hu' : HttpSemantics.uriChars (fun b => HttpSemantics.pchar b || b.val == 47)
              (seg o p0.val q.val) = true := hu
          simp only [hu, bind_ok, hu', Bool.true_and]
          by_cases hqe : q = p1
          · have hqv : q.val = p1.val := by rw [hqe]
            simp only [hqe, ↓reduceIte, lt_irrefl, Option.all_none]
          · have hqlt : q.val < p1.val := by
              have : q.val ≠ p1.val := fun h => hqe (UScalar.eq_of_val_eq h)
              omega
            obtain ⟨q1, hq1, hq1v⟩ := usize_add q 1#usize (by scalar_tac)
            have hq1v' : q1.val = q.val + 1 := by rw [hq1v]; simp
            simp only [hqe, ↓reduceIte, hqlt, hq1, bind_ok, Option.all_some,
              uri_chars_spec o q1 p1 .Query (by omega) hp1, hq1v']
            rfl
        · simp only [Bool.not_eq_true] at hu
          have hu' : HttpSemantics.uriChars (fun b => HttpSemantics.pchar b || b.val == 47)
              (seg o p0.val q.val) = false := hu
          simp only [hu, bind_ok, Bool.false_eq_true, ↓reduceIte, hu', Bool.false_and]
      · have hne47 : (o.val[p0.val]'(by omega) != 47#u8) = true := by simpa using h47
        have hhead : ((seg o p0.val q.val).head? == some 47#u8) = false := by
          by_cases hq0 : p0.val < q.val
          · rw [seg_cons o _ _ hq0 (by omega)]; simp [h47]
          · rw [seg_nil o _ _ (by omega)]; rfl
        simp only [hne47, ↓reduceIte, hhead, Bool.false_and]

/-- RFC 9113 section 8.3.1: `http_authority` is the test `requestPseudo`
makes of an http or https ":authority": no "@" and a nonempty host. -/
theorem http_authority_spec (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ o.val.length) (hmax : o.val.length < Usize.max) :
    fictionet_engine_http2.fields.http_authority o a b =
      ok (!(seg o a.val b.val).contains (Wire.byte 64) &&
        (HttpSemantics.hostPort (seg o a.val b.val)).any (fun hp => !hp.1.isEmpty)) := by
  unfold fictionet_engine_http2.fields.http_authority
  obtain ⟨t, ht, hft⟩ := find_spec o a b 64#u8 hab hb
  have hft' := hft
  obtain ⟨hat, htb, hno, hsep⟩ := hft
  rw [byte64]
  simp only [ht, bind_ok]
  by_cases hte : t = b
  · have htv : t.val = b.val := by rw [hte]
    have hnc : (seg o a.val b.val).contains 64#u8 = false := by
      have := seg_no_sep o a.val t.val b.val 64#u8 hft' hb
      rw [htv] at this
      rw [Bool.eq_false_iff]
      intro hc
      rw [List.contains_iff_mem] at hc
      have := this _ hc
      simp at this
    simp only [hte, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hnc, Bool.not_false,
      Bool.true_and]
    obtain ⟨r, hr, hri⟩ := host_port_spec o a b hab hb hmax
    rw [hr, bind_ok]
    generalize HttpSemantics.hostPort (seg o a.val b.val) = q at hri ⊢
    rcases r with _ | ⟨h, p⟩ <;> rcases q with _ | ⟨hs, ps⟩
    · rfl
    · exact (hri : False).elim
    · exact (hri : False).elim
    · obtain ⟨hah, _, hhs, _⟩ := hri
      subst hhs
      show ok (h != a) = ok (!(seg o a.val h.val).isEmpty)
      by_cases hha : h = a
      · have hv : h.val = a.val := by rw [hha]
        simp only [hha, bne_self_eq_false]
        rw [seg_nil o _ _ le_rfl]; rfl
      · have hv : h.val ≠ a.val := fun hh => hha (UScalar.eq_of_val_eq hh)
        have hne : (seg o a.val h.val).isEmpty = false := by
          rw [seg_cons o _ _ (by omega) (by omega)]; rfl
        rw [hne]
        simp [hha]
  · have htlt : t.val < b.val := by
      have : t.val ≠ b.val := fun h => hte (UScalar.eq_of_val_eq h)
      omega
    have hc : (seg o a.val b.val).contains 64#u8 = true := by
      rw [List.contains_iff_mem, seg_split o a.val t.val b.val hat htb, seg_cons o _ _ htlt hb,
        hsep htlt (by omega)]
      simp
    have hne : (t != b) = true := by simpa using hte
    simp only [hne, ↓reduceIte, hc, Bool.not_true, Bool.false_and]

/-! ## `request_pseudo` (RFC 9113 section 8.3.1) -/

theorem marks_tchar :
    HttpSemantics.ascii "!#$%&'*+-.^_`|~" =
      [33#u8, 35#u8, 36#u8, 37#u8, 38#u8, 39#u8, 42#u8, 43#u8, 45#u8, 46#u8, 94#u8, 95#u8,
        96#u8, 124#u8, 126#u8] := by
  decide +kernel

theorem tchar_sem (x : U8) : fictionet_engine_http2.fields.tchar x = ok (HttpSemantics.tchar x) := by
  rw [tchar_spec, tokenByte_nat, HttpSemantics.tchar, marks_tchar]
  congr 1
  rw [Bool.eq_iff_iff]
  simp [HttpSemantics.digit, HttpSemantics.alpha, tcharMark, UScalar.eq_equiv]
  omega

/-- RFC 9110 section 5.6.2: `token` is the shared `fieldName` (1*tchar),
the test `method` makes. -/
theorem token_spec (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ o.val.length) :
    fictionet_engine_http2.fields.token o a b = ok (HttpSemantics.fieldName (seg o a.val b.val)) := by
  unfold fictionet_engine_http2.fields.token HttpSemantics.fieldName
  by_cases hab' : a = b
  · have hv : a.val = b.val := by rw [hab']
    simp only [hab', ↓reduceIte]
    rw [← hv, seg_nil o _ _ le_rfl]; rfl
  · have hlt : a.val < b.val := by
      have : a.val ≠ b.val := fun h => hab' (UScalar.eq_of_val_eq h)
      omega
    have hne : (seg o a.val b.val).isEmpty = false := by rw [seg_cons o _ _ hlt hb]; rfl
    simp only [hab', ↓reduceIte, hne, Bool.not_false, Bool.true_and]
    exact all_loop_spec o b _ HttpSemantics.tchar tchar_sem _ hb
      (fun at0 => by rw [fictionet_engine_http2.fields.token_loop]) _ a le_rfl

theorem absent_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (w : fictionet_engine_http2.fields.Word) :
    fictionet_engine_http2.fields.absent o l w =
      ok (HttpSemantics.evaluatedValues (sems o l) (HttpSemantics.ascii (wordText w))).isEmpty := by
  unfold fictionet_engine_http2.fields.absent
  obtain ⟨r, hr, hri⟩ := evaluated_one_spec o l w
  rw [hr, bind_ok]
  cases r with
  | Absent => simp only [FoundSem] at hri; rw [hri]; rfl
  | One a b => obtain ⟨_, _, h⟩ := hri; rw [h]; rfl
  | Many =>
    simp only [FoundSem] at hri
    rcases hv : HttpSemantics.evaluatedValues (sems o l) (HttpSemantics.ascii (wordText w)) with
      _ | ⟨x, xs⟩
    · rw [hv] at hri; simp at hri
    · rfl

theorem all_evaluated (fs : List HttpSemantics.Field) (n : HttpSemantics.Bytes)
    (r : HttpSemantics.Bytes → Bool) :
    (HttpSemantics.evaluatedValues fs n).all r =
      fs.all (fun f => !HttpSemantics.sameName f.name n || r (HttpSemantics.evaluated f)) := by
  unfold HttpSemantics.evaluatedValues
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    by_cases h : HttpSemantics.sameName f.name n = true
    · simp [h, ih]
    · simp only [Bool.not_eq_true] at h
      simp [h, ih]

/-- Every ":authority" value is a CONNECT authority. -/
theorem authorities_connect_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (hroom : 2 * o.val.length + 2 ≤ Usize.max) :
    fictionet_engine_http2.fields.authorities_connect o l =
      ok ((HttpSemantics.evaluatedValues (sems o l) (HttpSemantics.ascii ":authority")).all
        HttpSemantics.connectAuthority) := by
  unfold fictionet_engine_http2.fields.authorities_connect
  rw [all_evaluated, sems_eq]
  refine all_fields_spec o l _ (fictionet_engine_http2.fields.authorities_connect_loop o l)
    (fun start i h => ?_) (fun start i f i1 hs hi hf hfs h1 h2 h3 hi1 => ?_) _ 0#usize 0#usize
    le_rfl (by simp)
  · rw [fictionet_engine_http2.fields.authorities_connect_loop]
    have hlt : ¬ i < Slice.len l := by
      intro hh; have := (UScalar.lt_equiv _ _).mp hh; simp at this; omega
    simp only [hlt, ↓reduceIte]
  · rw [fictionet_engine_http2.fields.authorities_connect_loop]
    have hlt : i < Slice.len l := (UScalar.lt_equiv _ _).mpr (by simpa using hi)
    have h1' : f.start.val ≤ f.name_end.val := by rw [hfs]; exact h1
    simp only [hlt, ↓reduceIte, hf, bind_ok, same_spec o start f.name_end .Authority h1 (by omega),
      hfs, wordText]
    by_cases hb : HttpSemantics.sameName (seg o start.val f.name_end.val)
        (HttpSemantics.ascii ":authority") = true
    · obtain ⟨s, t, hst, k1, k2, k3⟩ := evaluated_spec o f h1' h2 h3
      rw [hfs] at k3
      simp only [hb, ↓reduceIte, hst, bind_ok, hi1]
      show (do
          let b1 ← fictionet_engine_http2.fields.connect_authority o s t
          if b1 = true then fictionet_engine_http2.fields.authorities_connect_loop o l f.value_end i1
          else ok false) = _
      rw [connect_authority_spec o s t k1 k2 hroom]
      simp only [bind_tc_ok, k3]
      simp only [Bool.not_true, Bool.false_or]
    · simp only [Bool.not_eq_true] at hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, hi1, bind_ok]

/-- The per-value test `requestPseudo` makes of ":authority" outside
CONNECT: an authority, and for http and https one with no userinfo and a
nonempty host. -/
def authorityOk (http : Bool) (a : HttpSemantics.Bytes) : Bool :=
  HttpSemantics.authority a &&
    (!http || (!a.contains (Wire.byte 64) && (HttpSemantics.hostPort a).any (fun hp => !hp.1.isEmpty)))

theorem authorities_valid_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (http : Bool) (hroom : 2 * o.val.length + 2 ≤ Usize.max) :
    fictionet_engine_http2.fields.authorities_valid o l http =
      ok ((HttpSemantics.evaluatedValues (sems o l) (HttpSemantics.ascii ":authority")).all
        (authorityOk http)) := by
  have hmax : o.val.length < Usize.max := by omega
  unfold fictionet_engine_http2.fields.authorities_valid
  rw [all_evaluated, sems_eq]
  refine all_fields_spec o l _ (fictionet_engine_http2.fields.authorities_valid_loop o l http)
    (fun start i h => ?_) (fun start i f i1 hs hi hf hfs h1 h2 h3 hi1 => ?_) _ 0#usize 0#usize
    le_rfl (by simp)
  · rw [fictionet_engine_http2.fields.authorities_valid_loop]
    have hlt : ¬ i < Slice.len l := by
      intro hh; have := (UScalar.lt_equiv _ _).mp hh; simp at this; omega
    simp only [hlt, ↓reduceIte]
  · rw [fictionet_engine_http2.fields.authorities_valid_loop]
    have hlt : i < Slice.len l := (UScalar.lt_equiv _ _).mpr (by simpa using hi)
    have h1' : f.start.val ≤ f.name_end.val := by rw [hfs]; exact h1
    simp only [hlt, ↓reduceIte, hf, bind_ok, same_spec o start f.name_end .Authority h1 (by omega),
      hfs, wordText]
    by_cases hb : HttpSemantics.sameName (seg o start.val f.name_end.val)
        (HttpSemantics.ascii ":authority") = true
    · obtain ⟨s, t, hst, k1, k2, k3⟩ := evaluated_spec o f h1' h2 h3
      rw [hfs] at k3
      simp only [hb, ↓reduceIte, hst, bind_ok, hi1]
      show (do
          let b1 ← fictionet_engine_http2.fields.authority o s t
          if b1 = true then do
            let b2 ← fictionet_engine_http2.fields.http_authority o s t
            if (http && decide ¬b2 = true) = true then ok false
            else fictionet_engine_http2.fields.authorities_valid_loop o l http f.value_end i1
          else ok false) = _
      rw [authority_spec o s t k1 k2 hroom, http_authority_spec o s t k1 k2 hmax]
      simp only [bind_tc_ok, k3]
      simp only [Bool.not_true, Bool.false_or, authorityOk]
      by_cases ha : HttpSemantics.authority (HttpSemantics.evaluated
          ⟨seg o start.val f.name_end.val, seg o f.name_end.val f.value_end.val⟩) = true
      · simp only [ha, ↓reduceIte, Bool.true_and]
        cases http
        · simp
        · split <;> split <;> simp_all
      · simp only [Bool.not_eq_true] at ha
        simp only [ha, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    · simp only [Bool.not_eq_true] at hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, hi1, bind_ok]

theorem all_authorityOk (http : Bool) (l : List HttpSemantics.Bytes) :
    l.all (authorityOk http) =
      (l.all HttpSemantics.authority && (!http || l.all (fun a => !a.contains (Wire.byte 64) &&
        (HttpSemantics.hostPort a).any (fun hp => !hp.1.isEmpty)))) := by
  induction l with
  | nil => cases http <;> rfl
  | cons a l ih =>
    simp only [List.all_cons, ih, authorityOk]
    cases http <;> cases HttpSemantics.authority a <;> simp [Bool.and_assoc, Bool.and_left_comm]

/-- RFC 9113 section 8.3.1: `nonempty_values` tests that no evaluated value
of the word is empty. -/
theorem nonempty_values_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (w : fictionet_engine_http2.fields.Word) :
    fictionet_engine_http2.fields.nonempty_values o l w =
      ok ((HttpSemantics.evaluatedValues (sems o l) (HttpSemantics.ascii (wordText w))).all
        (fun a => !a.isEmpty)) := by
  unfold fictionet_engine_http2.fields.nonempty_values
  rw [all_evaluated, sems_eq]
  refine all_fields_spec o l _ (fictionet_engine_http2.fields.nonempty_values_loop o l w)
    (fun start i h => ?_) (fun start i f i1 hs hi hf hfs h1 h2 h3 hi1 => ?_) _ 0#usize 0#usize
    le_rfl (by simp)
  · rw [fictionet_engine_http2.fields.nonempty_values_loop]
    have hlt : ¬ i < Slice.len l := by
      intro hh; have := (UScalar.lt_equiv _ _).mp hh; simp at this; omega
    simp only [hlt, ↓reduceIte]
  · rw [fictionet_engine_http2.fields.nonempty_values_loop]
    have hlt : i < Slice.len l := (UScalar.lt_equiv _ _).mpr (by simpa using hi)
    have h1' : f.start.val ≤ f.name_end.val := by rw [hfs]; exact h1
    simp only [hlt, ↓reduceIte, hf, bind_ok, same_spec o start f.name_end w h1 (by omega), hfs]
    by_cases hb : HttpSemantics.sameName (seg o start.val f.name_end.val)
        (HttpSemantics.ascii (wordText w)) = true
    · obtain ⟨s, t, hst, k1, k2, k3⟩ := evaluated_spec o f h1' h2 h3
      rw [hfs] at k3
      simp only [hb, ↓reduceIte, hst, bind_ok, hi1, Bool.not_true, Bool.false_or, ← k3]
      by_cases hts : s = t
      · subst hts
        rw [seg_nil o _ _ le_rfl]
        simp
      · have hlt' : s.val < t.val := by
          have : s.val ≠ t.val := fun hh => hts (UScalar.eq_of_val_eq hh)
          omega
        have hne : (seg o s.val t.val).isEmpty = false := by rw [seg_cons o _ _ hlt' k2]; rfl
        simp [hts, hne]
    · simp only [Bool.not_eq_true] at hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, hi1, bind_ok]

/-- The values of a name, when `evaluated_one` found more than one. -/
theorem many_values (vs : List HttpSemantics.Bytes) (h : 2 ≤ vs.length) :
    ∃ x y r, vs = x :: y :: r := by
  rcases vs with _ | ⟨x, _ | ⟨y, r⟩⟩
  · simp at h
  · simp at h
  · exact ⟨x, y, r, rfl⟩

/-- RFC 9113 section 8.3.1: `request_pseudo` is the shared `requestPseudo`
for HTTP/2, with no other scheme that requires an authority. -/
theorem request_pseudo_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (hroom : 2 * o.val.length + 2 ≤ Usize.max) :
    fictionet_engine_http2.fields.request_pseudo o l =
      ok (HttpSemantics.requestPseudo .http2 (fun _ => false) (sems o l)) := by
  unfold fictionet_engine_http2.fields.request_pseudo HttpSemantics.requestPseudo
  obtain ⟨rm, hrm, hrmi⟩ := evaluated_one_spec o l .Method
  simp only [wordText] at hrmi
  rw [hrm, bind_ok]
  cases rm with
  | Absent => simp only [FoundSem] at hrmi; simp only [hrmi]
  | Many =>
    simp only [FoundSem] at hrmi
    obtain ⟨x, y, r, hv⟩ := many_values _ hrmi
    simp only [hv]
  | One m0 m1 =>
    obtain ⟨hm, hm1, hv⟩ := hrmi
    simp only [hv]
    rw [is_sem o m0 m1 .Connect hm hm1]
    simp only [bind_ok, wordText]
    by_cases hc : (seg o m0.val m1.val == HttpSemantics.ascii "CONNECT") = true
    · simp only [hc, ↓reduceIte, absent_spec, authorities_connect_spec o l hroom, bind_ok, wordText,
        decide_not, Bool.decide_eq_true]
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨rs, hrs, hrsi⟩ := evaluated_one_spec o l .Scheme
      simp only [wordText] at hrsi
      simp only [hrs, bind_ok]
      cases rs with
      | Absent => simp only [FoundSem] at hrsi; simp only [hrsi]
      | Many =>
        simp only [FoundSem] at hrsi
        obtain ⟨x, y, r, hv⟩ := many_values _ hrsi
        simp only [hv]
      | One s0 s1 =>
        obtain ⟨hs, hs1, hvs⟩ := hrsi
        obtain ⟨rp, hrp, hrpi⟩ := evaluated_one_spec o l .Path
        simp only [wordText] at hrpi
        simp only [hrp, bind_ok]
        cases rp with
        | Absent => simp only [FoundSem] at hrpi; simp only [hvs, hrpi]
        | Many =>
          simp only [FoundSem] at hrpi
          obtain ⟨x, y, r, hv⟩ := many_values _ hrpi
          simp only [hvs, hv]
        | One p0 p1 =>
          obtain ⟨hp, hp1, hvp⟩ := hrpi
          simp only [hvs, hvp, same_spec o s0 s1 .Http hs hs1, same_spec o s0 s1 .Https hs hs1,
            token_spec o m0 m1 hm hm1, scheme_spec o s0 s1 hs hs1, bind_ok, wordText]
          have hhttp : (HttpSemantics.sameName (seg o s0.val s1.val) (HttpSemantics.ascii "http") ||
              HttpSemantics.sameName (seg o s0.val s1.val) (HttpSemantics.ascii "https")) =
              HttpSemantics.httpScheme (seg o s0.val s1.val) := rfl
          rw [hhttp]
          simp only [HttpSemantics.method]
          by_cases hms : (HttpSemantics.fieldName (seg o m0.val m1.val) &&
              HttpSemantics.scheme (seg o s0.val s1.val)) = true
          · simp only [hms, ↓reduceIte, request_path_spec o p0 p1 m0 m1 _ hp hp1 hm hm1, bind_ok]
            by_cases hpath : HttpSemantics.requestPath .http2
                (HttpSemantics.httpScheme (seg o s0.val s1.val)) (seg o m0.val m1.val)
                (seg o p0.val p1.val) = true
            · simp only [hpath, ↓reduceIte, authorities_valid_spec o l _ hroom, bind_ok,
                absent_spec, nonempty_values_spec, wordText, Bool.true_and]
              -- Past the authorities' grammar, http and https need an
              -- ":authority" or a Host, neither empty (RFC 9113 section
              -- 8.3.1); HTTP/2 does not compare the two here.
              rw [all_authorityOk]
              have h23 : (HttpSemantics.Version.http2 != HttpSemantics.Version.http3) = true := by
                decide
              have he : ∀ l : List HttpSemantics.Bytes, decide (l = []) = l.isEmpty := fun l => by
                cases l <;> rfl
              cases hH : HttpSemantics.httpScheme (seg o s0.val s1.val) <;>
                cases hA : (HttpSemantics.evaluatedValues (sems o l)
                  (HttpSemantics.ascii ":authority")).all HttpSemantics.authority <;>
                cases hB : (HttpSemantics.evaluatedValues (sems o l)
                  (HttpSemantics.ascii ":authority")).all (fun a => !a.contains (Wire.byte 64) &&
                    (HttpSemantics.hostPort a).any (fun hp => !hp.1.isEmpty)) <;>
                simp [HttpSemantics.authorityMandatory, hH, h23]
              all_goals simp only [he]
            · simp only [Bool.not_eq_true] at hpath
              simp [hpath]
          · simp only [Bool.not_eq_true] at hms
            simp only [hms, Bool.false_eq_true, ↓reduceIte, Bool.false_and]

/-- RFC 9113 sections 8.2 and 8.3.1: on a request, `section_valid` is the
shared `sectionValid .http2 .request` with no extension fields and no other
scheme that requires an authority. `hroom` bounds the octets for the IPv6
piece sum; the field octets of one `sendHeaders` are at most the output
budget (2^28).
-/
theorem section_valid_request_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (hroom : 2 * o.val.length + 2 ≤ Usize.max)
    (hv : (Http2EngineClassify.fieldsOf o l).all Http2Spec.Interface.fieldValid = true) :
    fictionet_engine_http2.fields.section_valid o l .Request =
      ok (HttpSemantics.sectionValid .http2 .request (fun _ => false) (fun _ => false)
        (sems o l)) := by
  rw [section_valid_request o l (by omega) hv _ (request_pseudo_spec o l hroom)]
  rfl

#print axioms allowed_spec
#print axioms uri_chars_spec
#print axioms all_in_spec
#print axioms decimal_below_spec
#print axioms dec_octet_spec
#print axioms h16_spec
#print axioms ipv4_spec
#print axioms splitFirst_seg
#print axioms ipv6_pieces_spec
#print axioms ipv6_spec
#print axioms ipv_future_spec
#print axioms host_spec
#print axioms host_port_spec
#print axioms authority_spec
#print axioms connect_authority_spec
#print axioms scheme_spec
#print axioms request_path_spec
#print axioms http_authority_spec
#print axioms token_spec
#print axioms authorities_connect_spec
#print axioms authorities_valid_spec
#print axioms request_pseudo_spec
#print axioms section_valid_request_spec

end Http2EngineUri
