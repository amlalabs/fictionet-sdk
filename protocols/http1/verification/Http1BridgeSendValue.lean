import FictionetProtoHttp1
import Http1BridgeClass
import Http1BridgeSendCursor

/-! # Bridge: `send.rs`, `semi` and `value`

`Cursor::semi` and `Cursor::value` against the reference scanners: a ";" with
the whitespace around it, and `token / quoted-string` (`scanTokenOrQuoted`,
`scanQuoted`). A cursor that the reference reads to some rest stops at a
position whose spec octets are that rest. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes specByte_eq_iff by_octet if_t if_f)

namespace Http1Bridge

/-! ## Runs and positions -/

theorem drop_run (p : Http1Spec.Byte → Bool) (s : Http1Spec.Bytes) :
    s.drop (s.takeWhile p).length = s.dropWhile p := by
  have h := congrArg (List.drop (s.takeWhile p).length)
    (List.takeWhile_append_dropWhile (p := p) (l := s))
  rw [List.drop_left] at h
  exact h.symm

theorem sAt_add (bytes : Slice U8) (p k : Nat) : sAt bytes (p + k) = (sAt bytes p).drop k := by
  simp only [sAt, Http1ChunkLine.specBytes_drop, List.drop_drop]

/-- After a run from `p`, the octets left are those the reference drops to. -/
theorem sAt_run (bytes : Slice U8) (p : Nat) (P : Http1Spec.Byte → Bool) :
    sAt bytes (p + ((sAt bytes p).takeWhile P).length) = (sAt bytes p).dropWhile P := by
  rw [sAt_add, drop_run]

theorem run_le (bytes : Slice U8) (p : Nat) (hp : p ≤ bytes.val.length) (P : Http1Spec.Byte → Bool) :
    p + ((sAt bytes p).takeWhile P).length ≤ bytes.val.length := by
  have h : ((sAt bytes p).takeWhile P).length ≤ (sAt bytes p).length :=
    List.IsPrefix.length_le (List.takeWhile_prefix _)
  have hl : (sAt bytes p).length = bytes.val.length - p := by
    simp only [sAt, Http1ChunkLine.specBytes_length, List.length_drop]
  rw [hl] at h
  omega

/-- A position inside the slice is the end exactly when nothing is left. -/
theorem at_end_iff (bytes : Slice U8) (p : Nat) (hp : p ≤ bytes.val.length) :
    p = bytes.val.length ↔ sAt bytes p = [] := by
  simp only [sAt, Http1ChunkLine.specBytes_nil, List.drop_eq_nil_iff]
  omega

/-! ## Octet tests as the translation writes them -/

theorem lit16 (b k : U8) :
    ((UScalar.cast .U16 b : U16) = UScalar.cast .U16 k) ↔ specByte b = specByte k := by
  rw [cast16_eq_iff, specByte_eq_iff]

/-- The `qdtext` test of `Cursor::value` (reached only off a DQUOTE). -/
theorem qd16 (b : U8) :
    (decide ((UScalar.cast .U16 b : U16) = 9#u16) ||
      ((decide ((UScalar.cast .U16 b : U16) ≥ 32#u16) &&
        ((UScalar.cast .U16 b : U16) != 127#u16)) &&
        ((UScalar.cast .U16 b : U16) != (UScalar.cast .U16 92#u8 : U16)))) =
      (Http1Spec.isQdtext (specByte b) || specByte b == Http1Spec.bDQUOTE) :=
  by_octet (fun b => decide ((UScalar.cast .U16 b : U16) = 9#u16) ||
      ((decide ((UScalar.cast .U16 b : U16) ≥ 32#u16) &&
        ((UScalar.cast .U16 b : U16) != 127#u16)) &&
        ((UScalar.cast .U16 b : U16) != (UScalar.cast .U16 92#u8 : U16))))
    (fun x => Http1Spec.isQdtext x || x == Http1Spec.bDQUOTE) (by decide +kernel) b

/-- The quoted-pair test of `Cursor::value` on an octet inside the slice. -/
theorem qp16 (b : U8) :
    (decide ((UScalar.cast .U16 b : U16) < 256#u16) &&
      (decide ((UScalar.cast .U16 b : U16) = 9#u16) ||
        (decide ((UScalar.cast .U16 b : U16) ≥ 32#u16) &&
          ((UScalar.cast .U16 b : U16) != 127#u16)))) =
      Http1Spec.isQuotedPairChar (specByte b) :=
  by_octet (fun b => decide ((UScalar.cast .U16 b : U16) < 256#u16) &&
      (decide ((UScalar.cast .U16 b : U16) = 9#u16) ||
        (decide ((UScalar.cast .U16 b : U16) ≥ 32#u16) &&
          ((UScalar.cast .U16 b : U16) != 127#u16))))
    Http1Spec.isQuotedPairChar (by decide +kernel) b

/-! ## `value`, the quoted-string loop -/

theorem value_loop_stop (i : Usize) (bytes : Slice U8) (closed : Bool) :
    http1.send.Cursor.value_loop i bytes closed false = ok (i, closed) := by
  rw [http1.send.Cursor.value_loop]
  simp

/-! ### `scanQuoted` one octet at a time -/

theorem sq_nil : Http1Spec.Ref.scanQuoted [] = none := by
  conv_lhs => unfold Http1Spec.Ref.scanQuoted

theorem sq_quote (x : Http1Spec.Byte) (r : Http1Spec.Bytes) (hq : x = Http1Spec.bDQUOTE) :
    Http1Spec.Ref.scanQuoted (x :: r) = some ([], r) := by
  conv_lhs => unfold Http1Spec.Ref.scanQuoted
  simp [hq]

theorem sq_bs_nil (x : Http1Spec.Byte) (hb : x = Http1Spec.bBackslash) :
    Http1Spec.Ref.scanQuoted [x] = none := by
  conv_lhs => unfold Http1Spec.Ref.scanQuoted
  simp [hb, show Http1Spec.bBackslash ≠ Http1Spec.bDQUOTE by decide]

theorem sq_bs_cons (x y : Http1Spec.Byte) (r : Http1Spec.Bytes)
    (hb : x = Http1Spec.bBackslash) :
    Http1Spec.Ref.scanQuoted (x :: y :: r) =
      if Http1Spec.isQuotedPairChar y then
        (Http1Spec.Ref.scanQuoted r).map (fun p => (y :: p.1, p.2))
      else none := by
  conv_lhs => unfold Http1Spec.Ref.scanQuoted
  simp [hb, show Http1Spec.bBackslash ≠ Http1Spec.bDQUOTE by decide]

theorem sq_plain (x : Http1Spec.Byte) (r : Http1Spec.Bytes) (hq : x ≠ Http1Spec.bDQUOTE)
    (hb : x ≠ Http1Spec.bBackslash) :
    Http1Spec.Ref.scanQuoted (x :: r) =
      if Http1Spec.isQdtext x then (Http1Spec.Ref.scanQuoted r).map (fun p => (x :: p.1, p.2))
      else none := by
  conv_lhs => unfold Http1Spec.Ref.scanQuoted
  simp [hq, hb]

/-- The rest after a quoted body read one octet further on is the same rest. -/
theorem sq_map_rest {y : Http1Spec.Byte} {s v rest : Http1Spec.Bytes}
    (h : (Http1Spec.Ref.scanQuoted s).map (fun p => (y :: p.1, p.2)) = some (v, rest)) :
    ∃ v', Http1Spec.Ref.scanQuoted s = some (v', rest) := by
  cases hs : Http1Spec.Ref.scanQuoted s with
  | none => rw [hs] at h; cases h
  | some p =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨p.1, by rw [← h.2]⟩

/-- The loop after an opening DQUOTE reads the quoted body as `scanQuoted` does. -/
theorem value_loop_spec (bytes : Slice U8) :
    ∀ (k : Nat) (i : Usize), i.val ≤ bytes.val.length → bytes.val.length - i.val = k →
      ∃ j cl, http1.send.Cursor.value_loop i bytes false true = ok (j, cl) ∧
        cl = (Http1Spec.Ref.scanQuoted (sAt bytes i.val)).isSome ∧
        ∀ v rest, Http1Spec.Ref.scanQuoted (sAt bytes i.val) = some (v, rest) →
          j.val ≤ bytes.val.length ∧ sAt bytes j.val = rest := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i hi hk
  have hmax := len_le_max bytes
  by_cases hlt : i.val < bytes.val.length
  · have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      wadd_val _ _ (by simp; omega)
    rw [http1.send.Cursor.value_loop]
    have hc : (decide (i < Slice.len bytes) && true) = true := by
      simp only [Bool.and_true, decide_eq_true_eq]
      exact (lt_len_iff _ _).mpr hlt
    rw [if_t hc]
    simp only [at_lt bytes i hlt, bind_ok, lift]
    rw [sAt_cons bytes _ hlt]
    generalize hx : bytes.val[i.val]'hlt = x
    by_cases hq : specByte x = Http1Spec.bDQUOTE
    · rw [if_t ((lit16 _ _).mpr (by rw [hq]; decide)), value_loop_stop, sq_quote _ _ hq]
      refine ⟨_, _, rfl, rfl, ?_⟩
      intro v rest h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [hi1, ← h.2]
      exact ⟨by omega, rfl⟩
    · rw [if_f (fun h => hq (by rw [(lit16 _ _).mp h]; decide))]
      by_cases hb : specByte x = Http1Spec.bBackslash
      · rw [if_t ((lit16 _ _).mpr (by rw [hb]; decide))]
        by_cases hlt1 : i.val + 1 < bytes.val.length
        · have hi2 : (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add i 1#usize)
              1#usize).val = i.val + 1 + 1 := by
            rw [wadd_val _ _ (by rw [hi1]; simp; omega), hi1]
            simp
          have hlt1' : (core.num.Usize.wrapping_add i 1#usize).val < bytes.val.length := by
            rw [hi1]; exact hlt1
          rw [at_lt bytes _ hlt1']
          simp only [bind_ok]
          rw [sAt_cons bytes _ hlt1, sq_bs_cons _ _ _ hb]
          have hy : bytes.val[(core.num.Usize.wrapping_add i 1#usize).val]'hlt1'
              = bytes.val[i.val + 1]'hlt1 := by simp only [hi1]
          rw [hy, qp16]
          cases hp : Http1Spec.isQuotedPairChar (specByte (bytes.val[i.val + 1]'hlt1)) with
          | false =>
            rw [value_loop_stop]
            refine ⟨_, _, rfl, rfl, ?_⟩
            intro v rest h
            simp at h
          | true =>
            obtain ⟨j, cl, hj, hcl, hrest⟩ := ih (bytes.val.length - (i.val + 1 + 1)) (by omega)
              (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add i 1#usize) 1#usize)
              (by rw [hi2]; omega) (by rw [hi2])
            rw [hi2] at hcl hrest
            refine ⟨j, cl, hj, ?_, ?_⟩
            · rw [hcl]
              simp
            · intro v rest h
              simp only [↓reduceIte] at h
              obtain ⟨v', h1⟩ := sq_map_rest h
              exact hrest v' rest h1
        · have hge : bytes.val.length ≤ (core.num.Usize.wrapping_add i 1#usize).val := by
            rw [hi1]; omega
          rw [at_ge bytes _ hge]
          simp only [bind_ok]
          have hnil : sAt bytes (i.val + 1) = [] := sAt_ge bytes _ (by omega)
          rw [hnil, sq_bs_nil _ hb]
          have h256 : (decide ((256#u16 : U16) < 256#u16) &&
              (decide ((256#u16 : U16) = 9#u16) ||
                (decide ((256#u16 : U16) ≥ 32#u16) && ((256#u16 : U16) != 127#u16)))) = false := by
            decide
          rw [h256, value_loop_stop]
          refine ⟨_, _, rfl, rfl, ?_⟩
          intro v rest h
          cases h
      · rw [if_f (fun h => hb (by rw [(lit16 _ _).mp h]; decide))]
        rw [qd16, sq_plain _ _ hq hb]
        have hxq : (specByte x == Http1Spec.bDQUOTE) = false := by simp [hq]
        rw [hxq, Bool.or_false]
        cases hd : Http1Spec.isQdtext (specByte x) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [value_loop_stop]
          refine ⟨_, _, rfl, rfl, ?_⟩
          intro v rest h
          cases h
        | true =>
          simp only [↓reduceIte]
          obtain ⟨j, cl, hj, hcl, hrest⟩ := ih (bytes.val.length - (i.val + 1)) (by omega)
            (core.num.Usize.wrapping_add i 1#usize) (by rw [hi1]; omega) (by rw [hi1])
          rw [hi1] at hcl hrest
          refine ⟨j, cl, hj, ?_, ?_⟩
          · rw [hcl]
            simp
          · intro v rest h
            obtain ⟨v', h1⟩ := sq_map_rest h
            exact hrest v' rest h1
  · have hge : bytes.val.length ≤ i.val := by omega
    rw [http1.send.Cursor.value_loop]
    have hc : (decide (i < Slice.len bytes) && true) = false := by
      simp only [Bool.and_true, decide_eq_false_iff_not]
      exact fun h => hlt ((lt_len_iff _ _).mp h)
    rw [if_f (by rw [hc]; decide)]
    rw [sAt_ge bytes _ hge, sq_nil]
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro v rest h
    cases h

/-! ## `value` -/

/-- Off a DQUOTE, `token / quoted-string` is the tchar run, when it is not empty. -/
theorem stq_plain (s : Http1Spec.Bytes)
    (h : ∀ x r, s = x :: r → x ≠ Http1Spec.bDQUOTE) :
    Http1Spec.Ref.scanTokenOrQuoted s =
      if (s.takeWhile Http1Spec.isTchar).isEmpty then none
      else some (s.takeWhile Http1Spec.isTchar, s.dropWhile Http1Spec.isTchar) := by
  cases s with
  | nil => rfl
  | cons x r =>
    have hx : (x == Http1Spec.bDQUOTE) = false := by simp [h x r rfl]
    rw [Http1Spec.Ref.scanTokenOrQuoted]
    simp only [hx, Bool.false_eq_true, ↓reduceIte,
      Http1Spec.Ref.scanToken]
    split_ifs with hc <;> simp [hc]

/-- `t.end != t.start` for the run a cursor read. -/
theorem bne_run (e a : Usize) (k : Nat) (h : e.val = a.val + k) : (e != a) = decide (k ≠ 0) := by
  by_cases hk : k = 0
  · have : e = a := UScalar.eq_of_val_eq (by omega)
    simp [this, hk]
  · have : e ≠ a := fun h' => hk (by rw [h'] at h; omega)
    simp [this, hk]

/-- The token branch of `Cursor::value`. -/
theorem value_token (c : http1.send.Cursor) (bytes : Slice U8) (hc : c.at.val ≤ bytes.val.length)
    (e : Usize) (hev : e.val = c.at.val + ((sAt bytes c.at.val).takeWhile Http1Spec.isTchar).length)
    (hplain : ∀ x r, sAt bytes c.at.val = x :: r → x ≠ Http1Spec.bDQUOTE) :
    (e != c.at) = (Http1Spec.Ref.scanTokenOrQuoted (sAt bytes c.at.val)).isSome ∧
      ∀ v rest, Http1Spec.Ref.scanTokenOrQuoted (sAt bytes c.at.val) = some (v, rest) →
        e.val ≤ bytes.val.length ∧ sAt bytes e.val = rest := by
  rw [stq_plain _ hplain, bne_run e c.at _ hev]
  constructor
  · cases hw : ((sAt bytes c.at.val).takeWhile Http1Spec.isTchar) with
    | nil => simp
    | cons y t => simp
  · intro v rest h
    cases hw : ((sAt bytes c.at.val).takeWhile Http1Spec.isTchar).isEmpty with
    | true => simp [hw] at h
    | false =>
      simp only [hw, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rw [hev, sAt_run, ← h.2]
      exact ⟨run_le bytes _ hc _, rfl⟩

/-- `Cursor::value`: `token / quoted-string` from the position, as
`scanTokenOrQuoted` reads it. -/
theorem value_spec (c : http1.send.Cursor) (bytes : Slice U8) (hc : c.at.val ≤ bytes.val.length) :
    ∃ good c', http1.send.Cursor.value c bytes = ok (good, c') ∧
      good = (Http1Spec.Ref.scanTokenOrQuoted (sAt bytes c.at.val)).isSome ∧
      ∀ v rest, Http1Spec.Ref.scanTokenOrQuoted (sAt bytes c.at.val) = some (v, rest) →
        c'.at.val ≤ bytes.val.length ∧ sAt bytes c'.at.val = rest := by
  have hmax := len_le_max bytes
  obtain ⟨e, he, hev⟩ := token_spec c bytes
  unfold http1.send.Cursor.value
  by_cases hlt : c.at.val < bytes.val.length
  · rw [at_lt bytes c.at hlt]
    simp only [bind_ok, lift]
    have hs := sAt_cons bytes _ hlt
    generalize hx : bytes.val[c.at.val]'hlt = x at hs
    by_cases hq : specByte x = Http1Spec.bDQUOTE
    · have hn : ¬ ((UScalar.cast .U16 x : U16) != UScalar.cast .U16 34#u8) = true := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not]
        exact (lit16 _ _).mpr (by rw [hq]; decide)
      rw [if_f hn]
      have hi1 : (core.num.Usize.wrapping_add c.at 1#usize).val = c.at.val + 1 :=
        wadd_val _ _ (by simp; omega)
      obtain ⟨j, cl, hj, hcl, hrest⟩ := value_loop_spec bytes _
        (core.num.Usize.wrapping_add c.at 1#usize) (by rw [hi1]; omega) rfl
      rw [hi1] at hcl hrest
      rw [hj]
      simp only [bind_ok]
      have hsq : Http1Spec.Ref.scanTokenOrQuoted (sAt bytes c.at.val) =
          Http1Spec.Ref.scanQuoted (sAt bytes (c.at.val + 1)) := by
        rw [hs]
        rw [Http1Spec.Ref.scanTokenOrQuoted]
        simp [hq]
      refine ⟨cl, { «at» := j }, rfl, ?_, ?_⟩
      · rw [hsq, hcl]
      · intro v rest h
        rw [hsq] at h
        exact hrest v rest h
    · have hn : ((UScalar.cast .U16 x : U16) != UScalar.cast .U16 34#u8) = true := by
        simp only [bne_iff_ne, ne_eq]
        exact fun h => hq (by rw [(lit16 _ _).mp h]; decide)
      rw [if_t hn, he]
      simp only [bind_ok]
      have hplain : ∀ y r, sAt bytes c.at.val = y :: r → y ≠ Http1Spec.bDQUOTE := by
        intro y r h
        rw [hs] at h
        simp only [List.cons.injEq] at h
        rw [← h.1]
        exact hq
      exact ⟨_, _, rfl, value_token c bytes hc e hev hplain⟩
  · have hge : bytes.val.length ≤ c.at.val := by omega
    rw [at_ge bytes c.at hge]
    simp only [bind_ok, lift]
    have hn : ((256#u16 : U16) != UScalar.cast .U16 34#u8) = true := by decide
    rw [if_t hn, he]
    simp only [bind_ok]
    have hplain : ∀ y r, sAt bytes c.at.val = y :: r → y ≠ Http1Spec.bDQUOTE := by
      intro y r h
      rw [sAt_ge bytes _ hge] at h
      cases h
    exact ⟨_, _, rfl, value_token c bytes hc e hev hplain⟩

#print axioms value_loop_spec
#print axioms value_spec

end Http1Bridge
