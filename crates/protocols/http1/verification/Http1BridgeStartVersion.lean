import FictionetProtoHttp1
import Http1BridgeClass
import Http1BridgeUri
import Http1BridgeIpDecimal
import Http1Reference.StatusLine

/-! # Bridge: `start.rs`, the HTTP-version and the status-line

One theorem per translated function. Each says the function returns `ok`
and that what it returns, read as the spec's values, is what the reference
function gives:

* `http_version_spec`: `start::http_version` at `from` is the reference's
  `parseVersion` on the eight octets there.
* `version_tail_spec`: `start::version_tail` is `SP HTTP-version` to the end
  of the line.
* `at_least_11_spec`, `is_10_spec`: `Version.atLeast11` and `http10`.
* `status_line_spec`: `start::status_line` is the reference's
  `parseStatusLine`, when `clean` says what its documentation says: every
  octet of the line is HTAB, SP, VCHAR or obs-text. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes octet_specByte if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge

/-! ## Positions -/

theorem usize_max_ge : 4294967295 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

/-- A small step past the largest position wraps to below where it started. -/
theorem wadd_wrap (a b : Usize) (hb : b.val ≤ 16) (h : Usize.max < a.val + b.val) :
    (core.num.Usize.wrapping_add a b).val < a.val := by
  have ha : a.val ≤ Usize.max := by scalar_tac
  have hm := usize_max_ge
  rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_UScalarTyUsize, usize_size]
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem u8v : (8#usize : Usize).val = 8 := by simp
theorem u9v : (9#usize : Usize).val = 9 := by simp
theorem u10v : (10#usize : Usize).val = 10 := by simp
theorem u11v : (11#usize : Usize).val = 11 := by simp
theorem u12v : (12#usize : Usize).val = 12 := by simp
theorem u13v : (13#usize : Usize).val = 13 := by simp

theorem specBytes_inj {a b : List U8} (h : specBytes a = specBytes b) : a = b :=
  (List.map_injective_iff.mpr (fun _ _ e => Http1ChunkLine.specByte_inj e)) h

theorem range_eq_take (l : List U8) (frm k : Nat) (h : frm + k ≤ l.length) :
    range l frm (frm + k) = (l.drop frm).take k := by
  unfold range
  rw [ite_eq_left ⟨by omega, h⟩, List.drop_take]
  congr 1
  omega

/-- A range that is not empty was taken whole: its end is inside the list and
its length is the difference. -/
theorem range_ne_nil {l : List U8} {frm stop : Nat} (h : range l frm stop ≠ []) :
    frm ≤ stop ∧ stop ≤ l.length ∧ (range l frm stop).length = stop - frm := by
  unfold range at h ⊢
  split at h
  · rename_i hc
    rw [ite_eq_left hc]
    refine ⟨hc.1, hc.2, ?_⟩
    simp only [List.length_drop, List.length_take]
    omega
  · exact absurd rfl h

/-! ## HTTP-version on the reference side -/

theorem parseVersion_length {s : Http1Spec.Bytes} {v : Http1Spec.Version}
    (h : parseVersion s = some v) : s.length = 8 := by
  obtain ⟨-, hr⟩ := (parseVersion_iff _ _).mp h
  rw [← hr, version_render]
  rfl

theorem parseVersion_take5 {s : Http1Spec.Bytes} {v : Http1Spec.Version}
    (h : parseVersion s = some v) : s.take 5 = [0x48, 0x54, 0x54, 0x50, 0x2F] := by
  obtain ⟨-, hr⟩ := (parseVersion_iff _ _).mp h
  rw [← hr, version_render]
  rfl

theorem cons8_inj {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Http1Spec.Byte}
    (h : [a0, a1, a2, a3, a4, a5, a6, a7] = [b0, b1, b2, b3, b4, b5, b6, b7]) :
    a5 = b5 ∧ a6 = b6 ∧ a7 = b7 := by
  obtain ⟨-, h⟩ := List.cons.inj h
  obtain ⟨-, h⟩ := List.cons.inj h
  obtain ⟨-, h⟩ := List.cons.inj h
  obtain ⟨-, h⟩ := List.cons.inj h
  obtain ⟨-, h⟩ := List.cons.inj h
  obtain ⟨h5, h⟩ := List.cons.inj h
  obtain ⟨h6, h⟩ := List.cons.inj h
  obtain ⟨h7, -⟩ := List.cons.inj h
  exact ⟨h5, h6, h7⟩

/-- `parseVersion` on eight octets that start "HTTP/". -/
theorem parseVersion_http (a d b : Http1Spec.Byte) :
    parseVersion [0x48, 0x54, 0x54, 0x50, 0x2F, a, d, b] =
      if d = bDot ∧ isDigit a = true ∧ isDigit b = true then some ⟨digitVal a, digitVal b⟩
      else none := by
  split
  · rename_i h
    obtain ⟨rfl, ha, hb⟩ := h
    obtain ⟨ha1, ha2⟩ := digit_dec ha
    obtain ⟨hb1, hb2⟩ := digit_dec hb
    rw [parseVersion_iff]
    refine ⟨⟨ha1, hb1⟩, ?_⟩
    rw [version_render]
    simp only [ha2, hb2]
  · rename_i h
    cases hp : parseVersion [0x48, 0x54, 0x54, 0x50, 0x2F, a, d, b] with
    | none => rfl
    | some v =>
      exfalso
      obtain ⟨⟨hM, hm⟩, hr⟩ := (parseVersion_iff _ _).mp hp
      rw [version_render] at hr
      obtain ⟨h5, h6, h7⟩ := cons8_inj hr
      apply h
      refine ⟨h6.symm, ?_, ?_⟩
      · rw [← h5]
        exact (digit_enc (Nat.lt_succ_of_le hM)).1
      · rw [← h7]
        exact (digit_enc (Nat.lt_succ_of_le hm)).1

/-! ## HTTP-version -/

/-- The spec version a translated `Version` stands for. -/
def viewVersion (v : http1.start.Version) : Http1Spec.Version := ⟨v.major.val, v.minor.val⟩

theorem lit_http :
    (Array.to_slice (Array.make 5#usize [72#u8, 84#u8, 84#u8, 80#u8, 47#u8])).val =
      [72#u8, 84#u8, 84#u8, 80#u8, 47#u8] := rfl

theorem specBytes_http :
    specBytes [72#u8, 84#u8, 84#u8, 80#u8, 47#u8] = [0x48, 0x54, 0x54, 0x50, 0x2F] := by
  decide

theorem specByte_46 : specByte 46#u8 = bDot := by decide

theorem specByte_32 : specByte 32#u8 = bSP := by decide

/-- A DIGIT less "0" is its value. -/
theorem wsub48 (a : U8) (h : isDigit (specByte a) = true) :
    (core.num.U8.wrapping_sub a 48#u8).val = digitVal (specByte a) := by
  obtain ⟨h1, h2⟩ := digit_bounds a h
  unfold digitVal
  rw [specByte_val, core.num.U8.wrapping_sub_val_eq]
  norm_num [U8.size, U8.numBits]
  omega

theorem cast46_ne (a : U8) :
    ((UScalar.cast .U16 a : U16) != UScalar.cast .U16 46#u8) = !(specByte a == bDot) := by
  rw [← specByte_46]
  by_cases h : a = 46#u8
  · subst h
    simp
  · have h1 : ((UScalar.cast .U16 a : U16) != UScalar.cast .U16 46#u8) = true := by
      simp only [bne_iff_ne, ne_eq, cast16_eq_iff]
      exact h
    have h2 : (specByte a == specByte 46#u8) = false := by
      rw [beq_eq_false_iff_ne]
      exact fun e => h (Http1ChunkLine.specByte_inj e)
    rw [h1, h2]
    rfl

theorem cast32_ne (a : U8) :
    ((UScalar.cast .U16 a : U16) != UScalar.cast .U16 32#u8) = !(specByte a == bSP) := by
  rw [← specByte_32]
  by_cases h : a = 32#u8
  · subst h
    simp
  · have h1 : ((UScalar.cast .U16 a : U16) != UScalar.cast .U16 32#u8) = true := by
      simp only [bne_iff_ne, ne_eq, cast16_eq_iff]
      exact h
    have h2 : (specByte a == specByte 32#u8) = false := by
      rw [beq_eq_false_iff_ne]
      exact fun e => h (Http1ChunkLine.specByte_inj e)
    rw [h1, h2]
    rfl

theorem gt255_256 : decide ((256#u16 : U16) > 255#u16) = true := by decide

theorem ne46_256 : ((256#u16 : U16) != UScalar.cast .U16 46#u8) = true := by decide

theorem ne32_256 : ((256#u16 : U16) != UScalar.cast .U16 32#u8) = true := by decide

theorem gt255_cast (a : U8) : decide ((UScalar.cast .U16 a : U16) > 255#u16) = false :=
  decide_eq_false (cast16_le a)

/-- What `parseVersion_http` asks of the last three octets. -/
abbrev VC (a d b : U8) : Prop :=
  specByte d = bDot ∧ isDigit (specByte a) = true ∧ isDigit (specByte b) = true

/-- `start::http_version`: the reference's `HTTP-version` on the eight octets at
`from`. -/
theorem http_version_spec (bytes : Slice U8) (frm : Usize) :
    ∃ r, http1.start.http_version bytes frm = ok r ∧
      r.map viewVersion = parseVersion ((sbFrom bytes frm).take 8) := by
  have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
  obtain ⟨s, hs, hsv⟩ := part_spec bytes frm (core.num.Usize.wrapping_add frm 5#usize)
  unfold http1.start.http_version
  simp only [lift, bind_ok, hs, exact_spec, at_eq]
  split
  · rename_i hd
    have hh : s.val = [72#u8, 84#u8, 84#u8, 80#u8, 47#u8] := (of_decide_eq_true hd).trans lit_http
    have hr := range_ne_nil (l := bytes.val) (frm := frm.val)
      (stop := (core.num.Usize.wrapping_add frm 5#usize).val) (by rw [← hsv, hh]; simp)
    rw [← hsv, hh] at hr
    obtain ⟨hr1, hr2, hr3⟩ := hr
    simp only [List.length_cons, List.length_nil] at hr3
    have h5v : (core.num.Usize.wrapping_add frm 5#usize).val = frm.val + 5 := by omega
    have htake : (bytes.val.drop frm.val).take 5 = [72#u8, 84#u8, 84#u8, 80#u8, 47#u8] := by
      rw [← range_eq_take _ _ _ (by omega), ← h5v, ← hsv, hh]
    simp only [h5v, at16_drop]
    simp only [sbFrom]
    by_cases hb : frm.val + 8 ≤ bytes.val.length
    · have h6v : (core.num.Usize.wrapping_add frm 6#usize).val = frm.val + 6 :=
        wadd_val _ _ (by simp; omega)
      have h7v : (core.num.Usize.wrapping_add frm 7#usize).val = frm.val + 7 :=
        wadd_val _ _ (by simp; omega)
      simp only [h6v, h7v, at16_drop]
      have hlen : 8 ≤ (bytes.val.drop frm.val).length := by simp; omega
      generalize bytes.val.drop frm.val = l at hlen htake ⊢
      rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ |
        ⟨a7, t⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
      have e : [a0, a1, a2, a3, a4] = [72#u8, 84#u8, 84#u8, 80#u8, 47#u8] := htake
      obtain ⟨q0, e1⟩ := List.cons.inj e
      obtain ⟨q1, e2⟩ := List.cons.inj e1
      obtain ⟨q2, e3⟩ := List.cons.inj e2
      obtain ⟨q3, e4⟩ := List.cons.inj e3
      obtain ⟨q4, -⟩ := List.cons.inj e4
      subst q0 q1 q2 q3 q4
      have hsb : (specBytes (72#u8 :: 84#u8 :: 84#u8 :: 80#u8 :: 47#u8 :: a5 :: a6 :: a7 :: t)).take 8
          = [0x48, 0x54, 0x54, 0x50, 0x2F, specByte a5, specByte a6, specByte a7] := by
        have : (specBytes (72#u8 :: 84#u8 :: 84#u8 :: 80#u8 :: 47#u8 :: a5 :: a6 :: a7 :: t)).take 8
            = specBytes [72#u8, 84#u8, 84#u8, 80#u8, 47#u8] ++
              [specByte a5, specByte a6, specByte a7] := rfl
        rw [this, specBytes_http]
        rfl
      have g5 : at16 (72#u8 :: 84#u8 :: 84#u8 :: 80#u8 :: 47#u8 :: a5 :: a6 :: a7 :: t) 5 =
          UScalar.cast .U16 a5 := rfl
      have g6 : at16 (72#u8 :: 84#u8 :: 84#u8 :: 80#u8 :: 47#u8 :: a5 :: a6 :: a7 :: t) 6 =
          UScalar.cast .U16 a6 := rfl
      have g7 : at16 (72#u8 :: 84#u8 :: 84#u8 :: 80#u8 :: 47#u8 :: a5 :: a6 :: a7 :: t) 7 =
          UScalar.cast .U16 a7 := rfl
      rw [hsb, parseVersion_http, g5, g6, g7]
      simp only [gt255_cast, Bool.false_or, cast46_ne]
      by_cases h6 : specByte a6 = bDot
      · have hb6 : (specByte a6 == bDot) = true := beq_iff_eq.mpr h6
        simp only [hb6, Bool.not_true, Bool.false_eq_true, ↓reduceIte, cast8_cast16, is_digit_spec,
          bind_ok]
        by_cases h5 : isDigit (specByte a5) = true <;> by_cases h7 : isDigit (specByte a7) = true
        · rw [ite_eq_left (c := VC a5 a6 a7) ⟨h6, h5, h7⟩]
          simp only [h5, h7, Bool.and_self, ↓reduceIte]
          refine ⟨_, rfl, ?_⟩
          simp only [Option.map_some, viewVersion, wsub48 a5 h5, wsub48 a7 h7]
        · rw [ite_eq_right (c := VC a5 a6 a7) (fun h => h7 h.2.2)]
          have h7' : isDigit (specByte a7) = false := by simpa using h7
          simp only [h5, h7', Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨none, rfl, rfl⟩
        · rw [ite_eq_right (c := VC a5 a6 a7) (fun h => h5 h.2.1)]
          have h5' : isDigit (specByte a5) = false := by simpa using h5
          simp only [h5', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ⟨none, rfl, rfl⟩
        · rw [ite_eq_right (c := VC a5 a6 a7) (fun h => h5 h.2.1)]
          have h5' : isDigit (specByte a5) = false := by simpa using h5
          simp only [h5', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ⟨none, rfl, rfl⟩
      · rw [ite_eq_right (c := VC a5 a6 a7) (fun h => h6 h.1)]
        have hb6 : (specByte a6 == bDot) = false := beq_eq_false_iff_ne.mpr h6
        simp only [hb6, Bool.not_false, ↓reduceIte]
        exact ⟨none, rfl, rfl⟩
    · -- Fewer than eight octets: the reference refuses, and so does the reader,
      -- at the first position past the end.
      have href : parseVersion ((specBytes (bytes.val.drop frm.val)).take 8) = none := by
        cases hp : parseVersion ((specBytes (bytes.val.drop frm.val)).take 8) with
        | none => rfl
        | some v =>
          have := parseVersion_length hp
          simp [Http1ChunkLine.specBytes_length] at this
          omega
      rw [href]
      refine ⟨none, ?_, rfl⟩
      have hn : bytes.val.length = frm.val + 5 ∨ bytes.val.length = frm.val + 6 ∨
          bytes.val.length = frm.val + 7 := by omega
      rcases hn with hn | hn | hn
      · rw [at16_ge (bytes.val.drop frm.val) 5 (by simp; omega), gt255_256, Bool.true_or,
          Bool.true_or]
        rfl
      · have h6v : (core.num.Usize.wrapping_add frm 6#usize).val = frm.val + 6 :=
          wadd_val _ _ (by simp; omega)
        rw [h6v, at16_ge bytes.val (frm.val + 6) (by omega), ne46_256, Bool.or_true]
        rfl
      · have h7v : (core.num.Usize.wrapping_add frm 7#usize).val = frm.val + 7 :=
          wadd_val _ _ (by simp; omega)
        rw [h7v, at16_ge bytes.val (frm.val + 7) (by omega), gt255_256, Bool.or_true,
          Bool.true_or]
        rfl
  · rename_i hd
    have hh : s.val ≠ [72#u8, 84#u8, 84#u8, 80#u8, 47#u8] :=
      fun e => hd (decide_eq_true (e.trans lit_http.symm))
    refine ⟨none, rfl, ?_⟩
    symm
    cases hp : parseVersion ((sbFrom bytes frm).take 8) with
    | none => rfl
    | some v =>
      exfalso
      have h5 := parseVersion_take5 hp
      have hl := parseVersion_length hp
      simp only [sbFrom, List.length_take, Http1ChunkLine.specBytes_length, List.length_drop] at hl
      have hfit : frm.val + 5 ≤ bytes.val.length := by omega
      have h5v : (core.num.Usize.wrapping_add frm 5#usize).val = frm.val + 5 :=
        wadd_val _ _ (by simp; omega)
      apply hh
      rw [hsv, h5v, range_eq_take _ _ _ hfit]
      apply specBytes_inj
      rw [specBytes_http, ← h5]
      simp only [sbFrom, List.take_take]

      simp [specBytes, List.map_take]

theorem version_HTTP_11_eq : http1.start.Version.HTTP_11 = ⟨1#u8, 1#u8⟩ := by
  unfold http1.start.Version.HTTP_11; rfl

theorem version_eq_spec (a b : http1.start.Version) :
    http1.start.Version.Insts.CoreCmpPartialEqVersion.eq a b =
      ok (if a.major = b.major then decide (a.minor = b.minor) else false) := by
  unfold http1.start.Version.Insts.CoreCmpPartialEqVersion.eq
  split <;> rfl

/-- `Version::at_least_11`: `Version.atLeast11`. -/
theorem at_least_11_spec (v : http1.start.Version) :
    http1.start.Version.at_least_11 v = ok (viewVersion v).atLeast11 := by
  unfold http1.start.Version.at_least_11 viewVersion Http1Spec.Version.atLeast11
  congr 1
  have e1 : decide (v.major = 1#u8) = (v.major.val == 1) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, UScalar.eq_equiv]
    simp
  have e2 : decide (v.minor >= 1#u8) = decide (v.minor.val ≥ 1) := by
    apply decide_eq_decide.mpr
    simp [UScalar.le_equiv]
  rw [e1, e2]

/-- `Version::is_10`: the version is `http10`. -/
theorem is_10_spec (v : http1.start.Version) :
    http1.start.Version.is_10 v = ok (decide (viewVersion v = http10)) := by
  unfold http1.start.Version.is_10 viewVersion http10
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.and_eq_true, decide_eq_true_iff,
    decide_eq_true_iff, UScalar.eq_equiv, UScalar.eq_equiv, Http1Spec.Version.mk.injEq]
  simp

/-! ## `SP HTTP-version` to the end of the line -/

/-- SP and an HTTP-version that ends the input. -/
def tailVersion : Http1Spec.Bytes → Option Http1Spec.Version
  | x :: r => if x == bSP then parseVersion r else none
  | [] => none

/-- `start::version_tail`: SP and an HTTP-version that ends the line. -/
theorem version_tail_spec (line : Slice U8) (frm : Usize) :
    ∃ r, http1.start.version_tail line frm = ok r ∧
      r.map viewVersion = tailVersion (sbFrom line frm) := by
  have hmax : line.val.length ≤ Usize.max := by scalar_tac
  unfold http1.start.version_tail
  simp only [at_eq, lift, bind_ok]
  by_cases hf : frm.val < line.val.length
  · rw [at16_lt _ _ hf, cast32_ne]
    have hs : sbFrom line frm = specByte (line.val[frm.val]'hf) ::
        specBytes (line.val.drop (frm.val + 1)) := by
      simp only [sbFrom]
      rw [List.drop_eq_getElem_cons hf]
      rfl
    rw [hs]
    by_cases hsp : specByte (line.val[frm.val]'hf) = bSP
    · have hb : (specByte (line.val[frm.val]'hf) == bSP) = true := beq_iff_eq.mpr hsp
      simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, tailVersion]
      have h1v : (core.num.Usize.wrapping_add frm 1#usize).val = frm.val + 1 :=
        wadd_val _ _ (by simp; omega)
      by_cases h9 : frm.val + 9 = line.val.length
      · have h9v : (core.num.Usize.wrapping_add frm 9#usize).val = frm.val + 9 :=
          wadd_val _ _ (by simp; omega)
        have hne : ¬ ((core.num.Usize.wrapping_add frm 9#usize) != Slice.len line) = true := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not, UScalar.eq_equiv, h9v, Slice.len_val]
          exact h9
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨r, hr, hrv⟩ := http_version_spec line (core.num.Usize.wrapping_add frm 1#usize)
        refine ⟨r, hr, ?_⟩
        rw [hrv]
        simp only [sbFrom]
        rw [h1v]
        have hlen8 : (line.val.drop (frm.val + 1)).length = 8 := by
          rw [List.length_drop]
          omega
        rw [List.take_of_length_le (by rw [Http1ChunkLine.specBytes_length, hlen8])]
      · have hne : ((core.num.Usize.wrapping_add frm 9#usize) != Slice.len line) = true := by
          simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, Slice.len_val, Slice.length]
          by_cases hw : frm.val + 9 ≤ Usize.max
          · rw [wadd_val _ _ (by simp; omega)]
            simpa using h9
          · have := wadd_wrap frm 9#usize (by simp) (by simp; omega)
            omega
        simp only [hne, ↓reduceIte]
        refine ⟨none, rfl, ?_⟩
        symm
        cases hp : parseVersion (specBytes (line.val.drop (frm.val + 1))) with
        | none => rfl
        | some v =>
          exfalso
          have := parseVersion_length hp
          simp [Http1ChunkLine.specBytes_length] at this
          omega
    · have hb : (specByte (line.val[frm.val]'hf) == bSP) = false := beq_eq_false_iff_ne.mpr hsp
      simp only [hb, Bool.not_false, ↓reduceIte, tailVersion, Bool.false_eq_true]
      exact ⟨none, rfl, rfl⟩
  · rw [at16_ge _ _ (by omega), ne32_256]
    simp only [↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    simp only [sbFrom]
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl

/-! ## The status-line -/

/-- The spec status-line a translated `StatusLine` of `line` stands for: the
reason-phrase runs from `reason` to the end of the line. -/
def viewStatus (line : Slice U8) (s : http1.start.StatusLine) : Http1Spec.StatusLine :=
  ⟨viewVersion s.version, s.code.val, specBytes (line.val.drop s.reason.val)⟩

theorem reason_of_digit (x : Http1Spec.Byte) (h : isDigit x = true) : isReasonOctet x = true := by
  revert x
  decide

theorem reason_sp : isReasonOctet bSP = true := by decide

/-- A status-line a sender may write is all reason-phrase octets. -/
theorem render_all_reason (sl : Http1Spec.StatusLine) (h : sl.Valid) :
    sl.render.all isReasonOctet = true := by
  obtain ⟨⟨hM, hm⟩, hc, hr⟩ := h
  obtain ⟨a, b, c, hcode, ha, hb, hc', -⟩ := code3_digits hc
  have hr' := (optReason_iff _).mp hr
  have hM' := reason_of_digit _ (digit_enc (Nat.lt_succ_of_le hM)).1
  have hm' := reason_of_digit _ (digit_enc (Nat.lt_succ_of_le hm)).1
  simp only [Http1Spec.StatusLine.render, version_render, hcode, List.all_append, List.all_cons,
    List.all_nil, hM', hm', reason_of_digit _ ha, reason_of_digit _ hb, reason_of_digit _ hc',
    hr', reason_sp, Bool.and_true, Bool.true_and]
  decide

theorem parseStatusLine_version {s : Http1Spec.Bytes} {sl : Http1Spec.StatusLine}
    (h : parseStatusLine s = some sl) : parseVersion (s.take 8) = some sl.version := by
  obtain ⟨hv, hr⟩ := (parseStatusLine_iff _ _).mp h
  rw [← hr, parseVersion_iff]
  refine ⟨hv.1, ?_⟩
  simp only [Http1Spec.StatusLine.render, List.append_assoc]
  rw [List.take_append_of_le_length (by rw [version_render]; simp), List.take_of_length_le
    (by rw [version_render]; simp)]

theorem parseStatusLine_length {s : Http1Spec.Bytes} {sl : Http1Spec.StatusLine}
    (h : parseStatusLine s = some sl) : 13 ≤ s.length := by
  obtain ⟨-, hr⟩ := (parseStatusLine_iff _ _).mp h
  rw [← hr]
  simp [Http1Spec.StatusLine.render, version_render, code3]

theorem digit_char (a : U8) (h : isDigit (specByte a) = true) :
    isReasonOctet (specByte a) = true := reason_of_digit _ h

/-- `start::status_line`: the reference's status-line. `clean` is what the
caller says of the line: every octet is HTAB, SP, VCHAR or obs-text. -/
theorem status_line_spec (line : Slice U8) (clean : Bool)
    (hc : clean = (specBytes line.val).all isReasonOctet) :
    ∃ r, http1.start.status_line line clean = ok r ∧
      r.map (viewStatus line) = parseStatusLine (specBytes line.val) := by
  unfold http1.start.status_line
  cases clean with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    symm
    cases hp : parseStatusLine (specBytes line.val) with
    | none => rfl
    | some sl =>
      exfalso
      obtain ⟨hv, hr⟩ := (parseStatusLine_iff _ _).mp hp
      have := render_all_reason sl hv
      rw [hr, ← hc] at this
      cases this
  | true =>
    simp only [↓reduceIte]
    obtain ⟨rv, hv, hvv⟩ := http_version_spec line 0#usize
    simp only [hv, bind_ok]
    have h0 : sbFrom line 0#usize = specBytes line.val := by simp [sbFrom]
    rw [h0] at hvv
    cases rv with
    | none =>
      refine ⟨none, rfl, ?_⟩
      symm
      cases hp : parseStatusLine (specBytes line.val) with
      | none => rfl
      | some sl =>
        rw [parseStatusLine_version hp] at hvv
        cases hvv
    | some v =>
      simp only [at_eq, lift, bind_ok, u8v, u9v, u10v, u11v, u12v]
      simp only [Option.map_some] at hvv
      by_cases hl : 13 ≤ line.val.length
      · generalize hL : line.val = L at hl hvv hc ⊢
        rcases L with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ |
          ⟨v7, _ | ⟨sp1, _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨sp2, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
          simp at hl
        have g8 : at16 (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: sp1 :: c0 :: c1 :: c2 ::
            sp2 :: rest) 8 = UScalar.cast .U16 sp1 := rfl
        have g9 : at16 (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: sp1 :: c0 :: c1 :: c2 ::
            sp2 :: rest) 9 = UScalar.cast .U16 c0 := rfl
        have g10 : at16 (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: sp1 :: c0 :: c1 :: c2 ::
            sp2 :: rest) 10 = UScalar.cast .U16 c1 := rfl
        have g11 : at16 (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: sp1 :: c0 :: c1 :: c2 ::
            sp2 :: rest) 11 = UScalar.cast .U16 c2 := rfl
        have g12 : at16 (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: sp1 :: c0 :: c1 :: c2 ::
            sp2 :: rest) 12 = UScalar.cast .U16 sp2 := rfl
        have hv8 : parseVersion [specByte v0, specByte v1, specByte v2, specByte v3, specByte v4,
            specByte v5, specByte v6, specByte v7] = some (viewVersion v) := hvv.symm
        have hsplit : specBytes (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: sp1 :: c0 :: c1 ::
            c2 :: sp2 :: rest) =
            specByte v0 :: specByte v1 :: specByte v2 :: specByte v3 :: specByte v4 ::
              specByte v5 :: specByte v6 :: specByte v7 :: specByte sp1 :: specByte c0 ::
              specByte c1 :: specByte c2 :: specByte sp2 :: specBytes rest := rfl
        have hps : parseStatusLine (specBytes (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 ::
            sp1 :: c0 :: c1 :: c2 :: sp2 :: rest)) =
            if specByte sp1 == bSP && isDigit (specByte c0) && isDigit (specByte c1) &&
                isDigit (specByte c2) && specByte sp2 == bSP &&
                (specBytes rest).all isReasonOctet then
              some ⟨viewVersion v, digitVal (specByte c0) * 100 + digitVal (specByte c1) * 10 +
                digitVal (specByte c2), specBytes rest⟩
            else none := by
          rw [hsplit]
          simp only [parseStatusLine, hv8]
        -- The first thirteen octets of a parsed line are reason-phrase octets, so
        -- `clean` is the reason-phrase's check.
        have hpre : [specByte v0, specByte v1, specByte v2, specByte v3, specByte v4,
            specByte v5, specByte v6, specByte v7].all isReasonOctet = true := by
          obtain ⟨⟨hM, hm⟩, hr⟩ := (parseVersion_iff _ _).mp hv8
          rw [← hr, version_render]
          simp only [List.all_cons, List.all_nil,
            reason_of_digit _ (digit_enc (Nat.lt_succ_of_le hM)).1,
            reason_of_digit _ (digit_enc (Nat.lt_succ_of_le hm)).1, Bool.and_true]
          all_goals decide
        have hdrop : (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: sp1 :: c0 :: c1 :: c2 ::
            sp2 :: rest).drop 13 = rest := rfl
        rw [g8, g9, g10, g11, g12, hps, cast32_ne, cast32_ne]
        simp only [gt255_cast, Bool.or_false, Bool.false_eq_true, ↓reduceIte, cast8_cast16,
          is_digit_spec, bind_ok]
        by_cases hs1 : specByte sp1 = bSP
        · by_cases hs2 : specByte sp2 = bSP
          · have hb1 : (specByte sp1 == bSP) = true := beq_iff_eq.mpr hs1
            have hb2 : (specByte sp2 == bSP) = true := beq_iff_eq.mpr hs2
            simp only [hb1, hb2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
              Bool.true_and, Bool.and_true]
            by_cases d0 : isDigit (specByte c0) = true
            · by_cases d1 : isDigit (specByte c1) = true
              · by_cases d2 : isDigit (specByte c2) = true
                · have hmid : [specByte sp1, specByte c0, specByte c1, specByte c2,
                      specByte sp2].all isReasonOctet = true := by
                    rw [hs1, hs2]
                    simp only [List.all_cons, List.all_nil, digit_char c0 d0, digit_char c1 d1,
                      digit_char c2 d2, reason_sp, Bool.and_true]
                  have hclean : (specBytes rest).all isReasonOctet = true := by
                    have e : specBytes (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: sp1 :: c0 ::
                        c1 :: c2 :: sp2 :: rest) =
                        [specByte v0, specByte v1, specByte v2, specByte v3, specByte v4,
                          specByte v5, specByte v6, specByte v7] ++
                        [specByte sp1, specByte c0, specByte c1, specByte c2, specByte sp2] ++
                        specBytes rest := rfl
                    rw [e, List.all_append, List.all_append, hpre, hmid, Bool.true_and,
                      Bool.true_and] at hc
                    exact hc.symm
                  simp only [d0, d1, d2, hclean, Bool.and_self, ↓reduceIte]
                  refine ⟨_, rfl, ?_⟩
                  have hcode := tri16_val c0 c1 c2 d0 d1 d2
                  unfold tri16 at hcode
                  have e0 : digitVal (specByte c0) = c0.val - 48 := by
                    unfold digitVal
                    rw [specByte_val]
                  have e1 : digitVal (specByte c1) = c1.val - 48 := by
                    unfold digitVal
                    rw [specByte_val]
                  have e2 : digitVal (specByte c2) = c2.val - 48 := by
                    unfold digitVal
                    rw [specByte_val]
                  simp only [Option.map_some, viewStatus, hL, u13v, hdrop, hcode, e0, e1, e2]
                · have d2' : isDigit (specByte c2) = false := by simpa using d2
                  simp only [d2', Bool.and_false, Bool.false_and, Bool.false_eq_true,
                    ↓reduceIte]
                  exact ⟨none, rfl, rfl⟩
              · have d1' : isDigit (specByte c1) = false := by simpa using d1
                simp only [d1', Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                exact ⟨none, rfl, rfl⟩
            · have d0' : isDigit (specByte c0) = false := by simpa using d0
              simp only [d0', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact ⟨none, rfl, rfl⟩
          · have hb2 : (specByte sp2 == bSP) = false := beq_eq_false_iff_ne.mpr hs2
            simp only [hb2, Bool.not_false, Bool.or_true, ↓reduceIte, Bool.and_false,
              Bool.false_and, Bool.false_eq_true]
            exact ⟨none, rfl, rfl⟩
        · have hb1 : (specByte sp1 == bSP) = false := beq_eq_false_iff_ne.mpr hs1
          simp only [hb1, Bool.not_false, Bool.true_or, ↓reduceIte, Bool.false_and,
            Bool.false_eq_true]
          exact ⟨none, rfl, rfl⟩
      · rw [at16_ge line.val 12 (by omega), ne32_256, Bool.or_true]
        simp only [↓reduceIte]
        refine ⟨none, rfl, ?_⟩
        symm
        cases hp : parseStatusLine (specBytes line.val) with
        | none => rfl
        | some sl =>
          have := parseStatusLine_length hp
          rw [Http1ChunkLine.specBytes_length] at this
          omega

#print axioms http_version_spec
#print axioms at_least_11_spec
#print axioms is_10_spec
#print axioms version_tail_spec
#print axioms status_line_spec

private theorem bind_ok_iff' {α β : Type} {x : Result α} {f : α → Result β} {r : β} :
    Std.bind x f = ok r ↔ ∃ a, x = ok a ∧ f a = ok r := by
  constructor
  · intro h
    induction x using Result.cases with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis i k => simp at h
    | div => simp at h
  · rintro ⟨a, rfl, h⟩
    simpa using h

theorem status_line_reason (line : Slice U8) (clean : Bool) (s : http1.start.StatusLine)
    (h : http1.start.status_line line clean = ok (some s)) : s.reason = 13#usize := by
  unfold http1.start.status_line at h
  split at h
  · rw [bind_ok_iff'] at h
    obtain ⟨o, -, h⟩ := h
    cases o with
    | none => simp at h
    | some v =>
      simp only at h
      repeat' (first
        | (rw [bind_ok_iff'] at h; obtain ⟨_, _, h⟩ := h)
        | (split at h))
      all_goals simp only [ok.injEq, Option.some.injEq, reduceCtorEq] at h
      all_goals (subst h; rfl)
  · simp at h

end Http1Bridge
