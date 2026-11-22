import Library
import FictionetProtoAsn1

/-!
# One octet at a time through the translated header reader

Step facts about the translated `GetHeader` and the codec's `Length` and
`Base128` readers it drives, for the DER parser `Header::parser(Der)`.
`Asn1Header` puts them together and states the result against
`Asn1Spec.readIdentifier` and `Asn1Spec.readLength`.
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 fictionet_codec

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Asn1HeaderSteps

/-- Reduce a `match` on a scalar literal: the arms whose pattern differs
are refuted by evaluation. -/
macro "match_lit" : tactic => `(tactic| (split <;> first
  | (rename_i h; exact absurd h (by decide))
  | (rename_i h _; exact absurd h (by decide))
  | (rename_i h _ _; exact absurd h (by decide))
  | simp))

/-! ## The codec's length reader -/

/-- A length reader with no output waiting, in the DER setting
`Header::parser(Der)` makes: at most 126 length octets (X.690 8.1.3.5),
shortest form. -/
def lenAt (left : U8) (first : Bool) (value : Usize) : ber.Length :=
  ⟨126#u8, true, left, first, value, false, none⟩

theorem len_full (left : U8) (first : Bool) (value : Usize) :
    ber.Length.Insts.Fictionet_codecParseBytewise.full (lenAt left first value) = ok false := rfl

/-- The length reader's final answer, as the `Bytewise` driver stores it. -/
def lenDone (left : U8) (first : Bool) (value : Usize)
    (out : core.result.Result (parse.Fed ber.Extent) ber.LengthError) : ber.Length :=
  ⟨126#u8, true, left, first, value, true, some out⟩

theorem len_short (b : U8) (hb : b.val < 128) :
    ∃ n : Usize, n.val = b.val ∧
      ber.Length.Insts.Fictionet_codecParseBytewise.byte (lenAt 0#u8 false 0#usize) b =
        ok (lenDone 0#u8 false 0#usize (.Ok (.Last (.Definite n)))) := by
  have hlo : 0#u8 ≤ b := by scalar_tac
  have hhi : b ≤ 127#u8 := by scalar_tac
  refine ⟨core.convert.num.FromUsizeU8.from b, by simp, ?_⟩
  simp only [ber.Length.Insts.Fictionet_codecParseBytewise.byte,
    ber.Length.Insts.Fictionet_codecParseBytewise.full, bind_ok,
    Bool.false_eq_true, ↓reduceIte, ber.Length.advance_byte, lenAt, hlo, hhi, lift]
  rfl

theorem len_markers :
    ber.Length.advance_byte (lenAt 0#u8 false 0#usize) 128#u8 =
        ok (.Ok (some .Indefinite), lenAt 0#u8 false 0#usize) ∧
      ber.Length.advance_byte (lenAt 0#u8 false 0#usize) 255#u8 =
        ok (.Err .Reserved, lenAt 0#u8 false 0#usize) := by
  constructor <;> simp only [ber.Length.advance_byte, lenAt, ↓reduceIte] <;> rfl

theorem len_indefinite :
    ber.Length.Insts.Fictionet_codecParseBytewise.byte (lenAt 0#u8 false 0#usize) 128#u8 =
      ok (lenDone 0#u8 false 0#usize (.Ok (.Last .Indefinite))) := by
  simp only [ber.Length.Insts.Fictionet_codecParseBytewise.byte, len_full, bind_ok,
    Bool.false_eq_true, ↓reduceIte, len_markers.1]
  rfl

theorem len_reserved :
    ber.Length.Insts.Fictionet_codecParseBytewise.byte (lenAt 0#u8 false 0#usize) 255#u8 =
      ok (lenDone 0#u8 false 0#usize (.Err .Reserved)) := by
  simp only [ber.Length.Insts.Fictionet_codecParseBytewise.byte, len_full, bind_ok,
    Bool.false_eq_true, ↓reduceIte, len_markers.2]
  rfl

private theorem and127_val (b : U8) : (b &&& 127#u8).val = b.val % 128 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod b.val 7

/-- A long-form initial octet announcing `k` subsequent octets, `k` from 1 to
126: every initial octet but 80 (indefinite) and FF (reserved). -/
theorem len_long (b : U8) (hlo : 128 < b.val) (hk : b.val < 255) :
    ∃ k : U8, k.val = b.val - 128 ∧
      ber.Length.Insts.Fictionet_codecParseBytewise.byte (lenAt 0#u8 false 0#usize) b =
        ok (lenAt k true 0#usize) := by
  have h0 : 0#u8 ≤ b := by scalar_tac
  have h1 : ¬ b ≤ 127#u8 := by scalar_tac
  have h128 : b ≠ 128#u8 := by intro h; subst h; simp at hlo
  have h255 : b ≠ 255#u8 := by intro h; subst h; simp at hk
  have hv := and127_val b
  have hle : ¬ (b &&& 127#u8) > 126#u8 := by scalar_tac
  refine ⟨b &&& 127#u8, by omega, ?_⟩
  simp only [ber.Length.Insts.Fictionet_codecParseBytewise.byte,
    ber.Length.Insts.Fictionet_codecParseBytewise.full, bind_ok,
    Bool.false_eq_true, ↓reduceIte, ber.Length.advance_byte, lenAt, h0, h1, lift]
  split
  · exact absurd rfl h128
  · exact absurd rfl h255
  · simp only [hle, ↓reduceIte, bind_ok]
    rfl

/-- A leading zero subsequent octet is not the shortest form. -/
theorem len_padded (k : U8) (hk : k.val ≠ 0) :
    ber.Length.Insts.Fictionet_codecParseBytewise.byte (lenAt k true 0#usize) 0#u8 =
      ok (lenDone k true 0#usize (.Err .Padded)) := by
  have hk' : k ≠ 0#u8 := by intro h; subst h; simp at hk
  simp only [ber.Length.Insts.Fictionet_codecParseBytewise.byte,
    ber.Length.Insts.Fictionet_codecParseBytewise.full, bind_ok,
    Bool.false_eq_true, ↓reduceIte, ber.Length.advance_byte, lenAt, hk']
  rfl


/-- A subsequent length octet that takes the value past `usize::MAX`: the
reader refuses the length as too large. -/
theorem len_cont_large (k : U8) (first : Bool) (v : Usize) (b : U8) (hk : k.val ≠ 0)
    (hb : first = true → b.val ≠ 0) (hbig : Usize.max < v.val * 256 + b.val) :
    ber.Length.Insts.Fictionet_codecParseBytewise.byte (lenAt k first v) b =
      ok (lenDone k false v (.Err .Large)) := by
  have hk' : k ≠ 0#u8 := by intro h; subst h; simp at hk
  have hb256 : b.val < 256 := b.bv.isLt
  have hadd : ∀ sh : Usize, sh.val = v.val * 256 →
      Usize.checked_add sh (core.convert.num.FromUsizeU8.from b) = none := by
    intro sh hsh
    have h := Usize.checked_add_bv_spec sh (core.convert.num.FromUsizeU8.from b)
    split at h
    · exfalso
      have h1 := h.1
      simp at h1
      omega
    · rename_i hz
      exact hz
  have hmul := Usize.checked_mul_bv_spec v 256#usize
  cases hm : Usize.checked_mul v 256#usize with
  | none =>
    cases first
    · simp only [ber.Length.Insts.Fictionet_codecParseBytewise.byte,
        ber.Length.Insts.Fictionet_codecParseBytewise.full, bind_ok, Bool.false_eq_true,
        ↓reduceIte, ber.Length.advance_byte, lenAt, hk', lift, hm]
      rfl
    · have hb0 : b ≠ 0#u8 := by
        intro h; subst h; exact hb rfl (by simp)
      simp only [ber.Length.Insts.Fictionet_codecParseBytewise.byte,
        ber.Length.Insts.Fictionet_codecParseBytewise.full, bind_ok, Bool.false_eq_true,
        ↓reduceIte, ber.Length.advance_byte, lenAt, hk', lift, hm, hb0]
      rfl
  | some sh =>
    rw [hm] at hmul
    have hn := hadd sh hmul.2.1
    cases first
    · simp only [ber.Length.Insts.Fictionet_codecParseBytewise.byte,
        ber.Length.Insts.Fictionet_codecParseBytewise.full, bind_ok, Bool.false_eq_true,
        ↓reduceIte, ber.Length.advance_byte, lenAt, hk', lift, hm, hn]
      rfl
    · have hb0 : b ≠ 0#u8 := by
        intro h; subst h; exact hb rfl (by simp)
      simp only [ber.Length.Insts.Fictionet_codecParseBytewise.byte,
        ber.Length.Insts.Fictionet_codecParseBytewise.full, bind_ok, Bool.false_eq_true,
        ↓reduceIte, ber.Length.advance_byte, lenAt, hk', lift, hm, hn, hb0]
      rfl

/-- A subsequent length octet: the value grows by that octet, and after the
last one the reader answers. -/
theorem len_cont (k : U8) (first : Bool) (v : Usize) (b : U8) (hk : k.val ≠ 0)
    (hfit : v.val * 256 + b.val ≤ Usize.max) (hb : first = true → b.val ≠ 0) :
    ∃ w : Usize, w.val = v.val * 256 + b.val ∧
      ber.Length.Insts.Fictionet_codecParseBytewise.byte (lenAt k first v) b =
        ok (if k.val = 1 then
              (if w.val < 128 then lenDone (core.num.U8.saturating_sub k 1#u8) false w (.Err .Padded)
               else lenDone (core.num.U8.saturating_sub k 1#u8) false w
                 (.Ok (.Last (.Definite w))))
            else lenAt (core.num.U8.saturating_sub k 1#u8) false w) := by
  have hk' : k ≠ 0#u8 := by intro h; subst h; simp at hk
  have hmul := Usize.checked_mul_bv_spec v 256#usize
  obtain ⟨sh, hsh, hshv⟩ : ∃ sh : Usize, Usize.checked_mul v 256#usize = some sh ∧
      sh.val = v.val * 256 := by
    split at hmul
    · rename_i z hz
      exact ⟨z, hz, hmul.2.1⟩
    · simp at hmul
      omega
  have hadd := Usize.checked_add_bv_spec sh (core.convert.num.FromUsizeU8.from b)
  obtain ⟨w, hw, hwv⟩ : ∃ w : Usize,
      Usize.checked_add sh (core.convert.num.FromUsizeU8.from b) = some w ∧
      w.val = v.val * 256 + b.val := by
    split at hadd
    · rename_i z hz
      refine ⟨z, hz, ?_⟩
      rw [hadd.2.1, hshv]
      simp
    · simp at hadd
      omega
  have hsub : (core.num.U8.saturating_sub k 1#u8).val = k.val - 1 := by
    have hk256 : k.val < 256 := k.bv.isLt
    change (BitVec.ofNat 8 (max 0 (k.val - 1))).toNat = _
    rw [BitVec.toNat_ofNat]
    simp only [Nat.zero_max]
    omega
  refine ⟨w, hwv, ?_⟩
  cases first
  · simp only [ber.Length.Insts.Fictionet_codecParseBytewise.byte,
      ber.Length.Insts.Fictionet_codecParseBytewise.full, bind_ok, Bool.false_eq_true,
      ↓reduceIte, ber.Length.advance_byte, lenAt, hk', lift, hsh, hw]
    by_cases h1 : k.val = 1
    · have hz : core.num.U8.saturating_sub k 1#u8 = 0#u8 := by
        apply UScalar.eq_of_val_eq; rw [hsub]; simp [h1]
      simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h1]
      by_cases hl : w < 128#usize
      · have hl' : w.val < 128 := by scalar_tac
        simp only [hl, hl', ↓reduceIte, bind_ok]
        rfl
      · have hl' : ¬ w.val < 128 := by scalar_tac
        simp only [hl, hl', ↓reduceIte, bind_ok]
        rfl
    · have hnz : (core.num.U8.saturating_sub k 1#u8 != 0#u8) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h
        have := congrArg UScalar.val h
        rw [hsub] at this
        simp at this
        omega
      simp only [hnz, ↓reduceIte, h1, bind_ok]
      rfl
  · have hb0 : b ≠ 0#u8 := by
      intro h; subst h; exact hb rfl (by simp)
    simp only [ber.Length.Insts.Fictionet_codecParseBytewise.byte,
      ber.Length.Insts.Fictionet_codecParseBytewise.full, bind_ok, Bool.false_eq_true,
      ↓reduceIte, ber.Length.advance_byte, lenAt, hk', lift, hsh, hw, hb0]
    by_cases h1 : k.val = 1
    · have hz : core.num.U8.saturating_sub k 1#u8 = 0#u8 := by
        apply UScalar.eq_of_val_eq; rw [hsub]; simp [h1]
      simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h1]
      by_cases hl : w < 128#usize
      · have hl' : w.val < 128 := by scalar_tac
        simp only [hl, hl', ↓reduceIte, bind_ok]
        rfl
      · have hl' : ¬ w.val < 128 := by scalar_tac
        simp only [hl, hl', ↓reduceIte, bind_ok]
        rfl
    · have hnz : (core.num.U8.saturating_sub k 1#u8 != 0#u8) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h
        have := congrArg UScalar.val h
        rw [hsub] at this
        simp at this
        omega
      simp only [hnz, ↓reduceIte, h1, bind_ok]
      rfl

/-! ## The translated header reader -/

/-- A DER header reader with no output waiting. -/
def ghAt (phase : U8) (tag : asn1.Tag) (number : ber.Base128) (length : ber.Length)
    (octets : Usize) : asn1.GetHeader :=
  ⟨.Der, phase, tag, number, length, octets, none⟩

theorem max_input : asn1.MAX_INPUT = 1048576#usize := by
  unfold asn1.MAX_INPUT
  rfl

/-- What the header reader reports when its length reader answers `r`. -/
def lengthAnswer (tag : asn1.Tag) :
    core.result.Result (parse.Fed ber.Extent) ber.LengthError →
      core.result.Result (parse.Fed asn1.Header) asn1.Error
  | .Err .Padded => .Err .NonMinimalLength
  | .Err .Large => .Err .TooLong
  | .Err _ => .Err .Length
  | .Ok (.More .Indefinite) | .Ok (.Last .Indefinite) => .Err .Indefinite
  | .Ok (.More (.Definite n)) | .Ok (.Last (.Definite n)) => .Ok (.Last ⟨tag, .Definite n⟩)

/-- One octet of the length field. -/
theorem gh_length (tag : asn1.Tag) (number : ber.Base128) (L : ber.Length) (octets : Usize)
    (b : U8) (l : ber.Length) (hroom : octets.val < Usize.max)
    (hl : ber.Length.Insts.Fictionet_codecParseBytewise.byte L b = ok l) :
    ∃ o' : Usize, o'.val = octets.val + 1 ∧
      asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte (ghAt 2#u8 tag number L octets) b =
        ok (match l.out with
          | none => ghAt 2#u8 tag number { l with out := none } o'
          | some r => { ghAt 3#u8 tag number { l with out := none } o' with
              out := some (lengthAnswer tag r) }) := by
  have hadd := Usize.checked_add_bv_spec octets 1#usize
  obtain ⟨o', ho', hv⟩ : ∃ o' : Usize, Usize.checked_add octets 1#usize = some o' ∧
      o'.val = octets.val + 1 := by
    split at hadd
    · rename_i z hz
      exact ⟨z, hz, hadd.2.1⟩
    · simp at hadd
      omega
  refine ⟨o', hv, ?_⟩
  have h3 : (2#u8 : U8) ≠ 3#u8 := by decide
  simp only [asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte,
    asn1.GetHeader.Insts.Fictionet_codecParseBytewise.full, ghAt, h3, ↓reduceIte, bind_ok,
    core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
    asn1.GetHeader.advance_byte, lift, ho', core.option.Option.ok_or, Library.result_branch_ok]
  split
  all_goals first
    | (rename_i h; exact absurd h (by decide))
    | (rename_i h _; exact absurd h (by decide))
    | (rename_i h _ _; exact absurd h (by decide))
    | skip
  simp only [hl, ber.Length.Insts.Fictionet_coreSourceResultFedExtentLengthError.next,
    Library.option_take, bind_ok]
  rcases hlo : l.out with _ | r
  · simp
  · rcases r with f | e
    · rcases f with x | x <;> rcases x with n | _
      all_goals simp only [core.result.Result.map_err_ok, bind_ok, Library.result_branch_ok,
          parse.Fed.found, fictionet_codec.ber.Extent.Insts.CoreCmpPartialEqExtent.eq,
          lengthAnswer, asn1.GetHeader.finish_header,
          asn1.Rules.Insts.CoreCmpPartialEqRules.eq]
      all_goals simp [ber.Extent.read_discriminant, Library.result_branch_ok]
    · rcases e <;>
        simp [Library.result_branch_err, lengthAnswer, Library.result_residual_same,
          asn1.GetHeader.advance_byte.closure_1.Insts.CoreOpsFunctionFnOnceTupleLengthErrorError.call_once]


/-! ## The codec's base-128 reader -/

/-- The most a tag number may be: `u32::MAX`, as `Header::parser` sets it. -/
def most : U128 := UScalar.cast .U128 core.num.U32.MAX

theorem most_val : most.val = 4294967295 := by
  simp [most, U32.rMax]

/-- A base-128 reader with no output waiting. -/
def numAt (value : U128) (inside : Bool) : ber.Base128 := ⟨most, value, inside, false, none⟩

/-- One digit: the value grows by seven bits; a digit with bit 8 clear is
the last. Above `u32::MAX` the reader refuses. -/
theorem num_digit (v : U128) (inside : Bool) (b : U8) (hv : v.val ≤ 4294967295)
    (hpad : inside = false → b ≠ 128#u8) :
    ∃ w : U128, w.val = v.val * 128 + b.val % 128 ∧
      ber.Base128.Insts.Fictionet_codecParseBytewise.byte (numAt v inside) b =
        ok (if w.val > 4294967295 then
              { numAt v inside with given := true, out := some (.Err .Large) }
            else if 128 ≤ b.val then numAt w true
            else { numAt w false with given := true, out := some (.Ok (.Last w)) }) := by
  have hmul := U128.checked_mul_bv_spec v 128#u128
  obtain ⟨sh, hsh, hshv⟩ : ∃ sh : U128, U128.checked_mul v 128#u128 = some sh ∧
      sh.val = v.val * 128 := by
    split at hmul
    · rename_i z hz
      exact ⟨z, hz, hmul.2.1⟩
    · simp at hmul
      have : U128.max = 2 ^ 128 - 1 := by simp [U128.max_eq]
      omega
  have hd : (core.convert.num.FromU128U8.from (b &&& 127#u8)).val = b.val % 128 := by
    simp only [core.convert.num.FromU128U8.from_val_eq]
    exact and127_val b
  have hadd := U128.checked_add_bv_spec sh (core.convert.num.FromU128U8.from (b &&& 127#u8))
  obtain ⟨w, hw, hwv⟩ : ∃ w : U128,
      U128.checked_add sh (core.convert.num.FromU128U8.from (b &&& 127#u8)) = some w ∧
      w.val = v.val * 128 + b.val % 128 := by
    split at hadd
    · rename_i z hz
      refine ⟨z, hz, ?_⟩
      rw [hadd.2.1, hshv, hd]
    · rw [hshv, hd] at hadd
      have : U128.max = 2 ^ 128 - 1 := by simp [U128.max_eq]
      have : b.val % 128 < 128 := Nat.mod_lt _ (by decide)
      omega
  have hmost : most.val = 4294967295 := most_val
  have hbit : (b &&& 128#u8 != 0#u8) = decide (128 ≤ b.val) := by
    have hb : b.val < 256 := b.bv.isLt
    have key : ∀ n, n < 256 → ((n &&& 128 = 0) ↔ n < 128) := by decide +kernel
    have hv : (b &&& 128#u8).val = b.val &&& 128 := by
      rw [UScalar.val_and]; rfl
    by_cases h : 128 ≤ b.val
    · simp only [h, decide_true, bne_iff_ne, ne_eq]
      intro he
      have := congrArg UScalar.val he
      rw [hv] at this
      have := (key _ hb).mp (by simpa using this)
      omega
    · simp only [h, decide_false, bne_eq_false_iff_eq]
      apply UScalar.eq_of_val_eq
      rw [hv]
      simpa using (key _ hb).mpr (by omega)
  refine ⟨w, hwv, ?_⟩
  have hgt : (w > most) ↔ w.val > 4294967295 := by
    rw [← hmost]; exact Iff.rfl
  cases inside
  · have hb128 := hpad rfl
    simp only [ber.Base128.Insts.Fictionet_codecParseBytewise.byte,
      ber.Base128.Insts.Fictionet_codecParseBytewise.full, numAt, bind_ok, Bool.false_eq_true,
      ↓reduceIte, ber.Base128.advance_byte, hb128, lift, hsh, hw]
    by_cases h1 : w.val > 4294967295
    · have h1' : w > most := hgt.mpr h1
      simp [h1, h1']
    · have h1' : ¬ w > most := fun h => h1 (hgt.mp h)
      simp only [h1, h1', ↓reduceIte, hbit]
      by_cases h2 : 128 ≤ b.val
      · simp [h2]
      · simp [h2]
  · simp only [ber.Base128.Insts.Fictionet_codecParseBytewise.byte,
      ber.Base128.Insts.Fictionet_codecParseBytewise.full, numAt, bind_ok, Bool.false_eq_true,
      ↓reduceIte, ber.Base128.advance_byte, lift, hsh, hw]
    by_cases h1 : w.val > 4294967295
    · have h1' : w > most := hgt.mpr h1
      simp [h1, h1']
    · have h1' : ¬ w > most := fun h => h1 (hgt.mp h)
      simp only [h1, h1', ↓reduceIte, hbit]
      by_cases h2 : 128 ≤ b.val
      · simp [h2]
      · simp [h2]

/-- A leading digit 80: the tag number has a leading zero digit. -/
theorem num_padded :
    ber.Base128.Insts.Fictionet_codecParseBytewise.byte (numAt 0#u128 false) 128#u8 =
      ok { numAt 0#u128 false with given := true, out := some (.Err .Padded) } := by
  simp [ber.Base128.Insts.Fictionet_codecParseBytewise.byte,
    ber.Base128.Insts.Fictionet_codecParseBytewise.full, numAt, ber.Base128.advance_byte]

/-- What the header reader does when its tag-number reader answers `r`. -/
def numberAnswer (tag : asn1.Tag) (number : ber.Base128) (length : ber.Length) (o : Usize) :
    core.result.Result (parse.Fed U128) ber.Base128Error → asn1.GetHeader
  | .Err _ => { ghAt 3#u8 tag number length o with out := some (.Err .Tag) }
  | .Ok (.More n) | .Ok (.Last n) =>
    if n.val < 31 then { ghAt 3#u8 tag number length o with out := some (.Err .Tag) }
    else if n.val > 4294967295 then { ghAt 3#u8 tag number length o with out := some (.Err .Tag) }
    else ghAt 2#u8 { tag with number := UScalar.cast .U32 n } number length o

/-- One octet of a high tag number. -/
theorem gh_number (tag : asn1.Tag) (N : ber.Base128) (L : ber.Length) (octets : Usize)
    (b : U8) (n : ber.Base128) (hroom : octets.val < Usize.max)
    (hn : ber.Base128.Insts.Fictionet_codecParseBytewise.byte N b = ok n) :
    ∃ o' : Usize, o'.val = octets.val + 1 ∧
      asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte (ghAt 1#u8 tag N L octets) b =
        ok (match n.out with
          | none => ghAt 1#u8 tag { n with out := none } L o'
          | some r => numberAnswer tag { n with out := none } L o' r) := by
  have hadd := Usize.checked_add_bv_spec octets 1#usize
  obtain ⟨o', ho', hv⟩ : ∃ o' : Usize, Usize.checked_add octets 1#usize = some o' ∧
      o'.val = octets.val + 1 := by
    split at hadd
    · rename_i z hz
      exact ⟨z, hz, hadd.2.1⟩
    · simp at hadd
      omega
  refine ⟨o', hv, ?_⟩
  have h3 : (1#u8 : U8) ≠ 3#u8 := by decide
  simp only [asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte,
    asn1.GetHeader.Insts.Fictionet_codecParseBytewise.full, ghAt, h3, ↓reduceIte, bind_ok,
    core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
    asn1.GetHeader.advance_byte, lift, ho', core.option.Option.ok_or, Library.result_branch_ok]
  split
  all_goals first
    | (rename_i h; exact absurd h (by decide))
    | (rename_i h _; exact absurd h (by decide))
    | (rename_i h _ _; exact absurd h (by decide))
    | skip
  simp only [hn, ber.Base128.Insts.Fictionet_coreSourceResultFedU128Base128Error.next,
    Library.option_take, bind_ok]
  rcases hno : n.out with _ | r
  · simp
  · rcases r with f | e
    · rcases f with x | x
      all_goals simp only [core.result.Result.map_err_ok, bind_ok, Library.result_branch_ok,
          parse.Fed.found, numberAnswer]
      all_goals
        have hmax : (core.convert.num.FromU128U32.from core.num.U32.MAX).val = 4294967295 := by
          simp [U32.rMax]
        by_cases h1 : x.val < 31
        · have h1' : x < 31#u128 := by scalar_tac
          simp [h1, h1', Library.result_branch_ok, ghAt]
        · have h1' : ¬ x < 31#u128 := by scalar_tac
          by_cases h2 : x.val > 4294967295
          · have h2' : x > core.convert.num.FromU128U32.from core.num.U32.MAX := by scalar_tac
            simp [h1, h1', h2, h2', Library.result_branch_ok, ghAt, U32.rMax]
          · have h2' : ¬ x > core.convert.num.FromU128U32.from core.num.U32.MAX := by scalar_tac
            simp [h1, h1', h2, h2', Library.result_branch_ok, ghAt, U32.rMax]
    · simp [Library.result_branch_err, numberAnswer, Library.result_residual_same, ghAt,
        asn1.GetHeader.advance_byte.closure.Insts.CoreOpsFunctionFnOnceTupleBase128ErrorError.call_once]

/-! ## The identifier octet -/

/-- The class the translated reader takes from bits 8 and 7. -/
def classOf (b : U8) : asn1.Class :=
  if b.val / 64 = 0 then .Universal
  else if b.val / 64 = 1 then .Application
  else if b.val / 64 = 2 then .ContextSpecific
  else .Private

theorem classOf_discriminant (b : U8) :
    (asn1.Class.read_discriminant (classOf b)).val.toNat = b.val / 64 := by
  have : b.val < 256 := b.bv.isLt
  unfold classOf
  split
  · simp [asn1.Class.read_discriminant]; omega
  · split
    · simp [asn1.Class.read_discriminant]; omega
    · split
      · simp [asn1.Class.read_discriminant]; omega
      · simp [asn1.Class.read_discriminant]; omega

/-- The identifier octet: class, form and the low tag number, then on to
the length (numbers 0 to 30) or to a high tag number (bits 5 to 1 all one). -/
theorem gh_first (tag : asn1.Tag) (N : ber.Base128) (L : ber.Length) (octets : Usize) (b : U8)
    (hroom : octets.val < Usize.max) :
    ∃ o' : Usize, ∃ num : U32, o'.val = octets.val + 1 ∧ num.val = b.val % 32 ∧
      asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte (ghAt 0#u8 tag N L octets) b =
        ok (ghAt (if b.val % 32 = 31 then 1#u8 else 2#u8)
          ⟨classOf b, decide (b.val / 32 % 2 = 1), num⟩ N L o') := by
  have hadd := Usize.checked_add_bv_spec octets 1#usize
  obtain ⟨o', ho', hv⟩ : ∃ o' : Usize, Usize.checked_add octets 1#usize = some o' ∧
      o'.val = octets.val + 1 := by
    split at hadd
    · rename_i z hz
      exact ⟨z, hz, hadd.2.1⟩
    · simp at hadd
      omega
  have hb : b.val < 256 := b.bv.isLt
  obtain ⟨code, hcode, hcval⟩ : ∃ code : U8, (b >>> 6#i32) = ok code ∧ code.val = b.val / 64 := by
    obtain ⟨c, hc, hcv, _⟩ := Library.ok_of_spec
      (U8.ShiftRight_IScalar_spec b 6#i32 (by decide) (by decide))
    exact ⟨c, hc, by simpa [Nat.shiftRight_eq_div_pow] using hcv⟩
  let num := core.convert.num.FromU32U8.from (b &&& 31#u8)
  have hnum : num.val = b.val % 32 := by
    dsimp only [num]
    rw [core.convert.num.FromU32U8.from_val_eq, UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod b.val 5
  have hform : (b &&& 32#u8 != 0#u8) = decide (b.val / 32 % 2 = 1) := by
    have low : (b.val &&& 32) % 32 = 0 := by
      change (b.val &&& 32) % 2^5 = _
      rw [Nat.and_mod_two_pow]
      change (b.val % 32 &&& 0) = 0
      exact Nat.and_zero _
    have high : (b.val &&& 32) / 32 = b.val / 32 % 2 := by
      change (b.val &&& 32) / 2^5 = _
      rw [Nat.and_div_two_pow]
      change (b.val / 32 &&& (2^1 - 1)) = b.val / 32 % 2
      exact Nat.and_two_pow_sub_one_eq_mod _ 1
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, decide_eq_true_eq]
    constructor
    · intro h
      by_contra he
      apply h
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and]
      change b.val &&& 32 = 0
      omega
    · intro h he
      have heq := UScalar.val_eq_of_eq he
      rw [UScalar.val_and] at heq
      change b.val &&& 32 = 0 at heq
      omega
  refine ⟨o', num, hv, hnum, ?_⟩
  have h3 : (0#u8 : U8) ≠ 3#u8 := by decide
  simp only [asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte,
    asn1.GetHeader.Insts.Fictionet_codecParseBytewise.full, ghAt, h3, ↓reduceIte, bind_ok,
    core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
    asn1.GetHeader.advance_byte, lift, ho', core.option.Option.ok_or, Library.result_branch_ok]
  split
  all_goals first
    | (rename_i h; exact absurd h (by decide))
    | (rename_i h _; exact absurd h (by decide))
    | (rename_i h _ _; exact absurd h (by decide))
    | skip
  simp only [hcode, bind_ok, hform]
  have hc4 : code.val < 4 := by omega
  have hnum' : core.convert.num.FromU32U8.from (b &&& 31#u8) = num := rfl
  rw [hnum']
  rcases (by omega : code.val = 0 ∨ code.val = 1 ∨ code.val = 2 ∨ code.val = 3) with h | h | h | h
  all_goals
    have hb64 : b.val / 64 = code.val := hcval.symm
    rw [h] at hb64
  · have : code = 0#u8 := UScalar.eq_of_val_eq (by simp [h])
    subst this
    by_cases h31 : b.val % 32 = 31
    · have : num = 31#u32 := UScalar.eq_of_val_eq (by rw [hnum, h31]; rfl)
      simp [this, h31, classOf, hb64]
      match_lit
    · have : num ≠ 31#u32 := by
        intro he; apply h31; rw [← hnum, he]; rfl
      simp [this, h31, classOf, hb64]
      match_lit
  · have : code = 1#u8 := UScalar.eq_of_val_eq (by simp [h])
    subst this
    by_cases h31 : b.val % 32 = 31
    · have : num = 31#u32 := UScalar.eq_of_val_eq (by rw [hnum, h31]; rfl)
      simp [this, h31, classOf, hb64]
      match_lit
    · have : num ≠ 31#u32 := by
        intro he; apply h31; rw [← hnum, he]; rfl
      simp [this, h31, classOf, hb64]
      match_lit
  · have : code = 2#u8 := UScalar.eq_of_val_eq (by simp [h])
    subst this
    by_cases h31 : b.val % 32 = 31
    · have : num = 31#u32 := UScalar.eq_of_val_eq (by rw [hnum, h31]; rfl)
      simp [this, h31, classOf, hb64]
      match_lit
    · have : num ≠ 31#u32 := by
        intro he; apply h31; rw [← hnum, he]; rfl
      simp [this, h31, classOf, hb64]
      match_lit
  · have : code = 3#u8 := UScalar.eq_of_val_eq (by simp [h])
    subst this
    by_cases h31 : b.val % 32 = 31
    · have : num = 31#u32 := UScalar.eq_of_val_eq (by rw [hnum, h31]; rfl)
      simp [this, h31, classOf, hb64]
      match_lit
    · have : num ≠ 31#u32 := by
        intro he; apply h31; rw [← hnum, he]; rfl
      simp [this, h31, classOf, hb64]
      match_lit

/-! ## A finished reader takes nothing more -/

theorem gh_idle (g : asn1.GetHeader) (h : g.phase = 3#u8) (bs : List U8) :
    bs.foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte g = ok g := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [List.foldlM_cons, asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte,
      asn1.GetHeader.Insts.Fictionet_codecParseBytewise.full, h, ih]

/-- The parser `Header::parser(Der)` starts here. -/
theorem parser_der :
    asn1.Header.parser .Der =
      ok (ghAt 0#u8 ⟨.Universal, false, 0#u32⟩ (numAt 0#u128 false) (lenAt 0#u8 false 0#usize)
        0#usize) := by
  have h4 : UScalar.cast .U8 asn1.MAX_LENGTH_OCTETS = 126#u8 := by
    unfold asn1.MAX_LENGTH_OCTETS
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp
  simp only [asn1.Header.parser, asn1.Tag.universal, bind_ok, lift, ber.Base128.new,
    ber.Length.new, h4]
  rfl


theorem gh_length_none (tag : asn1.Tag) (number : ber.Base128) (L : ber.Length) (octets : Usize)
    (b : U8) (l : ber.Length) (hroom : octets.val < Usize.max)
    (hl : ber.Length.Insts.Fictionet_codecParseBytewise.byte L b = ok l) (hout : l.out = none) :
    ∃ o' : Usize, o'.val = octets.val + 1 ∧
      asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte (ghAt 2#u8 tag number L octets) b =
        ok (ghAt 2#u8 tag number l o') := by
  obtain ⟨o', ho', h⟩ := gh_length tag number L octets b l hroom hl
  refine ⟨o', ho', ?_⟩
  rw [h, hout]
  cases l
  simp only at hout
  subst hout
  rfl

theorem gh_length_some (tag : asn1.Tag) (number : ber.Base128) (L : ber.Length) (octets : Usize)
    (b : U8) (l : ber.Length) (r : core.result.Result (parse.Fed ber.Extent) ber.LengthError)
    (hroom : octets.val < Usize.max)
    (hl : ber.Length.Insts.Fictionet_codecParseBytewise.byte L b = ok l) (hout : l.out = some r) :
    ∃ o' : Usize, o'.val = octets.val + 1 ∧
      asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte (ghAt 2#u8 tag number L octets) b =
        ok { ghAt 3#u8 tag number { l with out := none } o' with
          out := some (lengthAnswer tag r) } := by
  obtain ⟨o', ho', h⟩ := gh_length tag number L octets b l hroom hl
  refine ⟨o', ho', ?_⟩
  rw [h, hout]

theorem gh_number_none (tag : asn1.Tag) (N : ber.Base128) (L : ber.Length) (octets : Usize)
    (b : U8) (n : ber.Base128) (hroom : octets.val < Usize.max)
    (hn : ber.Base128.Insts.Fictionet_codecParseBytewise.byte N b = ok n) (hout : n.out = none) :
    ∃ o' : Usize, o'.val = octets.val + 1 ∧
      asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte (ghAt 1#u8 tag N L octets) b =
        ok (ghAt 1#u8 tag n L o') := by
  obtain ⟨o', ho', h⟩ := gh_number tag N L octets b n hroom hn
  refine ⟨o', ho', ?_⟩
  rw [h, hout]
  cases n
  simp only at hout
  subst hout
  rfl

theorem gh_number_some (tag : asn1.Tag) (N : ber.Base128) (L : ber.Length) (octets : Usize)
    (b : U8) (n : ber.Base128) (r : core.result.Result (parse.Fed U128) ber.Base128Error)
    (hroom : octets.val < Usize.max)
    (hn : ber.Base128.Insts.Fictionet_codecParseBytewise.byte N b = ok n) (hout : n.out = some r) :
    ∃ o' : Usize, o'.val = octets.val + 1 ∧
      asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte (ghAt 1#u8 tag N L octets) b =
        ok (numberAnswer tag { n with out := none } L o' r) := by
  obtain ⟨o', ho', h⟩ := gh_number tag N L octets b n hroom hn
  refine ⟨o', ho', ?_⟩
  rw [h, hout]

theorem fold_step {g g1 G : asn1.GetHeader} {b : U8} {rest : List U8}
    (h1 : asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte g b = ok g1)
    (h2 : rest.foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte g1 = ok G) :
    (b :: rest).foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte g = ok G := by
  simp [List.foldlM_cons, h1, h2]

end Asn1HeaderSteps
