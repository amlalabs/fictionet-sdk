import FictionetProtoQuic
import Quic.Facts.Core

/-! # The QUIC reader and writer: facts the codec theorems use

Steps of the translated `quic::wire::Reader` and `Writer`
(`protocols/quic/src/quic/wire.rs`), stated over the octets a reader has
left: `window r`, the octets from its position to the end of its part.
(Not a `module`: the QUIC RFC spec, `QuicProtoSpec`, is not one.) -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic

namespace QuicReaderFacts


set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

theorem value_octs (l : List U8) : Wire.Varint.value (octs l) = Wire.Varint.value l := by
  simp only [Wire.Varint.value, List.map_map]
  rfl

theorem width_oct (b : U8) : Wire.Varint.width (⟨b.bv⟩ : UInt8) = Wire.Varint.width b := rfl

theorem sat_sub_val (a b : Usize) : (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  have ha := a.hBounds
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  simp only [UScalar.val] at ha
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The octets a reader has left. -/
def window (r : quic.wire.Reader) : List U8 :=
  (r.bytes.val.drop r.at.val).take (r.end.val - r.at.val)

/-- A reader whose position and end are inside its octets. -/
def Ok' (r : quic.wire.Reader) : Prop := r.at.val ≤ r.end.val ∧ r.end.val ≤ r.bytes.length

/-- `r'` is `r` moved on by `k` octets. -/
abbrev Adv (r r' : quic.wire.Reader) (k : Nat) : Prop :=
  r'.bytes = r.bytes ∧ r'.end = r.end ∧ r'.at.val = r.at.val + k ∧ r'.at.val ≤ r.end.val

theorem window_length (r : quic.wire.Reader) (h : Ok' r) :
    (window r).length = r.end.val - r.at.val := by
  obtain ⟨h1, h2⟩ := h
  simp only [Slice.length] at h2
  simp only [window, List.length_take, List.length_drop]
  omega

theorem window_adv {r r' : quic.wire.Reader} {k : Nat} (a : Adv r r' k) :
    window r' = (window r).drop k := by
  obtain ⟨hb, he, ha, hle⟩ := a
  simp only [window, hb, he, ha, List.drop_take, List.drop_drop]
  congr 1
  omega

theorem adv_ok {r r' : quic.wire.Reader} {k : Nat} (h : Ok' r) (a : Adv r r' k) : Ok' r' := by
  obtain ⟨hb, he, ha, hle⟩ := a
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [he]; exact hle
  · rw [he, hb]; exact h2

theorem left_val (r : quic.wire.Reader) :
    quic.wire.Reader.left r = ok (core.num.Usize.saturating_sub r.end r.at) := rfl


theorem span_spec (r : quic.wire.Reader) (count : Usize) (h : Ok' r) :
    quic.wire.Reader.span r count ⦃ res r' =>
      match res with
      | .Ok sp => count.val ≤ r.end.val - r.at.val ∧ Adv r r' count.val ∧
          sp.start = r.at ∧ sp.end = r'.at
      | .Err e => e = .Cut ∧ r.end.val - r.at.val < count.val ∧ r' = r ⦄ := by
  obtain ⟨h1, h2⟩ := h
  have hs := sat_sub_val r.end r.at
  unfold quic.wire.Reader.span
  simp only [left_val, bind_ok]
  by_cases hc : r.end.val - r.at.val < count.val
  · have hc' : count > core.num.Usize.saturating_sub r.end r.at := by scalar_tac
    simp only [hc', ↓reduceIte, spec_ok]
    exact ⟨rfl, hc, rfl⟩
  · have hc' : ¬ count > core.num.Usize.saturating_sub r.end r.at := by scalar_tac
    simp only [hc', ↓reduceIte]
    step as ⟨i1, hi1⟩
    refine ⟨by omega, by omega, by omega⟩

theorem byte_spec (r : quic.wire.Reader) (h : Ok' r) :
    quic.wire.Reader.byte r ⦃ res r' =>
      match res with
      | .Ok b => window r = b :: window r' ∧ Adv r r' 1
      | .Err e => e = .Cut ∧ window r = [] ∧ r' = r ⦄ := by
  obtain ⟨h1, h2⟩ := h
  have hs := sat_sub_val r.end r.at
  unfold quic.wire.Reader.byte
  simp only [left_val, bind_ok]
  by_cases hz : r.end.val - r.at.val = 0
  · have hz' : core.num.Usize.saturating_sub r.end r.at = 0#usize := by scalar_tac
    simp only [hz', ↓reduceIte, spec_ok]
    refine ⟨rfl, ?_, rfl⟩
    simp only [window, hz, List.take_zero]
  · have hz' : ¬ core.num.Usize.saturating_sub r.end r.at = 0#usize := by scalar_tac
    simp only [hz', ↓reduceIte]
    have hlt : r.at.val < r.bytes.length := by scalar_tac
    step as ⟨b, hb⟩
    step as ⟨i1, hi1⟩
    refine ⟨?_, rfl, rfl, by simp only; omega, by simp only; omega⟩
    simp only [window, hi1, hb]
    simp only [Slice.length] at hlt
    rw [List.drop_eq_getElem_cons hlt]
    rw [show r.end.val - r.at.val = (r.end.val - (r.at.val + 1)) + 1 by omega, List.take_succ_cons]


theorem or_byte (a : Nat) (b : Nat) (hb : b < 256) : (a <<< 8) ||| b = a * 256 + b := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hb), Nat.shiftLeft_eq]

theorem number_loop_spec (self : quic.wire.Reader) (i : Usize)
    (hi : i.val ≤ self.bytes.length) :
    ∀ (n : Nat) (value : U64) (at' : Usize), i.val = at'.val + n → n ≤ 8 →
      value.val < 256 ^ (8 - n) →
      quic.wire.Reader.number_loop self i value at' ⦃ s a e v =>
        s = self.bytes ∧ a = self.at ∧ e = self.end ∧
        v.val = value.val * 256 ^ n + Wire.beNat ((self.bytes.val.drop at'.val).take n) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro value at' hn _ _
    rw [quic.wire.Reader.number_loop]
    have : ¬ at' < i := by scalar_tac
    simp only [this, ↓reduceIte, spec_ok, List.take_zero, Wire.beNat, List.foldl_nil]
    simp
  | succ n ih =>
    intro value at' hn h8 hv
    rw [quic.wire.Reader.number_loop]
    have : at' < i := by scalar_tac
    simp only [this, ↓reduceIte]
    have hp : 256 ^ (8 - n) = 256 ^ (8 - (n + 1)) * 256 := by
      rw [← Nat.pow_succ]; congr 1; omega
    have hv256 : value.val * 256 < 2 ^ 64 := by
      have h1 : 256 ^ (8 - n) ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      have : value.val * 256 < 256 ^ (8 - n) := by
        rw [hp]; exact Nat.mul_lt_mul_of_pos_right hv (by decide)
      have h64 : (256 : Nat) ^ 8 = 2 ^ 64 := by norm_num
      omega
    step as ⟨i1, hi1, _⟩
    have hlt : at'.val < self.bytes.length := by scalar_tac
    step as ⟨b, hb⟩
    simp only [lift, bind_ok]
    step as ⟨at1, hat1⟩
    have hb256 : b.val < 256 := by scalar_tac
    have hi1' : i1.val = value.val * 256 := by
      rw [hi1]
      simp only [Nat.shiftLeft_eq, U64.size]
      have h64 : (2:Nat) ^ U64.numBits = 2 ^ 64 := by simp [U64.numBits]
      rw [h64, show (2:Nat) ^ 8 = 256 by norm_num, Nat.mod_eq_of_lt hv256]
    have hv1 : (i1 ||| core.convert.num.FromU64U8.from b).val = value.val * 256 + b.val := by
      rw [UScalar.val_or, hi1', core.convert.num.FromU64U8.from_val_eq]
      have := or_byte value.val b.val hb256
      rw [Nat.shiftLeft_eq] at this
      simpa using this
    step with ih (i1 ||| core.convert.num.FromU64U8.from b) at1 (by omega) (by omega) (by
        rw [hv1]
        have : value.val + 1 ≤ 256 ^ (8 - (n + 1)) := hv
        rw [hp]; nlinarith) as ⟨s, a, e, v, hs, ha, he, hvv⟩
    refine ⟨hs, ha, he, ?_⟩
    rw [hvv, hv1, hat1]
    simp only [Slice.length] at hlt
    rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons, Wire.beNat_cons, List.length_take,
      List.length_drop, hb]
    have hmin : min n (self.bytes.val.length - (at'.val + 1)) = n := by
      simp only [Slice.length] at hi; omega
    rw [hmin, Nat.pow_succ]
    ring


theorem window_cons (r : quic.wire.Reader) (h : Ok' r) (hz : r.end.val - r.at.val ≠ 0) :
    ∃ (hlt : r.at.val < r.bytes.val.length), window r = r.bytes.val[r.at.val] ::
      (window r).drop 1 := by
  obtain ⟨h1, h2⟩ := h
  simp only [Slice.length] at h2
  have hlt : r.at.val < r.bytes.val.length := by omega
  refine ⟨hlt, ?_⟩
  simp only [window]
  rw [List.drop_eq_getElem_cons hlt,
    show r.end.val - r.at.val = (r.end.val - r.at.val - 1) + 1 by omega, List.take_succ_cons]
  simp

theorem number_spec (r : quic.wire.Reader) (h : Ok' r) (width : Usize) (hw : width.val ≤ 8) :
    quic.wire.Reader.number r width ⦃ res r' =>
      match res with
      | .Ok v => width.val ≤ r.end.val - r.at.val ∧ Adv r r' width.val ∧
          v.val = Wire.beNat ((window r).take width.val)
      | .Err e => e = .Cut ∧ r.end.val - r.at.val < width.val ∧ r' = r ⦄ := by
  unfold quic.wire.Reader.number
  step with span_spec r width h as ⟨res, r1, hres⟩
  cases res with
  | Err e =>
    simp only at hres
    obtain ⟨he, hlt, hr⟩ := hres
    subst he hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, hlt]
  | Ok sp =>
    obtain ⟨hle, hb, he, ha, hae, hs, hend⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hbound : sp.end.val ≤ r1.bytes.length := by
      rw [hend, hb]; obtain ⟨_, h2⟩ := h; omega
    step with number_loop_spec r1 sp.end hbound width.val 0#u64 sp.start
      (by rw [hs, hend, ha]) hw (by simp)
      as ⟨s, a, e, v, hs', ha', he', hv⟩
    subst hs' ha' he'
    refine ⟨hle, hb, he, ha, hae, ?_⟩
    rw [hv, hs, hb]
    simp only [Nat.zero_mul, Nat.zero_add, window]
    rw [List.take_take, Nat.min_eq_left hle]


theorem width_lt (b : U8) : b.val / 64 < 4 := by
  have := b.hBounds
  simp only [UScalarTy.U8_numBits_eq] at this
  omega

theorem value_u8 (l : List U8) : Wire.Varint.value l = Wire.beNat l := by
  unfold Wire.Varint.value
  congr
  exact List.map_id l

theorem width_u8 (b : U8) : Wire.Varint.width b = 2 ^ (b.val / 64) := rfl

theorem decode_window (r : quic.wire.Reader) (h : Ok' r) (hz : r.end.val - r.at.val ≠ 0) :
    ∃ (hlt : r.at.val < r.bytes.val.length),
      Wire.Varint.decode (window r) =
        if (window r).length < 2 ^ (r.bytes.val[r.at.val].val / 64) then none
        else some (Wire.beNat ((window r).take (2 ^ (r.bytes.val[r.at.val].val / 64))) %
            2 ^ (8 * 2 ^ (r.bytes.val[r.at.val].val / 64) - 2),
          (window r).drop (2 ^ (r.bytes.val[r.at.val].val / 64))) := by
  obtain ⟨hlt, hw⟩ := window_cons r h hz
  refine ⟨hlt, ?_⟩
  conv_lhs => rw [hw]
  simp only [Wire.Varint.decode, width_u8, value_u8]
  rw [← hw]

theorem varint_spec (r : quic.wire.Reader) (h : Ok' r) :
    quic.wire.Reader.varint r ⦃ res r' =>
      match res with
      | .Ok v => Adv r r' v.width.val ∧
          Wire.Varint.decode (window r) = some (v.value.val, window r')
      | .Err e => e = .Cut ∧ Wire.Varint.decode (window r) = none ∧ r' = r ⦄ := by
  have hs := sat_sub_val r.end r.at
  unfold quic.wire.Reader.varint
  simp only [left_val, bind_ok]
  by_cases hz : r.end.val - r.at.val = 0
  · have hz' : core.num.Usize.saturating_sub r.end r.at = 0#usize := by scalar_tac
    simp only [hz', ↓reduceIte, spec_ok]
    refine ⟨rfl, ?_, rfl⟩
    simp only [window, hz, List.take_zero]
    rfl
  · have hz' : ¬ core.num.Usize.saturating_sub r.end r.at = 0#usize := by scalar_tac
    simp only [hz', ↓reduceIte]
    obtain ⟨hlt, hw⟩ := window_cons r h hz
    have hlt' : r.at.val < r.bytes.length := hlt
    step as ⟨first, hfirst⟩
    step as ⟨i1, hi1, _⟩
    have hi1' : i1.val = first.val / 64 := by
      rw [hi1, Nat.shiftRight_eq_div_pow]
    have h4 := width_lt first
    have hy : i1.val < System.Platform.numBits := by
      rcases System.Platform.numBits_eq with h' | h' <;> omega
    step as ⟨width, hwidth, _⟩
    have hwidth' : width.val = 2 ^ (first.val / 64) := by
      rw [hwidth, Nat.shiftLeft_eq, hi1', Nat.one_mul]
      apply Nat.mod_eq_of_lt
      have : 2 ^ (first.val / 64) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      have : (2:Nat) ^ 3 < Usize.size := by
        rw [Usize.size, Usize.numBits_def, UScalarTy.Usize_numBits_eq]
        rcases System.Platform.numBits_eq with h' | h' <;> rw [h'] <;> decide
      omega
    have hw8 : width.val ≤ 8 := by
      rw [hwidth']
      have : 2 ^ (first.val / 64) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    obtain ⟨_, hdec⟩ := decode_window r h hz
    rw [← hfirst, ← hwidth'] at hdec
    have hlen := window_length r h
    step with number_spec r h width hw8 as ⟨res, r1, hres⟩
    cases res with
    | Err e =>
      obtain ⟨he, hlt2, hr⟩ := hres
      subst he
      rw [hr]
      have hshort : (window r).length < width.val := by omega
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, hdec, hshort]
    | Ok val =>
      obtain ⟨hle, hb, he, ha, hae, hval⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hw1 : 1 ≤ width.val := by rw [hwidth']; exact Nat.one_le_two_pow
      step as ⟨i2, hi2⟩
      have hi22 : 2 ≤ i2.val := by omega
      step as ⟨shift, hshift⟩
      have hsh : shift.val < 64 := by omega
      step as ⟨i3, hi3, _⟩
      have hi3' : i3.val = 2 ^ shift.val := by
        rw [hi3, Nat.shiftLeft_eq, Nat.one_mul]
        apply Nat.mod_eq_of_lt
        have : 2 ^ shift.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hsh
        simpa [U64.size, U64.numBits] using this
      have hpos : 1 ≤ i3.val := by rw [hi3']; exact Nat.one_le_two_pow
      step as ⟨i4, hi4⟩
      simp only [lift, bind_ok, spec_ok]
      have hcast : (UScalar.cast UScalarTy.U8 width).val = width.val := by
        rw [UScalar.cast_val_eq]; simp only [UScalarTy.U8_numBits_eq]; omega
      refine ⟨hb, he, by rw [ha, hcast], by omega, ?_⟩
      have hlong : ¬ (window r).length < width.val := by omega
      rw [hdec, window_adv ⟨hb, he, ha, hae⟩, UScalar.val_and, hi4, hi3',
        hval, Nat.and_two_pow_sub_one_eq_mod, hshift, hi2, Nat.mul_comm 8]
      simp only [hlong, ↓reduceIte]

end QuicReaderFacts
