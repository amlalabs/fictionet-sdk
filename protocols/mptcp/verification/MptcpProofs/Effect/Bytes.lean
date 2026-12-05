import FictionetProtoMptcp
import WirePrelude

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp

namespace MptcpProofs.Effect

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem returns {α : Type} {result : Result α} {post : α → Prop} (h : result ⦃ post ⦄) :
    ∃ value, result = .ok value ∧ post value := by
  cases result <;> simp_all

/-! ## Protocol constants -/

theorem kind_eq : mptcp.KIND = 30#u8 := by unfold mptcp.KIND; rfl
theorem max_len_eq : mptcp.MAX_LEN = 40#usize := by unfold mptcp.MAX_LEN; rfl
theorem max_remove_ids_eq : mptcp.MAX_REMOVE_IDS = ok 37#usize := by
  unfold mptcp.MAX_REMOVE_IDS mptcp.MAX_LEN
  obtain ⟨z, hz, hzv⟩ := returns (Usize.sub_spec (x := 40#usize) (y := 3#usize) (by scalar_tac))
  rw [hz]
  congr 1
  exact UScalar.eq_of_val_eq (by simpa using hzv)

theorem version_eq : mptcp.VERSION = 1#u8 := by unfold mptcp.VERSION; rfl
theorem low_flag_eq : mptcp.LOW_FLAG = 1#u8 := by unfold mptcp.LOW_FLAG; rfl
theorem capable_a_eq : mptcp.CAPABLE_A = 128#u8 := by unfold mptcp.CAPABLE_A; rfl
theorem capable_b_eq : mptcp.CAPABLE_B = 64#u8 := by unfold mptcp.CAPABLE_B; rfl
theorem capable_c_eq : mptcp.CAPABLE_C = 32#u8 := by unfold mptcp.CAPABLE_C; rfl
theorem alg_all_eq : mptcp.algorithm.ALL = 31#u8 := by unfold mptcp.algorithm.ALL; rfl
theorem alg_all_v0_eq : mptcp.algorithm.ALL_V0 = 63#u8 := by unfold mptcp.algorithm.ALL_V0; rfl
theorem alg_hmac_sha256_eq : mptcp.algorithm.HMAC_SHA256 = 1#u8 := by
  unfold mptcp.algorithm.HMAC_SHA256; rfl
theorem dss_ack_eq : mptcp.DSS_ACK = 1#u8 := by unfold mptcp.DSS_ACK; rfl
theorem dss_long_ack_eq : mptcp.DSS_LONG_ACK = 2#u8 := by unfold mptcp.DSS_LONG_ACK; rfl
theorem dss_mapping_eq : mptcp.DSS_MAPPING = 4#u8 := by unfold mptcp.DSS_MAPPING; rfl
theorem dss_long_dsn_eq : mptcp.DSS_LONG_DSN = 8#u8 := by unfold mptcp.DSS_LONG_DSN; rfl
theorem dss_data_fin_eq : mptcp.DSS_DATA_FIN = 16#u8 := by unfold mptcp.DSS_DATA_FIN; rfl

/-! ## Buffer readers -/

theorem arr_index {n : Usize} (a : Std.Array U8 n) (i : Usize) (h : i.val < n.val) :
    Std.Array.index_usize a i = ok a.val[i.val]! := by
  unfold Std.Array.index_usize
  have h' : i.val < a.val.length := by simp [h]
  have : a[i]? = some a.val[i.val] := by
    simp [Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem h']
  rw [this]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h']

theorem octet_effect (buf : Std.Array U8 40#usize) (i : Usize) :
    mptcp.octet buf i = ok (buf.val.getD i.val 0#u8) := by
  unfold mptcp.octet
  by_cases h : i.val < 40
  · have hl : i < mptcp.MAX_LEN := by
      show i.val < mptcp.MAX_LEN.val
      rw [max_len_eq]
      exact h
    simp only [hl, ↓reduceIte]
    rw [arr_index buf i (by simpa using h)]
    simp [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rfl
  · have hl : ¬ i < mptcp.MAX_LEN := by
      show ¬ i.val < mptcp.MAX_LEN.val
      rw [max_len_eq]
      have h40 : (40#usize).val = 40 := rfl
      omega
    simp only [hl, ↓reduceIte]
    have hlen : buf.val.length ≤ i.val := by simp; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

theorem shl8 (x : U64) : x <<< 8#i32 = ok ⟨x.bv.shiftLeft 8⟩ := by
  show UScalar.shiftLeft_IScalar x 8#i32 = _
  rfl

theorem push_val (x : U64) (b : U8) :
    ((⟨x.bv.shiftLeft 8⟩ : U64) ||| core.convert.num.FromU64U8.from b).val =
      (x.val * 256 + b.val) % 18446744073709551616 := by
  rw [UScalar.val_or, core.convert.num.FromU64U8.from_val_eq]
  have hb : b.val < 2 ^ 8 := by have := b.hBounds; simpa using this
  have hs : (⟨x.bv.shiftLeft 8⟩ : U64).val = (x.val % 72057594037927936) <<< 8 := by
    show (x.bv <<< 8).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    show (x.val * 2 ^ 8) % 2 ^ 64 = _
    omega
  rw [hs, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
  omega

theorem saturating_add_eq (x y : Usize) (h : x.val + y.val < 4294967296) :
    core.num.Usize.saturating_add x y = UScalar.ofNatCore (x.val + y.val) (by scalar_tac) := by
  apply UScalar.eq_of_val_eq
  rw [core.num.Usize.saturating_add_val_eq]
  simp [UScalar.max]
  scalar_tac

theorem usize_succ (i : Usize) (h : i.val < 4294967295) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  obtain ⟨z, hz, hzv⟩ := returns (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

theorem mod64 (a c b : Nat) : (a % 18446744073709551616 * c + b) % 18446744073709551616 =
    (a * c + b) % 18446744073709551616 := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

theorem be_loop_effect (buf : Std.Array U8 40#usize) (start width : Usize) :
    ∀ (k : Nat) (value : U64) (i : Usize), width.val - i.val = k → i.val ≤ width.val →
      width.val ≤ 8 → start.val + width.val ≤ 40 →
      ∃ x, mptcp.be_loop buf start width value i = ok x ∧
        x.val = (value.val * 256 ^ k +
          Wire.beNat ((buf.val.drop (start.val + i.val)).take k)) % 18446744073709551616 := by
  intro k
  induction k with
  | zero =>
    intro value i hk hi hw hs
    have hi' : ¬ i < width := by show ¬ i.val < width.val; omega
    refine ⟨value, ?_, ?_⟩
    · unfold mptcp.be_loop
      simp only [hi', ↓reduceIte]
    · simp
  | succ k ih =>
    intro value i hk hi hw hs
    have hi' : i < width := by show i.val < width.val; omega
    have hadd : start.val + i.val < 4294967296 := by omega
    obtain ⟨i5, hi5, hi5v⟩ := usize_succ i (by omega)
    have hpos : start.val + i.val < buf.val.length := by simp; omega
    obtain ⟨x, hx, hxv⟩ := ih (⟨value.bv.shiftLeft 8⟩ ||| core.convert.num.FromU64U8.from
      (buf.val.getD (start.val + i.val) 0#u8)) i5 (by omega) (by omega) hw hs
    refine ⟨x, ?_, ?_⟩
    · unfold mptcp.be_loop
      simp only [hi', ↓reduceIte, shl8, lift, bind_ok, saturating_add_eq start i hadd, octet_effect,
        UScalar.ofNatCore_val_eq, hi5]
      exact hx
    · rw [hxv, push_val]
      have hdrop : buf.val.drop (start.val + i.val) =
          buf.val[start.val + i.val] :: buf.val.drop (start.val + i5.val) := by
        rw [hi5v, ← Nat.add_assoc, List.drop_eq_getElem_cons hpos]
      have hlen : ((buf.val.drop (start.val + i5.val)).take k).length = k := by
        simp; omega
      rw [hdrop, List.take_succ_cons, Wire.beNat_cons, hlen,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
      rw [mod64, pow_succ]
      congr 1
      ring

theorem be_val_effect (buf : Std.Array U8 40#usize) (start width : Usize) (hw : width.val ≤ 8)
    (hs : start.val + width.val ≤ 40) :
    ∃ x, mptcp.be buf start width = ok x ∧
      x.val = Wire.beNat ((buf.val.drop start.val).take width.val) := by
  obtain ⟨x, hx, hxv⟩ := be_loop_effect buf start width width.val 0#u64 0#usize (by simp)
    (by simp) hw hs
  refine ⟨x, hx, ?_⟩
  have h0 : (0#u64).val = 0 := rfl
  have h1 : (0#usize).val = 0 := rfl
  rw [hxv, h0, h1, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  apply Nat.mod_eq_of_lt
  have hl := Wire.beNat_lt ((buf.val.drop start.val).take width.val)
  have hlen : ((buf.val.drop start.val).take width.val).length ≤ 8 := by simp; omega
  calc _ < 256 ^ ((buf.val.drop start.val).take width.val).length := hl
    _ ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hlen
    _ = 18446744073709551616 := by norm_num

def beOf (buf : Std.Array U8 40#usize) (start width : Usize) : U64 :=
  ⟨BitVec.ofNat 64 (Wire.beNat ((buf.val.drop start.val).take width.val))⟩

theorem beNat_small (l : List U8) (hl : l.length ≤ 8) : Wire.beNat l < 18446744073709551616 := by
  have h := Wire.beNat_lt l
  calc _ < 256 ^ l.length := h
    _ ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hl
    _ = 18446744073709551616 := by norm_num

theorem be_effect (buf : Std.Array U8 40#usize) (start width : Usize) (hw : width.val ≤ 8)
    (hs : start.val + width.val ≤ 40) : mptcp.be buf start width = ok (beOf buf start width) := by
  obtain ⟨x, hx, hxv⟩ := be_val_effect buf start width hw hs
  rw [hx]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hxv]
  show _ = (BitVec.ofNat 64 _).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (beNat_small _ (by simp; omega))]

@[simp] theorem beOf_val (buf : Std.Array U8 40#usize) (start width : Usize) (hw : width.val ≤ 8) :
    (beOf buf start width).val = Wire.beNat ((buf.val.drop start.val).take width.val) := by
  show (BitVec.ofNat 64 _).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (beNat_small _ (by simp; omega))]

theorem update_eq {N : Usize} (out : Std.Array U8 N) (i : Usize) (v : U8) (h : i.val < N.val) :
    ∃ a : Std.Array U8 N, Std.Array.update out i v = ok a ∧ a.val = out.val.set i.val v := by
  have hiout : i.val < out.val.length := by simp; omega
  refine ⟨Std.Array.set out i v, ?_, by simp [Std.Array.set]⟩
  unfold Std.Array.update
  simp only [Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem hiout]
  rfl

theorem octets_loop_effect {N : Usize} (buf : Std.Array U8 40#usize) (start : Usize) :
    ∀ (k : Nat) (out : Std.Array U8 N) (i : Usize), N.val - i.val = k → i.val ≤ N.val →
      start.val + N.val ≤ 40 → out.val.take i.val = (buf.val.drop start.val).take i.val →
      ∃ y, mptcp.octets_loop buf start out i = ok y ∧ y.val = (buf.val.drop start.val).take N.val := by
  intro k
  induction k with
  | zero =>
    intro out i hk hi hs hout
    have hi' : ¬ i < N := by show ¬ i.val < N.val; omega
    refine ⟨out, ?_, ?_⟩
    · unfold mptcp.octets_loop
      simp only [hi', ↓reduceIte]
    · have hiN : i.val = N.val := by omega
      rw [← hiN, ← hout, List.take_of_length_le (by simp; omega)]
  | succ k ih =>
    intro out i hk hi hs hout
    have hi' : i < N := by show i.val < N.val; omega
    have hadd : start.val + i.val < 4294967296 := by omega
    obtain ⟨i3, hi3, hi3v⟩ := usize_succ i (by omega)
    have hpos : start.val + i.val < buf.val.length := by simp; omega
    obtain ⟨a, hupd, hav⟩ := update_eq out i (buf.val.getD (start.val + i.val) 0#u8) (by omega)
    have ha : a.val.take i3.val = (buf.val.drop start.val).take i3.val := by
      have hiout : i.val < out.val.length := by simp; omega
      have hidrop : i.val < (buf.val.drop start.val).length := by simp; omega
      rw [hi3v, hav, List.take_add_one, List.take_add_one, List.take_set_of_le (Nat.le_refl _), hout,
        List.getElem?_set_self hiout, List.getElem?_drop]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos]
    obtain ⟨y, hy, hyv⟩ := ih a i3 (by omega) (by omega) hs ha
    refine ⟨y, ?_, hyv⟩
    unfold mptcp.octets_loop
    simp only [hi', ↓reduceIte, lift, bind_ok, saturating_add_eq start i hadd, octet_effect,
      UScalar.ofNatCore_val_eq, hupd, hi3]
    exact hy

theorem octets_val_effect (N : Usize) (buf : Std.Array U8 40#usize) (start : Usize)
    (hs : start.val + N.val ≤ 40) :
    ∃ y, mptcp.octets N buf start = ok y ∧ y.val = (buf.val.drop start.val).take N.val := by
  unfold mptcp.octets
  exact octets_loop_effect buf start N.val _ 0#usize (by simp) (by simp) hs (by simp)

def octetsOf (N : Usize) (buf : Std.Array U8 40#usize) (start : Usize)
    (hs : start.val + N.val ≤ 40) : Std.Array U8 N :=
  Std.Array.make N ((buf.val.drop start.val).take N.val) (by simp; omega)

@[simp] theorem octetsOf_val (N : Usize) (buf : Std.Array U8 40#usize) (start : Usize)
    (hs : start.val + N.val ≤ 40) :
    (octetsOf N buf start hs).val = (buf.val.drop start.val).take N.val := by
  simp [octetsOf]

theorem octets_effect (N : Usize) (buf : Std.Array U8 40#usize) (start : Usize)
    (hs : start.val + N.val ≤ 40) :
    mptcp.octets N buf start = ok (octetsOf N buf start hs) := by
  obtain ⟨y, hy, hyv⟩ := octets_val_effect N buf start hs
  rw [hy]
  congr 1
  exact Std.Array.ext _ _ (by rw [octetsOf_val]; exact hyv)

/-! ## Spans -/

def SpanIn (sp : fictionet_codec.parse.Span) (bytes : Slice U8) : Prop :=
  sp.start.val ≤ sp.«end».val ∧ sp.«end».val ≤ bytes.length

theorem span_of_effect {sp : fictionet_codec.parse.Span} {bytes : Slice U8} (h : SpanIn sp bytes) :
    ∃ s : Slice U8, fictionet_codec.parse.Span.of sp bytes = ok (some s) ∧
      s.val = List.slice sp.start.val sp.«end».val bytes.val := by
  have hc : sp.start ≤ sp.«end» ∧ sp.«end».val ≤ bytes.length := h
  refine ⟨?s, ?h1, ?h2⟩
  case h1 =>
    unfold fictionet_codec.parse.Span.of
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice,
      core.slice.index.SliceIndexRangeUsizeSlice.get, hc, and_self, ↓reduceIte]
    rfl
  case h2 => simp

theorem span_none_effect {sp : fictionet_codec.parse.Span} {bytes : Slice U8}
    (h : ¬ SpanIn sp bytes) :
    fictionet_codec.parse.Span.of sp bytes = ok none := by
  have hc : ¬ (sp.start ≤ sp.«end» ∧ sp.«end».val ≤ bytes.length) := h
  unfold fictionet_codec.parse.Span.of
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.get, hc, ↓reduceIte]

/-! ## Scalar and bit helpers -/

theorem u8_bit_and (x : U8) (m : U8) (k : Nat) (hm : m.val = 2 ^ k) (hk : k < 8) :
    ((x &&& m) != 0#u8) = (x.val / 2 ^ k % 2 == 1) := by
  have hv : (x &&& m).val = (x.val.testBit k).toNat * 2 ^ k := by
    rw [UScalar.val_and, hm, Nat.and_two_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq] at hv
  by_cases hb : x.val / 2 ^ k % 2 = 1
  · have hne : x &&& m ≠ 0#u8 := by
      intro e
      rw [e] at hv
      simp [hb] at hv
    simp [hne, hb]
  · have he : x &&& m = 0#u8 := UScalar.eq_of_val_eq (by rw [hv]; simp [hb])
    simp [he, hb]

theorem u8_and_mod (x : U8) (m : U8) (k : Nat) (hm : m.val = 2 ^ k - 1) :
    (x &&& m).val = x.val % 2 ^ k := by
  rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod]

theorem u8_and_zero (x : U8) (m : U8) (k : Nat) (hm : m.val = 2 ^ k) (hk : k < 8) :
    ((x &&& m) = 0#u8) = ¬ (x.val / 2 ^ k % 2 = 1) := by
  have h := u8_bit_and x m k hm hk
  apply propext
  constructor
  · intro e
    rw [e] at h
    simp at h
    intro h1
    simp [h1] at h
  · intro hn
    by_contra e
    have : ((x &&& m) != 0#u8) = true := by simp [e]
    rw [h] at this
    simp at this
    exact hn this

theorem u8_add_eq (x y : U8) (h : x.val + y.val < 256) :
    x + y = ok (UScalar.ofNatCore (x.val + y.val) (by scalar_tac)) := by
  obtain ⟨z, hz, hzv⟩ := returns (U8.add_spec (x := x) (y := y) (by scalar_tac))
  rw [hz]
  congr 1
  exact UScalar.eq_of_val_eq (by simpa using hzv)

theorem usize_add_eq (x y : Usize) (h : x.val + y.val < 4294967296) :
    x + y = ok (UScalar.ofNatCore (x.val + y.val) (by scalar_tac)) := by
  obtain ⟨z, hz, hzv⟩ := returns (Usize.add_spec (x := x) (y := y) (by scalar_tac))
  rw [hz]
  congr 1
  exact UScalar.eq_of_val_eq (by simpa using hzv)

theorem u8_checked_sub_some (x y : U8) (h : y.val ≤ x.val) :
    U8.checked_sub x y = some (UScalar.ofNatCore (x.val - y.val) (by scalar_tac)) := by
  have spec := U8.checked_sub_bv_spec x y
  cases hs : U8.checked_sub x y with
  | none => rw [hs] at spec; simp at spec; omega
  | some z =>
    rw [hs] at spec
    exact congrArg some (UScalar.eq_of_val_eq (by simp at spec ⊢; omega))

theorem u8_checked_sub_none (x y : U8) (h : x.val < y.val) : U8.checked_sub x y = none := by
  have spec := U8.checked_sub_bv_spec x y
  cases hs : U8.checked_sub x y with
  | none => rfl
  | some z => rw [hs] at spec; simp at spec; omega

theorem u8_eq_zero (x : U8) : (x = 0#u8) = (x.val = 0) := by
  apply propext
  constructor
  · intro e; rw [e]; rfl
  · intro e; exact UScalar.eq_of_val_eq (by rw [e]; rfl)

theorem u8_bne_lit (x : U8) (n : Nat) (h : n < 2 ^ UScalarTy.U8.numBits) :
    (x != UScalar.ofNatCore n h) = !decide (x.val = n) := by
  by_cases e : x.val = n
  · have : x = UScalar.ofNatCore n h := UScalar.eq_of_val_eq (by simp [e])
    simp [this, e]
  · have : x ≠ UScalar.ofNatCore n h := fun he => e (by rw [he]; simp)
    simp [this, e]

theorem u8_eq_lit (x : U8) (n : Nat) (h : n < 2 ^ UScalarTy.U8.numBits) :
    (x = UScalar.ofNatCore n h) = (x.val = n) := by
  apply propext
  constructor
  · intro e; rw [e]; simp
  · intro e; exact UScalar.eq_of_val_eq (by simp [e])

theorem u8_lit {L : U8} {n : Nat} (h : L.val = n) (hn : n < 256) :
    L = (⟨BitVec.ofNat _ n⟩ : U8) := by
  apply UScalar.eq_of_val_eq
  rw [h]
  show n = (BitVec.ofNat 8 n).toNat
  rw [BitVec.toNat_ofNat]
  omega

theorem lit_ne {L : U8} {n : Nat} (h : L = (⟨BitVec.ofNat _ n⟩ : U8) → False) (hn : n < 256) :
    L.val ≠ n := by
  intro e
  apply h
  exact u8_lit e hn

theorem shr4 (x : U8) : x >>> 4#i32 = ok ⟨x.bv.ushiftRight 4⟩ := by
  show UScalar.shiftRight_IScalar x 4#i32 = _
  rfl

theorem shr4_val (x : U8) : (⟨x.bv.ushiftRight 4⟩ : U8).val = x.val / 16 := by
  show (x.bv >>> 4).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem low_eq (x : U8) : ((x &&& mptcp.LOW_FLAG) != 0#u8) = (x.val % 16 % 2 == 1) := by
  rw [u8_bit_and x _ 0 (by rw [low_flag_eq]; rfl) (by decide)]
  have : x.val % 16 % 2 = x.val % 2 := Nat.mod_mod_of_dvd _ (by decide)
  simp [this]

theorem nibble_val (x : U8) : (x &&& 15#u8).val = x.val % 16 :=
  u8_and_mod x _ 4 (by rfl)

theorem kind_bne (b : U8) : (b != mptcp.KIND) = !decide (b.val = 30) := by
  rw [kind_eq]
  exact u8_bne_lit b 30 (by decide)

theorem u16_bne_zero (x : U16) : (x != 0#u16) = !decide (x.val = 0) := by
  by_cases e : x.val = 0
  · have : x = 0#u16 := UScalar.eq_of_val_eq (by rw [e]; rfl)
    simp [this, e]
  · have : x ≠ 0#u16 := fun he => e (by rw [he]; rfl)
    simp [this, e]

end MptcpProofs.Effect
