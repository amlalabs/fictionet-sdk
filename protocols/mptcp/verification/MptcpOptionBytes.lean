import FictionetProtoMptcp
import Mptcp.Facts.Core

/-! # The MPTCP option buffer and its readers

The parser keeps an option's octets in a forty-octet buffer
(`Parser::bytes`, the most a TCP option has) and decodes it with three
readers: `octet` (one octet, zero past the buffer), `be` (a big-endian
number of at most eight octets) and `octets` (a copy of `N` octets). Each
is stated here over the list the buffer holds. `wire` maps translated
octets to the spec's `UInt8`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp

namespace MptcpOptionBytes

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem returns {α : Type} {result : Result α} {post : α → Prop} (h : result ⦃ post ⦄) :
    ∃ value, result = .ok value ∧ post value := by
  cases result <;> simp_all

/-- Translated octets as the spec reads them. -/
abbrev wire (l : List U8) : List UInt8 := l.map (fun x => UInt8.ofBitVec x.bv)

@[simp] theorem wire_length (l : List U8) : (wire l).length = l.length := by simp [wire]

theorem unwire (l : List U8) : (wire l).map (fun b : UInt8 => (⟨b.toBitVec⟩ : U8)) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [wire, List.map_cons, List.map_map] at ih ⊢
    rw [ih]

/-- The spec's big-endian value of translated octets is the prelude's. -/
theorem beNat_wire (l : List U8) : MptcpSpec.beNat (wire l) = Wire.beNat l := by
  simp only [MptcpSpec.beNat]
  rw [unwire]

theorem arr_index {n : Usize} (a : Std.Array U8 n) (i : Usize) (h : i.val < n.val) :
    Std.Array.index_usize a i = ok a.val[i.val]! := by
  unfold Std.Array.index_usize
  have h' : i.val < a.val.length := by simp [h]
  have : a[i]? = some a.val[i.val] := by
    simp [Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem h']
  rw [this]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h']

theorem octet_eq (buf : Std.Array U8 40#usize) (i : Usize) :
    mptcp.octet buf i = ok (buf.val.getD i.val 0#u8) := by
  unfold mptcp.octet
  by_cases h : i.val < 40
  · have hl : i < mptcp.MAX_LEN := by
      show i.val < mptcp.MAX_LEN.val
      simp [mptcp.MAX_LEN]
      exact h
    simp only [hl, ↓reduceIte]
    rw [arr_index buf i (by simpa using h)]
    simp [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rfl
  · have hl : ¬ i < mptcp.MAX_LEN := by
      show ¬ i.val < mptcp.MAX_LEN.val
      simp [mptcp.MAX_LEN]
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

/-- `be` reads `width` octets from `start` as a big-endian number. -/
theorem be_loop_val (buf : Std.Array U8 40#usize) (start width : Usize) :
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
      simp only [hi', ↓reduceIte, shl8, lift, bind_ok, saturating_add_eq start i hadd, octet_eq,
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

theorem be_val (buf : Std.Array U8 40#usize) (start width : Usize) (hw : width.val ≤ 8)
    (hs : start.val + width.val ≤ 40) :
    ∃ x, mptcp.be buf start width = ok x ∧
      x.val = Wire.beNat ((buf.val.drop start.val).take width.val) := by
  obtain ⟨x, hx, hxv⟩ := be_loop_val buf start width width.val 0#u64 0#usize (by simp)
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

theorem update_eq {N : Usize} (out : Std.Array U8 N) (i : Usize) (v : U8) (h : i.val < N.val) :
    ∃ a : Std.Array U8 N, Std.Array.update out i v = ok a ∧ a.val = out.val.set i.val v := by
  have hiout : i.val < out.val.length := by simp; omega
  refine ⟨Std.Array.set out i v, ?_, by simp [Std.Array.set]⟩
  unfold Std.Array.update
  simp only [Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem hiout]
  rfl

/-- `octets` copies `N` octets from `start`. -/
theorem octets_loop_val {N : Usize} (buf : Std.Array U8 40#usize) (start : Usize) :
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
    simp only [hi', ↓reduceIte, lift, bind_ok, saturating_add_eq start i hadd, octet_eq,
      UScalar.ofNatCore_val_eq, hupd, hi3]
    exact hy

theorem octets_val (N : Usize) (buf : Std.Array U8 40#usize) (start : Usize)
    (hs : start.val + N.val ≤ 40) :
    ∃ y, mptcp.octets N buf start = ok y ∧ y.val = (buf.val.drop start.val).take N.val := by
  unfold mptcp.octets
  exact octets_loop_val buf start N.val _ 0#usize (by simp) (by simp) hs (by simp)

end MptcpOptionBytes
