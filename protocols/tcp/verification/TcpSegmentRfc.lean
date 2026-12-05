import FictionetProtoTcp
import CodecMeaning.Checksum
import TcpProtoSpec.WireRoundTrip

/-! # The whole-segment codec, in the RFC spec's terms

What each function of `protocols/tcp/src/segment.rs` computes, over its
Aeneas translation, stated with the TCP spec's own functions
(`rfc/tcp`, `TcpProtoSpec`):

* `options_spec`: `options` reads an option area of at most forty octets as
  `parseOptions` does, with the same first error, and its summary holds the
  first MSS, Window Scale and Timestamps option, SACK-Permitted, and every
  SACK block (`Rep`).
* `decode_spec`: `decode` gives `decode`'s answer on every octet string:
  the same first error, or the same header (`hdrOf`), data and options. The
  checksum test sums the pseudo-header and the whole segment, its checksum
  field included, and asks for a multiple of 65535 (`checksum_ok_spec`),
  which is `checksumOk`: the field and `computedChecksum` are the same
  number in ones' complement (`onesEq_mod`).
* `encode_with_spec`, `begin_spec`, `write_spec`: the octets written are
  `WireRoundTrip.encode` of the segment with the summary's options in the
  order MSS, Window Scale, Timestamps, SACK-Permitted, SACK, then the
  options of `extra` (`segOf`, `encode_eq`), whenever `header_len` finds
  that they fit (`HlOut`). The checksum starts from the pseudo-header and
  the fixed header and the options added as the numbers they hold, equal
  modulo 65535 to the sums of their words (`pseudo_sum_spec`,
  `fixed_sum_spec`, `options_sum_spec`), the octets of `extra` summed where
  they are and weighed by where they start (`wt`, `header_sum_spec`).

`TcpSegment` states the top theorems from these with the spec's terms only. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_tcp fictionet_codec CodecMeaning

set_option autoImplicit false

namespace TcpSegmentRfc

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-! ## Octets as the spec reads them -/

/-- The octets of the translation as the spec's octets. -/
def tb (l : List U8) : TcpProtoSpec.Bytes := l.map fun b => UInt8.ofNat b.val

theorem u8_lt (b : U8) : b.val < 256 := by scalar_tac

@[simp] theorem toNat_ofNat_u8 (b : U8) : (UInt8.ofNat b.val).toNat = b.val := by
  have := u8_lt b
  simp [UInt8.toNat_ofNat]

@[simp] theorem tb_length (l : List U8) : (tb l).length = l.length := by simp [tb]

theorem tb_drop (l : List U8) (n : Nat) : tb (l.drop n) = (tb l).drop n := by simp [tb, List.map_drop]

theorem tb_take (l : List U8) (n : Nat) : tb (l.take n) = (tb l).take n := by simp [tb, List.map_take]

theorem tb_cons (b : U8) (l : List U8) : tb (b :: l) = UInt8.ofNat b.val :: tb l := rfl

theorem drop_cons_at (l : List U8) (n : Nat) (h : n < l.length) :
    l.drop n = l[n] :: l.drop (n + 1) := by
  exact List.drop_eq_getElem_cons h

theorem ofNat_eq_iff (b : U8) (c : UInt8) : UInt8.ofNat b.val = c ↔ b.val = c.toNat := by
  constructor
  · intro h; rw [← h]; simp
  · intro h
    apply UInt8.toNat.inj
    simp [h]

theorem u8_ne_iff (a b : U8) : (a != b) = !decide (a.val = b.val) := by
  by_cases h : a.val = b.val
  · have := UScalar.eq_of_val_eq h
    subst this
    simp
  · have hne : a ≠ b := fun e => h (by rw [e])
    simp [hne, h]

theorem usize_ne_iff (a b : Usize) : (a != b) = !decide (a.val = b.val) := by
  by_cases h : a.val = b.val
  · have := UScalar.eq_of_val_eq h
    subst this
    simp
  · have hne : a ≠ b := fun e => h (by rw [e])
    simp [hne, h]

@[simp] theorem uscalar_mk_val (n : BitVec 8) : (UScalar.mk n : U8).val = n.toNat := rfl

/-! ## Reading numbers -/

theorem be16_spec (bytes : Slice U8) (at' : Usize) (h : at'.val + 2 ≤ bytes.length) :
    segment.be16 bytes at' ⦃ v =>
      v.val = bytes.val[at'.val]!.val * 256 + bytes.val[(at'.val + 1)]!.val ⦄ := by
  unfold segment.be16
  step*
  rw [u16_from_be_bytes]
  have h0 : at'.val < bytes.val.length := by scalar_tac
  have h1 : at'.val + 1 < bytes.val.length := by scalar_tac
  simp_all [Wire.beNat, List.getElem?_eq_getElem]

theorem be32_spec (bytes : Slice U8) (at' : Usize) (h : at'.val + 4 ≤ bytes.length) :
    segment.be32 bytes at' ⦃ v =>
      v.val = ((bytes.val[at'.val]!.val * 256 + bytes.val[(at'.val + 1)]!.val) * 256 +
        bytes.val[(at'.val + 2)]!.val) * 256 + bytes.val[(at'.val + 3)]!.val ⦄ := by
  unfold segment.be32
  step*
  rw [u32_from_be_bytes]
  have h0 : at'.val < bytes.val.length := by scalar_tac
  have h1 : at'.val + 1 < bytes.val.length := by scalar_tac
  have h2 : at'.val + 2 < bytes.val.length := by scalar_tac
  have h3 : at'.val + 3 < bytes.val.length := by scalar_tac
  simp_all [Wire.beNat, List.getElem?_eq_getElem]

theorem byteAt_tb (l : List U8) (i : Nat) (h : i < l.length) :
    TcpProtoSpec.byteAt (tb l) i = l[i]!.val := by
  unfold TcpProtoSpec.byteAt tb
  simp [List.getD_eq_getElem?_getD, h]

/-! ## The checks on one option -/

theorem zeros_spec (area : Slice U8) :
    ∀ n (at' : Usize), area.length - at'.val = n → at'.val ≤ area.length →
      segment.zeros_loop area at' ⦃ b => b = (tb (area.val.drop at'.val)).all (· == 0) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro at' hn hle
    rw [segment.zeros_loop]
    have : ¬ at' < Slice.len area := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have : area.val.drop at'.val = [] := by simp; scalar_tac
    simp [this, tb]
  | succ n ih =>
    intro at' hn hle
    rw [segment.zeros_loop]
    have hlt : at' < Slice.len area := by scalar_tac
    have hl : at'.val < area.val.length := by scalar_tac
    simp only [hlt, ↓reduceIte]
    rw [drop_cons_at _ _ hl, tb_cons]
    step*
    · simp_all [ofNat_eq_iff]
    · simp_all [ofNat_eq_iff, u8_ne_iff]

theorem wrong_length_spec (kind : U8) (length : Usize) :
    segment.wrong_length kind length ⦃ b =>
      b = TcpProtoSpec.wrongLength (UInt8.ofNat kind.val) length.val ⦄ := by
  unfold segment.wrong_length TcpProtoSpec.wrongLength TcpProtoSpec.lengthRule
  split
  all_goals simp_all (config := {decide := true}) [TcpProtoSpec.kindMss, TcpProtoSpec.kindWindowScale,
    TcpProtoSpec.kindSackPermitted, TcpProtoSpec.kindTimestamps, TcpProtoSpec.kindSack, usize_ne_iff]
  · rw [Bool.eq_iff_iff]; simp
  · rw [Bool.eq_iff_iff]; simp
  · rw [Bool.eq_iff_iff]; simp
  · rw [Bool.eq_iff_iff]; simp
  · split
    · simp_all
    · step*
  · simp_all (config := {decide := true}) [ofNat_eq_iff]

/-! ## The summary of an option list -/

def mssOf : TcpProtoSpec.TcpOption → Option Nat
  | .mss v => some v.toNat
  | _ => none

def wsOf : TcpProtoSpec.TcpOption → Option Nat
  | .windowScale c => some c.toNat
  | _ => none

def tsOf : TcpProtoSpec.TcpOption → Option (UInt32 × UInt32)
  | .timestamps v e => some (v, e)
  | _ => none

def sackOf : TcpProtoSpec.TcpOption → Option (List TcpProtoSpec.SackBlock)
  | .sack bs => some bs
  | _ => none

/-- A SACK block of the translation as the spec's. -/
def blk (b : segment.SackBlock) : TcpProtoSpec.SackBlock :=
  { left := UInt32.ofNat b.left.val, right := UInt32.ofNat b.right.val }

/-- A Timestamps option of the translation as the spec's pair. -/
def tsPair (t : segment.Timestamps) : UInt32 × UInt32 :=
  (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val)

def isYes : segment.Permitted → Bool
  | .Yes => true
  | .No => false

/-- A summary holds what a connection reads of the options `os`. -/
structure Rep (s : segment.Summary) (os : List TcpProtoSpec.TcpOption) : Prop where
  mss : s.mss.map (·.val) = (os.filterMap mssOf).head?
  ws : s.window_scale.map (·.val) = (os.filterMap wsOf).head?
  ts : s.timestamps.map tsPair = (os.filterMap tsOf).head?
  sp : isYes s.sack_permitted = os.contains .sackPermitted
  len : s.sack_len.val ≤ 4
  sack : (s.sack.val.take s.sack_len.val).map blk = (os.filterMap sackOf).flatten

/-- The SACK blocks held so far came from option octets before `p`: a SACK
option with `n` blocks takes `8 n + 2` octets. -/
def SackInv (s : segment.Summary) (p : Nat) : Prop := s.sack_len.val = 0 ∨ 8 * s.sack_len.val + 2 ≤ p

theorem absent_spec : segment.Summary.absent ⦃ s => Rep s [] ∧ SackInv s 0 ⦄ := by
  unfold segment.Summary.absent
  simp only [WP.spec_ok]
  refine ⟨?_, Or.inl rfl⟩
  constructor <;> simp [isYes]

/-- An option a connection does not read leaves the summary as it was. -/
theorem rep_other (s : segment.Summary) (pre : List TcpProtoSpec.TcpOption) (o : TcpProtoSpec.TcpOption)
    (h : Rep s pre) (h1 : mssOf o = none) (h2 : wsOf o = none) (h3 : tsOf o = none)
    (h4 : o ≠ .sackPermitted) (h5 : sackOf o = none) : Rep s (pre ++ [o]) := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  refine ⟨?_, ?_, ?_, ?_, e, ?_⟩
  · simp [List.filterMap_append, h1, a]
  · simp [List.filterMap_append, h2, b]
  · simp [List.filterMap_append, h3, c]
  · have ho : [o].contains .sackPermitted = false := by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false]
      simp [h4]
      exact fun h => h4 h.symm
    rw [List.contains_append, ho, Bool.or_false, d]
  · simp [List.filterMap_append, h5, f]

/-- The octets `n` from `p` as the spec reads them. -/
theorem take_drop_cons (l : List U8) (p n : Nat) (h : p + n + 1 ≤ l.length) :
    (l.drop p).take (n + 1) = l[p]! :: (l.drop (p + 1)).take n := by
  have hp : p < l.length := by omega
  rw [List.drop_eq_getElem_cons hp, List.take_succ_cons]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hp]

/-- The first SACK block of eight or more octets. -/
theorem sackBlocks_cons8 (l : List U8) (q k : Nat) (h : q + 8 * (k + 1) ≤ l.length) :
    TcpProtoSpec.sackBlocks (tb ((l.drop q).take (8 * (k + 1)))) =
      { left := UInt32.ofNat (((l[q]!.val * 256 + l[q + 1]!.val) * 256 + l[q + 2]!.val) * 256 + l[q + 3]!.val),
        right := UInt32.ofNat (((l[q + 4]!.val * 256 + l[q + 5]!.val) * 256 + l[q + 6]!.val) * 256 +
          l[q + 7]!.val) } ::
        TcpProtoSpec.sackBlocks (tb ((l.drop (q + 8)).take (8 * k))) := by
  rw [show 8 * (k + 1) = 8 * k + 7 + 1 by ring, take_drop_cons _ _ _ (by omega),
    show 8 * k + 7 = 8 * k + 6 + 1 by ring, take_drop_cons _ _ _ (by omega),
    show 8 * k + 6 = 8 * k + 5 + 1 by ring, take_drop_cons _ _ _ (by omega),
    show 8 * k + 5 = 8 * k + 4 + 1 by ring, take_drop_cons _ _ _ (by omega),
    show 8 * k + 4 = 8 * k + 3 + 1 by ring, take_drop_cons _ _ _ (by omega),
    show 8 * k + 3 = 8 * k + 2 + 1 by ring, take_drop_cons _ _ _ (by omega),
    show 8 * k + 2 = 8 * k + 1 + 1 by ring, take_drop_cons _ _ _ (by omega),
    show 8 * k + 1 = 8 * k + 0 + 1 by ring, take_drop_cons _ _ _ (by omega)]
  simp only [tb_cons, TcpProtoSpec.sackBlocks, Nat.add_zero, Nat.add_assoc]
  simp only [TcpProtoSpec.be32At, TcpProtoSpec.be16At, TcpProtoSpec.byteAt, List.getD_cons_zero,
    List.getD_cons_succ, toNat_ofNat_u8, Nat.reduceAdd]
  refine congrArg₂ List.cons (congrArg₂ TcpProtoSpec.SackBlock.mk (congrArg _ (by ring))
    (congrArg _ (by ring))) rfl

theorem take_set_succ {α : Type} (l : List α) (n : Nat) (x : α) (h : n < l.length) :
    (l.set n x).take (n + 1) = l.take n ++ [x] := by
  rw [List.take_add_one]
  simp [List.getElem?_set, h, List.take_set]
  exact List.set_eq_of_length_le (by simp)

/-- Two octets from `at'`, read at once. -/
theorem be16_in_spec (bytes : Slice U8) (at' : Usize) (h : at'.val + 2 ≤ bytes.length) :
    segment.be16_in bytes at' ⦃ v =>
      v.val = bytes.val[at'.val]!.val * 256 + bytes.val[(at'.val + 1)]!.val ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  unfold segment.be16_in
  step as ⟨i, hi⟩
  step as ⟨s, hs, hsl⟩
  step as ⟨r, hr⟩
  rcases r with a | e
  · simp only [WP.spec_ok]
    have hsv : s.val = [bytes.val[at'.val]!, bytes.val[at'.val + 1]!] := by
      rw [hs, List.slice, show i.val - at'.val = 0 + 1 + 1 by omega, take_drop_cons _ _ _ (by omega),
        take_drop_cons _ _ _ (by omega)]
      simp
    rw [u16_from_be_bytes, hr.1, hsv]
    simp [Wire.beNat]
  · exfalso
    apply hr
    scalar_tac

/-- Eight octets from `at'`, read at once: two 32-bit numbers. -/
theorem be64_in_spec (bytes : Slice U8) (at' : Usize) (h : at'.val + 8 ≤ bytes.length) :
    segment.be64_in bytes at' ⦃ v =>
      v.val = 4294967296 * (((bytes.val[at'.val]!.val * 256 + bytes.val[at'.val + 1]!.val) * 256 +
          bytes.val[at'.val + 2]!.val) * 256 + bytes.val[at'.val + 3]!.val) +
        (((bytes.val[at'.val + 4]!.val * 256 + bytes.val[at'.val + 5]!.val) * 256 +
          bytes.val[at'.val + 6]!.val) * 256 + bytes.val[at'.val + 7]!.val) ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  unfold segment.be64_in
  step as ⟨i, hi⟩
  step as ⟨s, hs, hsl⟩
  step as ⟨r, hr⟩
  rcases r with a | e
  · simp only [WP.spec_ok]
    have hsv : s.val = [bytes.val[at'.val]!, bytes.val[at'.val + 1]!, bytes.val[at'.val + 2]!,
        bytes.val[at'.val + 3]!, bytes.val[at'.val + 4]!, bytes.val[at'.val + 5]!, bytes.val[at'.val + 6]!,
        bytes.val[at'.val + 7]!] := by
      rw [hs, List.slice, show i.val - at'.val = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
      repeat rw [take_drop_cons _ _ _ (by omega)]
      simp [Nat.add_assoc]
    rw [u64_from_be_bytes, hr.1, hsv]
    simp only [Wire.beNat, List.foldl_cons, List.foldl_nil]
    ring
  · exfalso
    apply hr
    scalar_tac

theorem div_shift32 (x : Nat) : x >>> 32 = x / 4294967296 := by
  rw [Nat.shiftRight_eq_div_pow]

theorem pow_u32 : (2 : Nat) ^ UScalarTy.U32.numBits = 4294967296 := by rfl

/-- The two 32-bit halves of a number `be64_in` reads. -/
theorem halves (v a0 a1 a2 a3 b0 b1 b2 b3 : Nat) (ha0 : a0 < 256) (ha1 : a1 < 256) (ha2 : a2 < 256)
    (ha3 : a3 < 256) (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256) (hb3 : b3 < 256)
    (hv : v = 4294967296 * (((a0 * 256 + a1) * 256 + a2) * 256 + a3) + (((b0 * 256 + b1) * 256 + b2) * 256 + b3)) :
    v / 4294967296 % 4294967296 = ((a0 * 256 + a1) * 256 + a2) * 256 + a3 ∧
      v % 4294967296 = ((b0 * 256 + b1) * 256 + b2) * 256 + b3 := by
  subst hv
  constructor <;> omega

theorem sack_loop_spec (area : Slice U8) (e : Usize) (h40 : area.length ≤ 40) :
    ∀ k (s : segment.Summary) (q : Usize), q.val + 8 * k = e.val → e.val ≤ area.length →
      s.sack_len.val + k ≤ 4 →
      segment.sack_blocks_loop s area e q ⦃ s' =>
        s'.mss = s.mss ∧ s'.window_scale = s.window_scale ∧ s'.timestamps = s.timestamps ∧
        s'.sack_permitted = s.sack_permitted ∧ s'.sack_len.val = s.sack_len.val + k ∧
        (s'.sack.val.take s'.sack_len.val).map blk =
          (s.sack.val.take s.sack_len.val).map blk ++
            TcpProtoSpec.sackBlocks (tb ((area.val.drop q.val).take (8 * k))) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro s q hq he hl
    rw [segment.sack_blocks_loop]
    step*
    all_goals first | scalar_tac | simp [TcpProtoSpec.sackBlocks, tb]
  | succ k ih =>
    intro s q hq he hl
    rw [segment.sack_blocks_loop]
    have hle : q.val + 8 ≤ e.val := by omega
    have hc : s.sack_len.val < 4 := by omega
    step as ⟨i, hi⟩
    have hie : i ≤ e := by scalar_tac
    simp only [hie, ↓reduceIte]
    step as ⟨count, hcount⟩
    have hcc : count < segment.SACK_MAX := by
      simp only [segment.SACK_MAX, hcount]; scalar_tac
    simp only [hcc, ↓reduceIte]
    have hav : area.val.length = area.length := rfl
    step with be64_in_spec area q (by omega) as ⟨v, hv⟩
    step as ⟨sh, hsh, _⟩
    simp only [lift, bind_ok]
    have hcv : count.val = s.sack_len.val := by simp [hcount]
    apply WP.spec_bind (show _ ⦃ arr =>
      arr = s.sack.set count ({ left := UScalar.cast .U32 sh, right := UScalar.cast .U32 v } : segment.SackBlock) ⦄ by
      rcases (show s.sack_len.val = 0 ∨ s.sack_len.val = 1 ∨ s.sack_len.val = 2 ∨ s.sack_len.val = 3 by omega)
        with h | h | h | h
      · have hs : s.sack_len = 0#u8 := UScalar.eq_of_val_eq h
        have hc0 : count = 0#usize := UScalar.eq_of_val_eq (by rw [hcv, hs]; rfl)
        rw [hs, hc0]; change s.sack.update 0#usize _ ⦃ _ ⦄; step; assumption
      · have hs : s.sack_len = 1#u8 := UScalar.eq_of_val_eq h
        have hc1 : count = 1#usize := UScalar.eq_of_val_eq (by rw [hcv, hs]; rfl)
        rw [hs, hc1]; change s.sack.update 1#usize _ ⦃ _ ⦄; step; assumption
      · have hs : s.sack_len = 2#u8 := UScalar.eq_of_val_eq h
        have hc2 : count = 2#usize := UScalar.eq_of_val_eq (by rw [hcv, hs]; rfl)
        rw [hs, hc2]; change s.sack.update 2#usize _ ⦃ _ ⦄; step; assumption
      · have hs : s.sack_len = 3#u8 := UScalar.eq_of_val_eq h
        have hc3 : count = 3#usize := UScalar.eq_of_val_eq (by rw [hcv, hs]; rfl)
        rw [hs, hc3]; change s.sack.update 3#usize _ ⦃ _ ⦄; step; assumption)
    intro arr harr
    step as ⟨len1, hlen1⟩
    step as ⟨s', h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3, h4, by omega, ?_⟩
    rw [h6, harr, hlen1, sackBlocks_cons8 _ _ _ (by omega)]
    have hsl : s.sack.val.length = 4 := by simp
    rw [Array.set_val_eq, hcv, take_set_succ _ _ _ (by omega)]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]
    obtain ⟨hl, hr⟩ := halves v.val _ _ _ _ _ _ _ _ (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _)
      (u8_lt _) (u8_lt _) (u8_lt _) hv
    have hlv : (UScalar.cast UScalarTy.U32 sh).val = ((area.val[q.val]!.val * 256 + area.val[q.val + 1]!.val) * 256 +
        area.val[q.val + 2]!.val) * 256 + area.val[q.val + 3]!.val := by
      rw [UScalar.cast_val_eq, hsh, div_shift32, pow_u32]
      exact hl
    have hrv : (UScalar.cast UScalarTy.U32 v).val = ((area.val[q.val + 4]!.val * 256 + area.val[q.val + 5]!.val) * 256 +
        area.val[q.val + 6]!.val) * 256 + area.val[q.val + 7]!.val := by
      rw [UScalar.cast_val_eq, pow_u32]
      exact hr
    congr 2
    · simp only [blk, hlv, hrv]
    · simp [hi]

/-! ## One option recorded -/

theorem rep_mss_none {s : segment.Summary} {pre} {v : UInt16} {m : U16} (h : Rep s pre)
    (hn : s.mss = none) (hm : m.val = v.toNat) :
    Rep { s with mss := some m } (pre ++ [.mss v]) := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  rw [hn] at a
  refine ⟨?_, ?_, ?_, ?_, e, ?_⟩
  · simp only [List.filterMap_append, List.head?_append, ← a]; simp [mssOf, hm]
  · simp [List.filterMap_append, wsOf, b]
  · simp [List.filterMap_append, tsOf, c]
  · simp [d, List.contains_append]
  · simp [List.filterMap_append, sackOf, f]

theorem rep_mss_some {s : segment.Summary} {pre} {v : UInt16} {m : U16} (h : Rep s pre)
    (hn : s.mss = some m) : Rep s (pre ++ [.mss v]) := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  refine ⟨?_, ?_, ?_, ?_, e, ?_⟩
  · simp only [List.filterMap_append, List.head?_append, ← a]; simp [hn]
  · simp [List.filterMap_append, wsOf, b]
  · simp [List.filterMap_append, tsOf, c]
  · simp [d, List.contains_append]
  · simp [List.filterMap_append, sackOf, f]

theorem rep_ws_none {s : segment.Summary} {pre} {v : UInt8} {m : U8} (h : Rep s pre)
    (hn : s.window_scale = none) (hm : m.val = v.toNat) :
    Rep { s with window_scale := some m } (pre ++ [.windowScale v]) := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  rw [hn] at b
  refine ⟨?_, ?_, ?_, ?_, e, ?_⟩
  · simp [List.filterMap_append, mssOf, a]
  · simp only [List.filterMap_append, List.head?_append, ← b]; simp [wsOf, hm]
  · simp [List.filterMap_append, tsOf, c]
  · simp [d, List.contains_append]
  · simp [List.filterMap_append, sackOf, f]

theorem rep_ws_some {s : segment.Summary} {pre} {v : UInt8} {m : U8} (h : Rep s pre)
    (hn : s.window_scale = some m) : Rep s (pre ++ [.windowScale v]) := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  refine ⟨?_, ?_, ?_, ?_, e, ?_⟩
  · simp [List.filterMap_append, mssOf, a]
  · simp only [List.filterMap_append, List.head?_append, ← b]; simp [hn]
  · simp [List.filterMap_append, tsOf, c]
  · simp [d, List.contains_append]
  · simp [List.filterMap_append, sackOf, f]

theorem rep_ts_none {s : segment.Summary} {pre} {v e : UInt32} {t : segment.Timestamps} (h : Rep s pre)
    (hn : s.timestamps = none) (ht : tsPair t = (v, e)) :
    Rep { s with timestamps := some t } (pre ++ [.timestamps v e]) := by
  obtain ⟨a, b, c, d, e', f⟩ := h
  rw [hn] at c
  refine ⟨?_, ?_, ?_, ?_, e', ?_⟩
  · simp [List.filterMap_append, mssOf, a]
  · simp [List.filterMap_append, wsOf, b]
  · simp only [List.filterMap_append, List.head?_append, ← c]; simp [tsOf, ht]
  · simp [d, List.contains_append]
  · simp [List.filterMap_append, sackOf, f]

theorem rep_ts_some {s : segment.Summary} {pre} {v e : UInt32} {t : segment.Timestamps} (h : Rep s pre)
    (hn : s.timestamps = some t) : Rep s (pre ++ [.timestamps v e]) := by
  obtain ⟨a, b, c, d, e', f⟩ := h
  refine ⟨?_, ?_, ?_, ?_, e', ?_⟩
  · simp [List.filterMap_append, mssOf, a]
  · simp [List.filterMap_append, wsOf, b]
  · simp only [List.filterMap_append, List.head?_append, ← c]; simp [hn]
  · simp [d, List.contains_append]
  · simp [List.filterMap_append, sackOf, f]

theorem rep_sp {s : segment.Summary} {pre} (h : Rep s pre) :
    Rep { s with sack_permitted := .Yes } (pre ++ [.sackPermitted]) := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  refine ⟨?_, ?_, ?_, ?_, e, ?_⟩
  · simp [List.filterMap_append, mssOf, a]
  · simp [List.filterMap_append, wsOf, b]
  · simp [List.filterMap_append, tsOf, c]
  · simp [isYes, List.contains_append]
  · simp [List.filterMap_append, sackOf, f]

theorem rep_sack {s s' : segment.Summary} {pre} {bs : List TcpProtoSpec.SackBlock} (h : Rep s pre)
    (h1 : s'.mss = s.mss) (h2 : s'.window_scale = s.window_scale) (h3 : s'.timestamps = s.timestamps)
    (h4 : s'.sack_permitted = s.sack_permitted) (h5 : s'.sack_len.val ≤ 4)
    (h6 : (s'.sack.val.take s'.sack_len.val).map blk = (s.sack.val.take s.sack_len.val).map blk ++ bs) :
    Rep s' (pre ++ [.sack bs]) := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  refine ⟨?_, ?_, ?_, ?_, h5, ?_⟩
  · simp [List.filterMap_append, mssOf, a, h1]
  · simp [List.filterMap_append, wsOf, b, h2]
  · simp [List.filterMap_append, tsOf, c, h3]
  · simp [d, List.contains_append, h4]
  · simp [List.filterMap_append, sackOf, h6, f]

/-- A byte of the option data window. -/
theorem byteAt_win (l : List U8) (a n i : Nat) (hi : i < n) (hl : a + n ≤ l.length) :
    TcpProtoSpec.byteAt (tb ((l.drop a).take n)) i = l[a + i]!.val := by
  rw [byteAt_tb _ _ (by simp; omega)]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, hi, List.getElem?_drop]

theorem ne_lit (kind : U8) (b : BitVec 8) (h : kind = (UScalar.mk b : U8) → False) (c : UInt8)
    (hc : c.toNat = b.toNat) : UInt8.ofNat kind.val ≠ c := by
  rw [Ne, ofNat_eq_iff, hc]
  intro e
  exact h (UScalar.eq_of_val_eq (by simp [e]))

theorem record_spec (s : segment.Summary) (pre : List TcpProtoSpec.TcpOption) (kind : U8)
    (area : Slice U8) (p len : Nat) (at2 e : Usize) (hat2 : at2.val = p + 2) (he : e.val = p + len)
    (hlen : p + len ≤ area.length) (h40 : area.length ≤ 40) (h2 : 2 ≤ len)
    (hw : TcpProtoSpec.wrongLength (UInt8.ofNat kind.val) len = false)
    (hr : Rep s pre) (hi : SackInv s p) :
    segment.record s kind area at2 e ⦃ s' =>
      Rep s' (pre ++ [TcpProtoSpec.decodeOption (UInt8.ofNat kind.val)
        (tb ((area.val.drop (p + 2)).take (len - 2)))]) ∧ SackInv s' (p + len) ⦄ := by
  have hav : area.val.length = area.length := rfl
  have hmono : ∀ t : segment.Summary, SackInv t p → SackInv t (p + len) := by
    intro t ht; unfold SackInv at *; omega
  unfold segment.record
  split
  · -- Maximum Segment Size
    have h4 : len = 4 := by
      simp (config := {decide := true}) [TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule, TcpProtoSpec.kindEol, TcpProtoSpec.kindNop, TcpProtoSpec.kindMss, TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted, TcpProtoSpec.kindSack, TcpProtoSpec.kindTimestamps] at hw
      omega
    subst h4
    simp (config := {decide := true}) only [TcpProtoSpec.decodeOption, TcpProtoSpec.kindEol, TcpProtoSpec.kindNop, TcpProtoSpec.kindMss, TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted, TcpProtoSpec.kindSack, TcpProtoSpec.kindTimestamps, uscalar_mk_val, ↓reduceIte]
    cases hm : s.mss with
    | none =>
      simp only [core.option.Option.is_none, hm, Option.isNone_none, ↓reduceIte]
      step with be16_in_spec
      refine ⟨rep_mss_none hr hm ?_, hmono _ hi⟩
      simp only [TcpProtoSpec.be16At, byteAt_win _ _ _ _ (by omega : 0 < 2) (by omega),
        byteAt_win _ _ _ _ (by omega : 1 < 2) (by omega)]
      have := u8_lt area.val[p + 2]!
      have := u8_lt area.val[p + 3]!
      rw [i_post, hat2]
      simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
      rw [UInt16.toNat_ofNat_of_lt' (by simp only [UInt16.size]; omega)]
    | some m =>
      simp only [core.option.Option.is_none, hm, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        WP.spec_ok]
      exact ⟨rep_mss_some hr hm, hmono _ hi⟩
  · -- Window Scale
    have h3 : len = 3 := by
      simp (config := {decide := true}) [TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule, TcpProtoSpec.kindEol, TcpProtoSpec.kindNop, TcpProtoSpec.kindMss, TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted, TcpProtoSpec.kindSack, TcpProtoSpec.kindTimestamps] at hw
      omega
    subst h3
    simp (config := {decide := true}) only [TcpProtoSpec.decodeOption, TcpProtoSpec.kindEol, TcpProtoSpec.kindNop, TcpProtoSpec.kindMss, TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted, TcpProtoSpec.kindSack, TcpProtoSpec.kindTimestamps, uscalar_mk_val, ↓reduceIte]
    cases hm : s.window_scale with
    | none =>
      simp only [core.option.Option.is_none, hm, Option.isNone_none, ↓reduceIte]
      step
      refine ⟨rep_ws_none hr hm ?_, hmono _ hi⟩
      have hp : p + 2 < area.val.length := by omega
      simp [tb, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hp, i_post, hat2,
        List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hp]
    | some m =>
      simp only [core.option.Option.is_none, hm, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        WP.spec_ok]
      exact ⟨rep_ws_some hr hm, hmono _ hi⟩
  · -- Timestamps
    have h10 : len = 10 := by
      simp (config := {decide := true}) [TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule, TcpProtoSpec.kindEol, TcpProtoSpec.kindNop, TcpProtoSpec.kindMss, TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted, TcpProtoSpec.kindSack, TcpProtoSpec.kindTimestamps] at hw
      omega
    subst h10
    simp (config := {decide := true}) only [TcpProtoSpec.decodeOption, TcpProtoSpec.kindEol, TcpProtoSpec.kindNop, TcpProtoSpec.kindMss, TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted, TcpProtoSpec.kindSack, TcpProtoSpec.kindTimestamps, uscalar_mk_val, ↓reduceIte]
    cases hm : s.timestamps with
    | none =>
      simp only [core.option.Option.is_none, hm, Option.isNone_none, ↓reduceIte]
      step with be64_in_spec as ⟨v, hv⟩
      step as ⟨sh, hsh, _⟩
      simp only [lift, bind_ok, WP.spec_ok]
      obtain ⟨hl, hr'⟩ := halves v.val _ _ _ _ _ _ _ _ (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _)
        (u8_lt _) (u8_lt _) (u8_lt _) hv
      refine ⟨rep_ts_none hr hm ?_, hmono _ hi⟩
      simp only [tsPair, TcpProtoSpec.be32At, TcpProtoSpec.be16At]
      simp only [byteAt_win _ _ _ _ (by omega : 0 < 8) (by omega),
        byteAt_win _ _ _ _ (by omega : 1 < 8) (by omega), byteAt_win _ _ _ _ (by omega : 2 < 8) (by omega),
        byteAt_win _ _ _ _ (by omega : 3 < 8) (by omega), byteAt_win _ _ _ _ (by omega : 4 < 8) (by omega),
        byteAt_win _ _ _ _ (by omega : 5 < 8) (by omega), byteAt_win _ _ _ _ (by omega : 6 < 8) (by omega),
        byteAt_win _ _ _ _ (by omega : 7 < 8) (by omega), Nat.reduceAdd, Nat.reduceSub]
      rw [UScalar.cast_val_eq, UScalar.cast_val_eq, hsh, div_shift32, pow_u32, hl, hr',
        hat2]
      simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
      exact Prod.ext (congrArg UInt32.ofNat (by ring)) (congrArg UInt32.ofNat (by ring))
    | some m =>
      simp only [core.option.Option.is_none, hm, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        WP.spec_ok]
      exact ⟨rep_ts_some hr hm, hmono _ hi⟩
  · -- SACK-Permitted
    simp (config := {decide := true}) only [TcpProtoSpec.decodeOption, TcpProtoSpec.kindEol, TcpProtoSpec.kindNop, TcpProtoSpec.kindMss, TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted, TcpProtoSpec.kindSack, TcpProtoSpec.kindTimestamps, uscalar_mk_val, ↓reduceIte,
      WP.spec_ok]
    exact ⟨rep_sp hr, hmono _ hi⟩
  · -- SACK
    have hs : 10 ≤ len ∧ (len - 2) % 8 = 0 := by
      simp (config := {decide := true}) [TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule, TcpProtoSpec.kindEol, TcpProtoSpec.kindNop, TcpProtoSpec.kindMss, TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted, TcpProtoSpec.kindSack, TcpProtoSpec.kindTimestamps] at hw
      omega
    simp (config := {decide := true}) only [TcpProtoSpec.decodeOption, TcpProtoSpec.kindEol, TcpProtoSpec.kindNop, TcpProtoSpec.kindMss, TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted, TcpProtoSpec.kindSack, TcpProtoSpec.kindTimestamps, uscalar_mk_val, ↓reduceIte]
    obtain ⟨n, hn⟩ : ∃ n, len - 2 = 8 * n := ⟨(len - 2) / 8, by omega⟩
    have hb : s.sack_len.val + n ≤ 4 := by unfold SackInv at hi; omega
    unfold segment.sack_blocks
    step with sack_loop_spec area e h40 n s at2 (by omega) (by omega) hb as ⟨s', h1, h2', h3, h4, h5, h6⟩
    refine ⟨rep_sack hr h1 h2' h3 h4 (by omega) ?_, ?_⟩
    · rw [h6, hn, hat2]
    · unfold SackInv at *; omega
  · -- every other kind
    rename_i h2' h3' h4' h8' h5'
    have hdec : TcpProtoSpec.decodeOption (UInt8.ofNat kind.val)
        (tb ((area.val.drop (p + 2)).take (len - 2))) =
        .unknown (UInt8.ofNat kind.val) (tb ((area.val.drop (p + 2)).take (len - 2))) := by
      have n2 := ne_lit kind _ h2' TcpProtoSpec.kindMss rfl
      have n3 := ne_lit kind _ h3' TcpProtoSpec.kindWindowScale rfl
      have n8 := ne_lit kind _ h4' TcpProtoSpec.kindTimestamps rfl
      have n4 := ne_lit kind _ h8' TcpProtoSpec.kindSackPermitted rfl
      have n5 := ne_lit kind _ h5' TcpProtoSpec.kindSack rfl
      simp only [TcpProtoSpec.decodeOption, n2, n3, n4, n5, n8, ↓reduceIte]
    simp only [WP.spec_ok, hdec]
    exact ⟨rep_other s pre _ hr rfl rfl rfl (by simp) rfl, hmono _ hi⟩

/-! ## The option area -/

/-- An error of the translation as the spec's. -/
def errOf : segment.DecodeError → TcpProtoSpec.DecodeError
  | .TooShort => .tooShort
  | .TooLong => .tooLong
  | .DataOffsetTooSmall => .dataOffsetTooSmall
  | .DataOffsetBeyondSegment => .dataOffsetBeyondSegment
  | .BadChecksum => .badChecksum
  | .IllegalOptionLength k => .illegalOptionLength (UInt8.ofNat k.val)
  | .NonZeroPadding => .nonZeroPadding

/-- The translation's result on an option area against the spec's, after
the options `pre`. -/
def OptOut (pre : List TcpProtoSpec.TcpOption) :
    core.result.Result segment.Summary segment.DecodeError →
      Except TcpProtoSpec.DecodeError (List TcpProtoSpec.TcpOption) → Prop
  | .Ok s, .ok os => Rep s (pre ++ os)
  | .Err e, .error e' => errOf e = e'
  | _, _ => False

theorem po_eol (rest : TcpProtoSpec.Bytes) :
    TcpProtoSpec.parseOptions (TcpProtoSpec.kindEol :: rest) =
      if rest.all (· == 0) then .ok [] else .error .nonZeroPadding := by
  cases rest with
  | nil => rw [TcpProtoSpec.parseOptions.eq_2]; simp
  | cons l body => rw [TcpProtoSpec.parseOptions.eq_3]; simp

theorem po_nop (rest : TcpProtoSpec.Bytes) :
    TcpProtoSpec.parseOptions (TcpProtoSpec.kindNop :: rest) = TcpProtoSpec.parseOptions rest := by
  cases rest with
  | nil =>
    rw [TcpProtoSpec.parseOptions.eq_2, TcpProtoSpec.parseOptions.eq_1]
    simp [TcpProtoSpec.kindNop, TcpProtoSpec.kindEol]
  | cons l body =>
    rw [TcpProtoSpec.parseOptions.eq_3]
    simp [TcpProtoSpec.kindNop, TcpProtoSpec.kindEol]

theorem po_short (k : UInt8) (h0 : k ≠ TcpProtoSpec.kindEol) (h1 : k ≠ TcpProtoSpec.kindNop) :
    TcpProtoSpec.parseOptions [k] = .error (.illegalOptionLength k) := by
  rw [TcpProtoSpec.parseOptions.eq_2]; simp [h0, h1]

theorem po_long (k l : UInt8) (body : TcpProtoSpec.Bytes) (h0 : k ≠ TcpProtoSpec.kindEol)
    (h1 : k ≠ TcpProtoSpec.kindNop) :
    TcpProtoSpec.parseOptions (k :: l :: body) =
      if l.toNat < 2 ∨ body.length < l.toNat - 2 then .error (.illegalOptionLength k)
      else if TcpProtoSpec.wrongLength k l.toNat then .error (.illegalOptionLength k)
      else
        match TcpProtoSpec.parseOptions (body.drop (l.toNat - 2)) with
        | .ok os => .ok (TcpProtoSpec.decodeOption k (body.take (l.toNat - 2)) :: os)
        | .error e => .error e := by
  rw [TcpProtoSpec.parseOptions.eq_3]
  simp only [h0, h1, ↓reduceIte]
  rfl

theorem drop_cons_bang (l : List U8) (n : Nat) (h : n < l.length) :
    l.drop n = l[n]! :: l.drop (n + 1) := by
  rw [List.drop_eq_getElem_cons h]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem options_loop_spec (area : Slice U8) (h40 : area.length ≤ 40) :
    ∀ n (s : segment.Summary) (pre : List TcpProtoSpec.TcpOption) (at' : Usize),
      area.length - at'.val = n → at'.val ≤ area.length → Rep s pre → SackInv s at'.val →
      segment.options_general_loop area s at' ⦃ r =>
        OptOut pre r (TcpProtoSpec.parseOptions (tb (area.val.drop at'.val))) ⦄ := by
  have hav : area.val.length = area.length := rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s pre at' hn hle hr hi
  rw [segment.options_general_loop]
  by_cases hlt : at'.val < area.length
  · have hlt' : at' < Slice.len area := by scalar_tac
    simp only [hlt', ↓reduceIte]
    rw [drop_cons_bang _ _ (by omega), tb_cons]
    step as ⟨kind, hkind⟩
    have hk' : area.val[at'.val]! = kind := by
      rw [hkind]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : at'.val < area.val.length)]
    rw [hk']
    by_cases h0 : kind = segment.EOL
    · have hk0 : UInt8.ofNat kind.val = TcpProtoSpec.kindEol := by
        rw [h0]; simp [segment.EOL, TcpProtoSpec.kindEol]
      simp only [h0, ↓reduceIte]
      rw [← h0, hk0, po_eol]
      step as ⟨a1, ha1⟩
      step with zeros_spec area _ a1 rfl (by omega) as ⟨b, hb⟩
      rw [ha1] at hb
      rw [← hb]
      cases b
      · simp [OptOut, errOf]
      · simp [OptOut, hr]
    · simp only [h0, ↓reduceIte]
      have hn0 : UInt8.ofNat kind.val ≠ TcpProtoSpec.kindEol := by
        intro e; apply h0; apply UScalar.eq_of_val_eq; rw [ofNat_eq_iff] at e; simp [segment.EOL, e, TcpProtoSpec.kindEol]
      by_cases h1 : kind = segment.NOP
      · have hk1 : UInt8.ofNat kind.val = TcpProtoSpec.kindNop := by
          rw [h1]; simp [segment.NOP, TcpProtoSpec.kindNop]
        simp only [h1, ↓reduceIte]
        rw [← h1, hk1, po_nop]
        step as ⟨a1, ha1⟩
        have := ih (n - 1) (by omega) s pre a1 (by omega) (by omega) hr (by unfold SackInv at *; omega)
        rw [ha1] at this
        exact this
      · simp only [h1, ↓reduceIte]
        have hn1 : UInt8.ofNat kind.val ≠ TcpProtoSpec.kindNop := by
          intro e; apply h1; apply UScalar.eq_of_val_eq; rw [ofNat_eq_iff] at e; simp [segment.NOP, e, TcpProtoSpec.kindNop]
        step as ⟨i2, hi2⟩
        by_cases hshort : area.length - at'.val < 2
        · have : i2 < 2#usize := by scalar_tac
          simp only [this, ↓reduceIte, WP.spec_ok]
          have hd : area.val.drop (at'.val + 1) = [] := by simp; omega
          rw [hd]
          simp [tb, po_short _ hn0 hn1, OptOut, errOf]
        · have : ¬ i2 < 2#usize := by scalar_tac
          simp only [this, ↓reduceIte]
          rw [drop_cons_bang _ _ (by omega), tb_cons, po_long _ _ _ hn0 hn1]
          step as ⟨i3, hi3⟩
          step as ⟨lb, hlb⟩
          have hlb' : area.val[at'.val + 1]! = lb := by
            have hb : at'.val + 1 < area.val.length := by omega
            simp [hlb, hi3, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hb]
          rw [hlb']
          step as ⟨length, hlength⟩
          have hlv : length.val = lb.val := by simp [hlength]
          simp only [toNat_ofNat_u8, tb_length, List.length_drop]
          by_cases hl2 : length < 2#usize
          · have : lb.val < 2 := by scalar_tac
            simp only [hl2, ↓reduceIte, WP.spec_ok, this, true_or]
            simp [OptOut, errOf]
          · have h2' : 2 ≤ lb.val := by scalar_tac
            simp only [hl2, ↓reduceIte]
            step as ⟨i6, hi6⟩
            by_cases hfit : i6 < length
            · have : area.val.length - (at'.val + 2) < lb.val - 2 := by scalar_tac
              simp only [hfit, ↓reduceIte, WP.spec_ok, this, or_true]
              simp [OptOut, errOf]
            · have : ¬ (lb.val < 2 ∨ area.val.length - (at'.val + 2) < lb.val - 2) := by scalar_tac
              simp only [hfit, ↓reduceIte, this]
              step with wrong_length_spec as ⟨b, hb⟩
              rw [hlv] at hb
              cases hwb : TcpProtoSpec.wrongLength (UInt8.ofNat kind.val) lb.val
              · rw [hwb] at hb
                simp only [hb, Bool.false_eq_true, ↓reduceIte]
                step as ⟨i7, hi7⟩
                step as ⟨i8, hi8⟩
                step with record_spec s pre kind area at'.val lb.val i7 i8 (by omega) (by omega) (by omega) h40
                  h2' hwb hr hi as ⟨s1, hs1, hi1⟩
                have hrec := ih (area.length - i8.val) (by omega) s1 _ i8 rfl (by omega) hs1
                  (by rw [hi8, hlv]; exact hi1)
                apply WP.spec_mono hrec
                intro r hrr
                have hd : (tb (area.val.drop (at'.val + 2))).drop (lb.val - 2) = tb (area.val.drop i8.val) := by
                  rw [← tb_drop, List.drop_drop]; congr 2; omega
                have ht : (tb (area.val.drop (at'.val + 2))).take (lb.val - 2) =
                    tb ((area.val.drop (at'.val + 2)).take (lb.val - 2)) := by rw [tb_take]
                rw [hd, ht]
                cases hpo : TcpProtoSpec.parseOptions (tb (area.val.drop i8.val)) with
                | ok os =>
                  rw [hpo] at hrr
                  cases r with
                  | Ok s2 => simpa [OptOut, List.append_assoc] using hrr
                  | Err e => simp [OptOut] at hrr
                | error e =>
                  rw [hpo] at hrr
                  cases r with
                  | Ok s2 => simp [OptOut] at hrr
                  | Err e2 => simpa [OptOut] using hrr
              · rw [hwb] at hb
                simp only [hb, ↓reduceIte, WP.spec_ok]
                simp [OptOut, errOf]
  · have hlt' : ¬ at' < Slice.len area := by scalar_tac
    simp only [hlt', ↓reduceIte, WP.spec_ok]
    have : area.val.drop at'.val = [] := by simp; omega
    rw [this]
    simp [OptOut, tb, TcpProtoSpec.parseOptions.eq_1, hr]

/-- The runtime receive walk retains exactly the options accepted by the
RFC tolerant walk, including its stop and wrong-length skip cases. -/
theorem options_received_loop_spec (area : Slice U8) (h40 : area.length ≤ 40) :
    ∀ n (s : segment.Summary) (pre : List TcpProtoSpec.TcpOption) (at' : Usize),
      area.length - at'.val = n → at'.val ≤ area.length → Rep s pre → SackInv s at'.val →
      segment.options_received_general_loop area s at' ⦃ result =>
        ∃ options, TcpProtoSpec.OptionsTolerated (tb (area.val.drop at'.val)) options ∧
          Rep result (pre ++ options) ⦄ := by
  have hav : area.val.length = area.length := rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s pre at' hn hle hr hi
    rw [segment.options_received_general_loop]
    by_cases hlt : at'.val < area.length
    · have hlt' : at' < Slice.len area := by scalar_tac
      simp only [hlt', ↓reduceIte]
      rw [drop_cons_bang _ _ (by omega), tb_cons]
      step as ⟨kind, hkind⟩
      have hk' : area.val[at'.val]! = kind := by
        rw [hkind]
        simp [List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : at'.val < area.val.length)]
      rw [hk']
      by_cases h0 : kind = segment.EOL
      · have hk0 : UInt8.ofNat kind.val = TcpProtoSpec.kindEol := by
          rw [h0]
          simp [segment.EOL, TcpProtoSpec.kindEol]
        simp only [h0, ↓reduceIte, WP.spec_ok]
        refine ⟨[], ?_, by simpa using hr⟩
        rw [← h0, hk0]
        exact .eol _
      · simp only [h0, ↓reduceIte]
        have hn0 : UInt8.ofNat kind.val ≠ TcpProtoSpec.kindEol := by
          intro e
          apply h0
          apply UScalar.eq_of_val_eq
          rw [ofNat_eq_iff] at e
          simp [segment.EOL, e, TcpProtoSpec.kindEol]
        by_cases h1 : kind = segment.NOP
        · have hk1 : UInt8.ofNat kind.val = TcpProtoSpec.kindNop := by
            rw [h1]
            simp [segment.NOP, TcpProtoSpec.kindNop]
          simp only [h1, ↓reduceIte]
          step as ⟨at1, next⟩
          have continued := ih (area.length - at1.val) (by omega) s pre at1 rfl
            (by omega) hr (by unfold SackInv at *; omega)
          apply WP.spec_mono continued
          intro result ⟨options, tolerated, represented⟩
          refine ⟨options, ?_, represented⟩
          rw [← h1, hk1]
          apply TcpProtoSpec.OptionsTolerated.nop
          simpa only [next] using tolerated
        · simp only [h1, ↓reduceIte]
          have hn1 : UInt8.ofNat kind.val ≠ TcpProtoSpec.kindNop := by
            intro e
            apply h1
            apply UScalar.eq_of_val_eq
            rw [ofNat_eq_iff] at e
            simp [segment.NOP, e, TcpProtoSpec.kindNop]
          step as ⟨remaining, remainingEq⟩
          by_cases short : area.length - at'.val < 2
          · have taken : remaining < 2#usize := by scalar_tac
            simp only [taken, ↓reduceIte, WP.spec_ok]
            have tailEmpty : area.val.drop (at'.val + 1) = [] := by simp; omega
            rw [tailEmpty]
            exact ⟨[], .stopIllegal hn0 hn1 trivial, by simpa using hr⟩
          · have taken : ¬ remaining < 2#usize := by scalar_tac
            simp only [taken, ↓reduceIte]
            rw [drop_cons_bang _ _ (by omega), tb_cons]
            step as ⟨lengthAt, lengthAtEq⟩
            step as ⟨lb, lbEq⟩
            have lbValue : area.val[at'.val + 1]! = lb := by
              have bounded : at'.val + 1 < area.val.length := by omega
              simp [lbEq, lengthAtEq, List.getElem!_eq_getElem?_getD,
                List.getElem?_eq_getElem bounded]
            rw [lbValue]
            step as ⟨length, lengthEq⟩
            have lengthValue : length.val = lb.val := by simp [lengthEq]
            by_cases small : length < 2#usize
            · have smallByte : lb.val < 2 := by scalar_tac
              simp only [small, ↓reduceIte, WP.spec_ok]
              refine ⟨[], .stopIllegal hn0 hn1 ?_, by simpa using hr⟩
              exact Or.inl (by simpa only [toNat_ofNat_u8] using smallByte)
            · have minimum : 2 ≤ lb.val := by scalar_tac
              simp only [small, ↓reduceIte]
              step as ⟨remaining1, remaining1Eq⟩
              by_cases shortBody : remaining1 < length
              · have missing : area.val.length - (at'.val + 2) < lb.val - 2 := by scalar_tac
                simp only [shortBody, ↓reduceIte, WP.spec_ok]
                refine ⟨[], .stopIllegal hn0 hn1 ?_, by simpa using hr⟩
                exact Or.inr (by simpa only [toNat_ofNat_u8, tb_length, List.length_drop] using missing)
              · have fit : at'.val + lb.val ≤ area.length := by scalar_tac
                simp only [shortBody, ↓reduceIte]
                step with wrong_length_spec as ⟨wrong, wrongEq⟩
                rw [lengthValue] at wrongEq
                cases wrongLength : TcpProtoSpec.wrongLength (UInt8.ofNat kind.val) lb.val
                · rw [wrongLength] at wrongEq
                  simp only [wrongEq, Bool.false_eq_true, ↓reduceIte]
                  step as ⟨beginBody, beginEq⟩
                  step as ⟨endBody, endEq⟩
                  step with record_spec s pre kind area at'.val lb.val beginBody endBody
                    (by omega) (by omega) fit h40 minimum wrongLength hr hi as
                      ⟨updated, updatedRep, updatedInv⟩
                  step as ⟨next, nextEq⟩
                  have continued := ih (area.length - next.val) (by omega) updated _ next rfl
                    (by omega) updatedRep (by rw [nextEq, lengthValue]; exact updatedInv)
                  apply WP.spec_mono continued
                  intro result ⟨options, tolerated, represented⟩
                  refine ⟨TcpProtoSpec.decodeOption (UInt8.ofNat kind.val)
                    ((tb (area.val.drop (at'.val + 2))).take (lb.val - 2)) :: options, ?_, ?_⟩
                  · have tail : TcpProtoSpec.OptionsTolerated
                        ((tb (area.val.drop (at'.val + 1 + 1))).drop
                          ((UInt8.ofNat lb.val).toNat - 2)) options := by
                      rw [← tb_drop, List.drop_drop]
                      have consumed : at'.val + 1 + 1 + ((UInt8.ofNat lb.val).toNat - 2) =
                          next.val := by rw [toNat_ofNat_u8]; omega
                      simpa only [consumed] using tolerated
                    have framed := TcpProtoSpec.OptionsTolerated.option
                      (k := UInt8.ofNat kind.val) (l := UInt8.ofNat lb.val)
                      (body := tb (area.val.drop (at'.val + 1 + 1))) (os := options)
                      hn0 hn1 (by simpa only [toNat_ofNat_u8] using minimum)
                      (by simp only [toNat_ofNat_u8, tb_length, List.length_drop]; omega)
                      (by simpa only [toNat_ofNat_u8] using wrongLength) tail
                    simpa only [toNat_ofNat_u8, Nat.add_assoc] using framed
                  · rw [← tb_take]
                    simpa [List.append_assoc] using represented
                · rw [wrongLength] at wrongEq
                  simp only [wrongEq, ↓reduceIte]
                  step as ⟨next, nextEq⟩
                  have continued := ih (area.length - next.val) (by omega) s pre next rfl
                    (by omega) hr (by unfold SackInv at *; omega)
                  apply WP.spec_mono continued
                  intro result ⟨options, tolerated, represented⟩
                  refine ⟨options, ?_, represented⟩
                  apply TcpProtoSpec.OptionsTolerated.skipWrongLength hn0 hn1
                    (by simpa only [toNat_ofNat_u8] using minimum)
                    (by simp only [toNat_ofNat_u8, tb_length, List.length_drop]; omega)
                    (by simpa only [toNat_ofNat_u8] using wrongLength)
                  rw [← tb_drop, List.drop_drop]
                  have consumed : at'.val + 1 + 1 + ((UInt8.ofNat lb.val).toNat - 2) =
                      next.val := by rw [toNat_ofNat_u8]; omega
                  simpa only [consumed] using tolerated
    · have outside : ¬ at' < Slice.len area := by scalar_tac
      simp only [outside, ↓reduceIte, WP.spec_ok]
      have empty : area.val.drop at'.val = [] := by simp; omega
      rw [empty]
      exact ⟨[], .nil, by simpa using hr⟩

/-- The tolerant general parser starts with an absent summary and keeps
its exact first MSS, window scale and timestamp selections. -/
theorem options_received_general_spec (area : Slice U8) (h40 : area.length ≤ 40) :
    segment.options_received_general area ⦃ result =>
      ∃ options, TcpProtoSpec.OptionsTolerated (tb area.val) options ∧ Rep result options ⦄ := by
  unfold segment.options_received_general
  step with absent_spec as ⟨summary, represented, invariant⟩
  have refined := options_received_loop_spec area h40 area.length summary [] 0#usize
    rfl (by simp) represented invariant
  simpa using refined

#print axioms options_received_loop_spec
#print axioms options_received_general_spec

/-! ## The checksum -/

theorem words16_tb : ∀ l : List U8, TcpProtoSpec.words16 (tb l) = Wire.words16 l
  | [] => rfl
  | [a] => by simp [tb, TcpProtoSpec.words16, Wire.words16]
  | a :: b :: l => by
    simp only [tb, List.map_cons, TcpProtoSpec.words16, Wire.words16]
    rw [← words16_tb l]
    simp [tb]

theorem words16_lt : ∀ l : List U8, ∀ w ∈ Wire.words16 l, w < 65536
  | [] => by simp [Wire.words16]
  | [a] => by have := u8_lt a; simp [Wire.words16]; omega
  | a :: b :: l => by
    have := u8_lt a
    have := u8_lt b
    intro w hw
    simp only [Wire.words16, List.mem_cons] at hw
    rcases hw with hw | hw
    · omega
    · exact words16_lt l w hw

/-- The spec's end-around-carry sum is the sum with its carries folded. -/
theorem foldl_onesAdd (ws : List Nat) (hw : ∀ w ∈ ws, w < 65536) :
    ∀ acc, acc < 65536 → ws.foldl TcpProtoSpec.onesAdd acc = Wire.foldCarries (acc + ws.sum) := by
  induction ws with
  | nil => intro acc h; simp [Wire.foldCarries_of_lt h]
  | cons w ws ih =>
    intro acc h
    have hw0 := hw w (List.mem_cons_self ..)
    have hstep : TcpProtoSpec.onesAdd acc w = Wire.foldCarries (acc + w) := by
      unfold TcpProtoSpec.onesAdd
      simp only
      rw [Wire.foldCarries_eq]
      split <;> split <;> omega
    rw [List.foldl_cons, hstep, ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) _ (Wire.foldCarries_lt _),
      Wire.foldCarries_add_left, List.sum_cons, Nat.add_assoc]

theorem onesSum_tb (l : List U8) :
    TcpProtoSpec.onesSum (TcpProtoSpec.words16 (tb l)) = Wire.onesSum l := by
  rw [TcpProtoSpec.onesSum, words16_tb, foldl_onesAdd _ (words16_lt l) 0 (by omega), Nat.zero_add]
  rfl

theorem beBytes_tb : ∀ w n, tb (Wire.beBytes w n) = TcpProtoSpec.beBytes w n
  | 0, n => rfl
  | w + 1, n => by
    rw [Wire.beBytes, tb_cons, beBytes_tb w n]
    unfold TcpProtoSpec.beBytes
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · apply UInt8.toNat.inj
      simp [Wire.byte_val, UInt8.toNat_ofNat]
    · apply List.map_congr_left
      intro i hi
      simp only [Function.comp, List.mem_range] at hi ⊢
      congr 3
      omega

/-- The network of the translation as the spec's. -/
def netOf : segment.Network → TcpProtoSpec.Network
  | .V4 s d => .ipv4 s.bv d.bv
  | .V6 s d => .ipv6 s.bv d.bv

/-- The pseudo-header octets the translation sums. -/
def pseudoBytes : segment.Network → Nat → List U8
  | .V4 s d, len => Wire.beBytes 4 s.val ++ Wire.beBytes 4 d.val ++ [0#u8, 6#u8] ++ Wire.beBytes 2 len
  | .V6 s d, len => Wire.beBytes 16 s.val ++ Wire.beBytes 16 d.val ++ Wire.beBytes 4 len ++ [0#u8, 0#u8, 0#u8, 6#u8]

theorem pseudoBytes_tb (net : segment.Network) (len : Nat) :
    tb (pseudoBytes net len) = TcpProtoSpec.pseudoHeader (netOf net) len := by
  cases net with
  | V4 s d =>
    simp only [pseudoBytes, netOf, TcpProtoSpec.pseudoHeader, tb, List.map_append, ← beBytes_tb]
    rfl
  | V6 s d =>
    simp only [pseudoBytes, netOf, TcpProtoSpec.pseudoHeader, tb, List.map_append, ← beBytes_tb]
    rfl

theorem pseudoBytes_even (net : segment.Network) (len : Nat) : (pseudoBytes net len).length % 2 = 0 := by
  cases net <;> simp [pseudoBytes, Wire.beBytes]

theorem zeroField_tb (b : List U8) (h : 18 ≤ b.length) :
    TcpProtoSpec.zeroChecksumField (tb b) = tb (b.take 16 ++ [0#u8, 0#u8] ++ b.drop 18) := by
  obtain ⟨A, x, y, C, rfl, hA⟩ : ∃ A x y C, b = A ++ x :: y :: C ∧ A.length = 16 := by
    refine ⟨b.take 16, b[16]!, b[17]!, b.drop 18, ?_, by simp; omega⟩
    rw [← drop_cons_bang _ _ (by omega), ← drop_cons_bang _ _ (by omega), List.take_append_drop]
  unfold TcpProtoSpec.zeroChecksumField
  simp only [tb, List.map_append, List.map_cons]
  rw [List.set_append_right _ _ (by simp [hA]), List.set_append_right _ _ (by simp [hA])]
  simp [hA, List.take_append, List.drop_append]

theorem words16_zero_field (P b : List U8) (hP : P.length % 2 = 0) (h : 18 ≤ b.length) :
    (Wire.words16 (P ++ (b.take 16 ++ [0#u8, 0#u8] ++ b.drop 18))).sum =
      (Wire.words16 (P ++ b.take 16 ++ b.drop 18)).sum := by
  have h16 : (b.take 16).length = 16 := by simp; omega
  rw [Wire.words16_sum_append _ _ hP, Wire.words16_sum_append _ _ (by rw [List.length_append, h16]; rfl),
    Wire.words16_sum_append _ _ (by rw [h16]), List.append_assoc,
    Wire.words16_sum_append _ _ hP, Wire.words16_sum_append _ _ (by rw [h16])]
  simp [Wire.words16]

/-- The words of `2 k` big-endian octets of `n` add up, modulo 65535, to
`n` modulo `65536 ^ k`: each word is a digit base 65536, and 65536 is 1
more than 65535. -/
theorem words16_beBytes_mod : ∀ (k n : Nat),
    (Wire.words16 (Wire.beBytes (2 * k) n)).sum % 65535 = n % 65536 ^ k % 65535
  | 0, n => by simp [Wire.beBytes, Wire.words16, Nat.mod_one]
  | k + 1, n => by
    have ih := words16_beBytes_mod k n
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Wire.beBytes, Wire.beBytes, Wire.words16, List.sum_cons,
      Wire.byte_val, Wire.byte_val]
    have hq : (256 : Nat) ^ (2 * k) = 65536 ^ k := by rw [pow_mul]; norm_num
    have hp : (256 : Nat) ^ (2 * k + 1) = 65536 ^ k * 256 := by rw [pow_succ, hq]
    rw [hp, hq, ← Nat.div_div_eq_div_mul]
    have hP : 65536 ^ k % 65535 = 1 := by rw [Nat.pow_mod]; norm_num
    have hmod : n % 65536 ^ (k + 1) = n % 65536 ^ k + 65536 ^ k * (n / 65536 ^ k % 65536) := by
      rw [pow_succ, Nat.mod_mul]
    rw [hmod]
    generalize n / 65536 ^ k = m
    have hy : (65536 ^ k * (m % 65536)) % 65535 = (m % 65536) % 65535 := by
      rw [Nat.mul_mod, hP, one_mul, Nat.mod_mod]
    generalize 65536 ^ k * (m % 65536) = y at hy ⊢
    generalize (Wire.words16 (Wire.beBytes (2 * k) n)).sum = S at ih ⊢
    generalize n % 65536 ^ k = r at ih ⊢
    omega

/-- The four 32-bit words of a 128-bit number add up, modulo 65535, to the
number, since 2^32 is 1 more than a multiple of 65535. -/
theorem quad_mod (A : Nat) (h : A < 340282366920938463463374607431768211456) :
    (A / 79228162514264337593543950336 % 4294967296 + A / 18446744073709551616 % 4294967296 +
        A / 4294967296 % 4294967296 + A % 4294967296) % 65535 = A % 65535 ∧
      A / 79228162514264337593543950336 % 4294967296 + A / 18446744073709551616 % 4294967296 +
        A / 4294967296 % 4294967296 + A % 4294967296 < 17179869184 := by
  have e1 := Nat.mod_add_div A 4294967296
  have e2 := Nat.mod_add_div (A / 4294967296) 4294967296
  have e3 := Nat.mod_add_div (A / 18446744073709551616) 4294967296
  have d2 : A / 4294967296 / 4294967296 = A / 18446744073709551616 := by rw [Nat.div_div_eq_div_mul]
  have d3 : A / 18446744073709551616 / 4294967296 = A / 79228162514264337593543950336 := by
    rw [Nat.div_div_eq_div_mul]
  have b3 : A / 79228162514264337593543950336 < 4294967296 := Nat.div_lt_of_lt_mul (by omega)
  rw [d2] at e2
  rw [d3] at e3
  have br0 := Nat.mod_lt A (by norm_num : 0 < 4294967296)
  have br1 := Nat.mod_lt (A / 4294967296) (by norm_num : 0 < 4294967296)
  have br2 := Nat.mod_lt (A / 18446744073709551616) (by norm_num : 0 < 4294967296)
  generalize A / 79228162514264337593543950336 = q3 at *
  generalize A / 18446744073709551616 = q2 at *
  generalize A / 4294967296 = q1 at *
  generalize A % 4294967296 = r0 at *
  generalize q1 % 4294967296 = r1 at *
  generalize q2 % 4294967296 = r2 at *
  rw [Nat.mod_eq_of_lt b3]
  have hA : A = (q3 + r2 + r1 + r0) +
      65535 * (65537 * r1 + 281479271743489 * r2 + 1208944266640182156001281 * q3) := by omega
  constructor
  · rw [hA, Nat.add_mul_mod_self_left]
  · omega

/-- The four 32-bit words of an address add up, modulo 65535, to the
address. -/
theorem quads_spec (a : U128) :
    segment.quads a ⦃ v => v.val % 65535 = a.val % 65535 ∧ v.val < 17179869184 ⦄ := by
  unfold segment.quads
  simp only [lift, bind_ok]
  have ha : a.val < 340282366920938463463374607431768211456 := by scalar_tac
  step as ⟨i, hi, _⟩
  step as ⟨i3, hi3, _⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7, _⟩
  step as ⟨i10, hi10⟩
  step as ⟨v, hv⟩
  simp only [U32.cast_U64_val_eq, UScalar.cast_val_eq, Nat.shiftRight_eq_div_pow] at hi hi3 hi7 hi6 hi10 hv
  have p32 : (2 : Nat) ^ UScalarTy.U32.numBits = 4294967296 := by rfl
  have p64 : (2 : Nat) ^ UScalarTy.U64.numBits = 18446744073709551616 := by rfl
  have m64 : ∀ x : Nat, x % 4294967296 % 18446744073709551616 = x % 4294967296 :=
    fun x => Nat.mod_eq_of_lt (by omega)
  simp only [p32, p64, m64] at hi6 hi10 hv
  have e96 : (2 : Nat) ^ 96 = 79228162514264337593543950336 := by rfl
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := by rfl
  have e32 : (2 : Nat) ^ 32 = 4294967296 := by rfl
  rw [e96] at hi
  rw [e64] at hi3
  rw [e32] at hi7
  rw [hi, hi3] at hi6
  rw [hi7, hi6] at hi10
  rw [hi10] at hv
  rw [hv]
  exact quad_mod a.val ha

/-- `pseudo_sum` is the sum of the pseudo-header's words modulo 65535, and
both are at least the protocol number, 6. -/
theorem pseudo_sum_spec (net : segment.Network) (len : Usize) (hl : len.val < 65536) :
    segment.pseudo_sum net len ⦃ v =>
      v.val % 65535 = (Wire.words16 (pseudoBytes net len.val)).sum % 65535 ∧ 6 ≤ v.val ∧
        6 ≤ (Wire.words16 (pseudoBytes net len.val)).sum ∧ v.val < 68719476736 ⦄ := by
  have hlu : (UScalar.cast UScalarTy.U64 len).val = len.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have : (2 : Nat) ^ UScalarTy.U64.numBits = 18446744073709551616 := rfl; omega)
  have hpr : (UScalar.cast UScalarTy.U64 segment.PROTOCOL).val = 6 := by simp [segment.PROTOCOL]
  unfold segment.pseudo_sum segment.pseudo_const
  cases net with
  | V4 s d =>
    have hs : s.val < 4294967296 := by scalar_tac
    have hd : d.val < 4294967296 := by scalar_tac
    have m1 := words16_beBytes_mod 2 s.val
    have m2 := words16_beBytes_mod 2 d.val
    have m3 := words16_beBytes_mod 1 len.val
    simp only [show 2 * 2 = 4 from rfl, show 2 * 1 = 2 from rfl, show (65536 : Nat) ^ 2 = 4294967296 from rfl,
      pow_one] at m1 m2 m3
    have hw : (Wire.words16 (pseudoBytes (.V4 s d) len.val)).sum = (Wire.words16 (Wire.beBytes 4 s.val)).sum +
        (Wire.words16 (Wire.beBytes 4 d.val)).sum + 6 + (Wire.words16 (Wire.beBytes 2 len.val)).sum := by
      simp only [pseudoBytes]
      rw [Wire.words16_sum_append _ _ (by simp [Wire.beBytes]), Wire.words16_sum_append _ _ (by simp [Wire.beBytes]),
        Wire.words16_sum_append _ _ (by simp [Wire.beBytes])]
      simp [Wire.words16]
    simp only [lift, bind_ok]
    step as ⟨i2, hi2⟩
    step as ⟨i4, hi4⟩
    step as ⟨v, hv⟩
    simp only [U32.cast_U64_val_eq, hlu, hpr] at hi2 hi4 hv
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  | V6 s d =>
    have m1 := words16_beBytes_mod 8 s.val
    have m2 := words16_beBytes_mod 8 d.val
    have m3 := words16_beBytes_mod 2 len.val
    have hs : s.val < 65536 ^ 8 := by
      have : s.val < 340282366920938463463374607431768211456 := by scalar_tac
      norm_num; omega
    have hd : d.val < 65536 ^ 8 := by
      have : d.val < 340282366920938463463374607431768211456 := by scalar_tac
      norm_num; omega
    rw [Nat.mod_eq_of_lt hs] at m1
    rw [Nat.mod_eq_of_lt hd] at m2
    rw [Nat.mod_eq_of_lt (by norm_num; omega : len.val < 65536 ^ 2)] at m3
    simp only [show 2 * 8 = 16 from rfl, show 2 * 2 = 4 from rfl] at m1 m2 m3
    have hw : (Wire.words16 (pseudoBytes (.V6 s d) len.val)).sum = (Wire.words16 (Wire.beBytes 16 s.val)).sum +
        (Wire.words16 (Wire.beBytes 16 d.val)).sum + (Wire.words16 (Wire.beBytes 4 len.val)).sum + 6 := by
      simp only [pseudoBytes]
      rw [Wire.words16_sum_append _ _ (by simp [Wire.beBytes]), Wire.words16_sum_append _ _ (by simp [Wire.beBytes]),
        Wire.words16_sum_append _ _ (by simp [Wire.beBytes])]
      simp [Wire.words16]
    step with quads_spec s as ⟨qs, hqs1, hqs2⟩
    step with quads_spec d as ⟨qd, hqd1, hqd2⟩
    simp only [lift, bind_ok]
    step as ⟨i2, hi2⟩
    step as ⟨i4, hi4⟩
    step as ⟨v, hv⟩
    simp only [hlu, hpr] at hi4 hv
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- A sum with its carries folded is the sum, modulo 65535. -/
theorem foldCarries_mod65535 (x : Nat) : Wire.foldCarries x % 65535 = x % 65535 := by
  rw [Wire.foldCarries_eq]
  split <;> omega

/-- Two 16-bit values are the same number in ones' complement exactly when
the first and the ones' sum of `A`, a positive sum of words, add up to a
multiple of 65535: the check RFC 1071 section 3 describes for a sum that
covers the checksum field. -/
theorem onesEq_mod (A c : Nat) (hA : 0 < A) (hc : c < 65536) :
    TcpProtoSpec.onesEq c (65535 - Wire.foldCarries A) = decide ((A + c) % 65535 = 0) := by
  rw [Wire.foldCarries_eq]
  split
  · omega
  · unfold TcpProtoSpec.onesEq
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega

/-! ## The fixed header -/

theorem be16At_tb (l : List U8) (i : Nat) (h : i + 2 ≤ l.length) :
    TcpProtoSpec.be16At (tb l) i = l[i]!.val * 256 + l[i + 1]!.val := by
  unfold TcpProtoSpec.be16At
  rw [byteAt_tb _ _ (by omega), byteAt_tb _ _ (by omega)]

theorem be32At_tb (l : List U8) (i : Nat) (h : i + 4 ≤ l.length) :
    TcpProtoSpec.be32At (tb l) i =
      ((l[i]!.val * 256 + l[i + 1]!.val) * 256 + l[i + 2]!.val) * 256 + l[i + 3]!.val := by
  unfold TcpProtoSpec.be32At
  rw [be16At_tb _ _ (by omega), be16At_tb _ _ (by omega)]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  ring

/-- What `fields` reads, as the spec reads the same octets. -/
structure FieldsOk (f : segment.Fields) (bs : TcpProtoSpec.Bytes) : Prop where
  src : f.source_port.val = TcpProtoSpec.be16At bs 0
  dst : f.destination_port.val = TcpProtoSpec.be16At bs 2
  seq : f.sequence.val = TcpProtoSpec.be32At bs 4
  ack : f.acknowledgment.val = TcpProtoSpec.be32At bs 8
  off : f.data_offset.val = TcpProtoSpec.byteAt bs 12 / 16
  res : f.reserved.val = TcpProtoSpec.byteAt bs 12 % 16
  flags : f.flags.val = TcpProtoSpec.byteAt bs 13
  win : f.window.val = TcpProtoSpec.be16At bs 14
  sum : f.checksum.val = TcpProtoSpec.be16At bs 16
  urg : f.urgent.val = TcpProtoSpec.be16At bs 18

theorem fields_spec (bytes : Slice U8) (h20 : 20 ≤ bytes.length) :
    segment.fields bytes ⦃ f => FieldsOk f (tb bytes.val) ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  unfold segment.fields
  step as ⟨off, hoff⟩
  step with be16_spec as ⟨a, ha⟩
  step with be16_spec as ⟨b, hb⟩
  step with be32_spec as ⟨c, hc⟩
  step with be32_spec as ⟨d, hd⟩
  step as ⟨e, he, he1⟩
  step as ⟨g, hg⟩
  step as ⟨k, hk⟩
  step with be16_spec as ⟨w, hw⟩
  step with be16_spec as ⟨x, hx⟩
  step with be16_spec as ⟨y, hy⟩
  have h12 : bytes.val[12]! = off := by
    simp [hoff, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 12 < bytes.val.length)]
  have h13 : bytes.val[13]! = k := by
    simp [hk, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 13 < bytes.val.length)]
  constructor
  · rw [ha, be16At_tb _ _ (by omega)]
  · rw [hb, be16At_tb _ _ (by omega)]
  · rw [hc, be32At_tb _ _ (by omega)]
  · rw [hd, be32At_tb _ _ (by omega)]
  · rw [he, byteAt_tb _ _ (by omega), h12, Nat.shiftRight_eq_div_pow]
  · show g.val = _
    rw [byteAt_tb _ _ (by omega), h12, hg, UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 4
  · rw [byteAt_tb _ _ (by omega), h13]
  · rw [hw, be16At_tb _ _ (by omega)]
  · rw [hx, be16At_tb _ _ (by omega)]
  · rw [hy, be16At_tb _ _ (by omega)]

/-! ## The whole segment -/

/-- `checksum_ok` is the spec's checksum test, `checksumOk`: the
pseudo-header and every octet of the segment, its checksum field included,
add up to a multiple of 65535 exactly when the field and the checksum the
spec computes are the same number in ones' complement (`onesEq_mod`). -/
theorem checksum_ok_spec (net : segment.Network) (bytes : Slice U8) (h20 : 20 ≤ bytes.length)
    (hmax : bytes.length ≤ TcpProtoSpec.maxSegmentLen (netOf net)) :
    segment.checksum_ok net bytes ⦃ b => b = TcpProtoSpec.checksumOk (netOf net) (tb bytes.val) ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  have hmx : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
    cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
  have hlv : (Slice.len bytes).val = bytes.length := by simp
  unfold segment.checksum_ok
  step with pseudo_sum_spec net (Slice.len bytes) (by omega) as ⟨p, hp1, hp2, hp3, hp4⟩
  rw [hlv] at hp1 hp3
  step with internet_spec bytes as ⟨c, hc⟩
  simp only [lift, bind_ok]
  have hnot : (~~~c).val = 65535 - c.val := by
    show (~~~c.bv).toNat = _
    rw [BitVec.toNat_not]; rfl
  have hfrom := core.convert.num.FromU64U16.from_val_eq (~~~c)
  have hos : Wire.onesSum bytes.val = Wire.foldCarries (Wire.words16 bytes.val).sum := rfl
  have hos1 := Wire.foldCarries_lt (Wire.words16 bytes.val).sum
  have hic : Wire.internetChecksum bytes.val = 65535 - Wire.onesSum bytes.val := rfl
  step as ⟨sum, hsum⟩
  step with of_total_spec sum as ⟨st, hodd, hst⟩
  step with value_spec st as ⟨val, hval⟩
  have hB : (Wire.words16 bytes.val).sum = (Wire.words16 (bytes.val.take 16 ++ bytes.val.drop 18)).sum +
      (bytes.val[16]!.val * 256 + bytes.val[17]!.val) := by
    have hd : bytes.val.drop 16 = bytes.val[16]! :: bytes.val[17]! :: bytes.val.drop 18 := by
      rw [drop_cons_bang _ 16 (by omega), drop_cons_bang _ 17 (by omega)]
    conv_lhs => rw [← List.take_append_drop 16 bytes.val, hd]
    have h16 : (bytes.val.take 16).length = 16 := by simp; omega
    rw [Wire.words16_sum_append _ _ (by rw [h16]), Wire.words16_sum_append _ _ (by rw [h16])]
    simp only [Wire.words16, List.sum_cons]
    omega
  have hcomp : TcpProtoSpec.computedChecksum (netOf net) (tb bytes.val) =
      65535 - Wire.foldCarries ((Wire.words16 (pseudoBytes net bytes.length)).sum +
        (Wire.words16 (bytes.val.take 16 ++ bytes.val.drop 18)).sum) := by
    unfold TcpProtoSpec.computedChecksum TcpProtoSpec.onesComplement
    rw [zeroField_tb _ (by omega), tb_length, ← pseudoBytes_tb,
      show ∀ A B : List U8, tb A ++ tb B = tb (A ++ B) from fun A B => by simp [tb], onesSum_tb]
    unfold Wire.onesSum
    rw [words16_zero_field _ _ (pseudoBytes_even _ _) (by omega), List.append_assoc,
      Wire.words16_sum_append _ _ (pseudoBytes_even _ _), hav]
  have h16 := u8_lt bytes.val[16]!
  have h17 := u8_lt bytes.val[17]!
  have hck : (TcpProtoSpec.parseHeader (tb bytes.val)).checksum.toNat =
      bytes.val[16]!.val * 256 + bytes.val[17]!.val := by
    simp only [TcpProtoSpec.parseHeader]
    rw [be16At_tb _ _ (by omega)]
    show (UInt16.ofNat (bytes.val[16]!.val * 256 + bytes.val[17]!.val)).toNat = _
    rw [UInt16.toNat_ofNat_of_lt' (by simp only [UInt16.size]; omega)]
  rw [hic, hos] at hc
  rw [TcpProtoSpec.checksumOk, hck, hcomp, onesEq_mod _ _ (by omega) (by omega)]
  have hf := foldCarries_mod65535 (Wire.words16 bytes.val).sum
  have hsumv : sum.val = p.val + Wire.foldCarries (Wire.words16 bytes.val).sum := by
    rw [hsum, hfrom, hnot, hc]; omega
  have hm : sum.val % 65535 = ((Wire.words16 (pseudoBytes net bytes.length)).sum +
      (Wire.words16 (bytes.val.take 16 ++ bytes.val.drop 18)).sum +
        (bytes.val[16]!.val * 256 + bytes.val[17]!.val)) % 65535 := by
    rw [hsumv, Nat.add_mod, hp1, hf, ← Nat.add_mod, hB, Nat.add_assoc]
  have hval' : val.val = 65535 - Wire.foldCarries sum.val := by
    rw [hval]; unfold pendingSum; rw [hodd, hst]
  have hfc_eq := Wire.foldCarries_eq sum.val
  have hsum_pos : 0 < sum.val := by omega
  have hval_iff : val = 0#u16 ↔ sum.val % 65535 = 0 := by
    have hne : sum.val ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at hfc_eq
    constructor
    · intro h0
      have hv0 : val.val = 0 := by rw [h0]; rfl
      have hfc65 : Wire.foldCarries sum.val = 65535 := by
        have := Wire.foldCarries_lt sum.val; omega
      omega
    · intro hmod
      have hfc65 : Wire.foldCarries sum.val = 65535 := by omega
      apply UScalar.eq_of_val_eq
      change val.val = 0
      omega
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hval_iff, hm]

theorem options_general_spec (area : Slice U8) (h40 : area.length ≤ 40) :
    segment.options_general area ⦃ r => OptOut [] r (TcpProtoSpec.parseOptions (tb area.val)) ⦄ := by
  unfold segment.options_general
  step with absent_spec as ⟨s, hs, hi⟩
  have := options_loop_spec area h40 _ s [] 0#usize rfl (by simp) hs hi
  simpa using this

theorem options_spec (area : Slice U8) (h40 : area.length ≤ 40) :
    segment.options area ⦃ r => OptOut [] r (TcpProtoSpec.parseOptions (tb area.val)) ⦄ := by
  have hav : area.val.length = area.length := rfl
  unfold segment.options
  step as ⟨empty, hempty⟩
  by_cases hemp : area.length = 0
  · have hbt : empty = true := by rw [hempty]; exact hemp
    simp only [hbt, ↓reduceIte]
    step with absent_spec as ⟨s, hs, _⟩
    have hnil : area.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil]
    simp [tb, TcpProtoSpec.parseOptions, OptOut, hs]
  · have hbf : empty = false := by
      cases he : empty
      · rfl
      · exfalso; exact hemp (hempty.mp he)
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    by_cases h12 : area.length = 12
    · have hlen12 : Slice.len area = 12#usize := UScalar.eq_of_val_eq (by simpa using h12)
      simp only [hlen12, ↓reduceIte]
      step with be16_spec area 0#usize (by scalar_tac) as ⟨w0, hw0⟩
      step with be16_spec area 10#usize (by scalar_tac) as ⟨w10, hw10⟩
      by_cases hcase1 : w0 = 2058#u16 ∧ w10 = 0#u16
      · obtain ⟨hc0, hc10⟩ := hcase1
        simp only [hc0, hc10, decide_true, Bool.and_self, ↓reduceIte]
        step with be64_in_spec area 2#usize (by scalar_tac) as ⟨stamps, hstamps⟩
        step with absent_spec as ⟨s, hs, _⟩
        step as ⟨sh, hsh, _⟩
        simp only [lift, bind_ok, WP.spec_ok]
        have hw0' : w0.val = area.val[0]!.val * 256 + area.val[1]!.val := by simpa using hw0
        have hw10' : w10.val = area.val[10]!.val * 256 + area.val[11]!.val := by simpa using hw10
        have hb0 : area.val[0]!.val = 8 := by
          have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have : w0.val = 2058 := by rw [hc0]; rfl
          omega
        have hb1 : area.val[1]!.val = 10 := by
          have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have : w0.val = 2058 := by rw [hc0]; rfl
          omega
        have hb10 : area.val[10]!.val = 0 := by
          have := u8_lt area.val[10]!; have := u8_lt area.val[11]!; have : w10.val = 0 := by rw [hc10]; rfl
          omega
        have hb11 : area.val[11]!.val = 0 := by
          have := u8_lt area.val[10]!; have := u8_lt area.val[11]!; have : w10.val = 0 := by rw [hc10]; rfl
          omega
        have halist : area.val = [area.val[0]!, area.val[1]!, area.val[2]!, area.val[3]!, area.val[4]!,
            area.val[5]!, area.val[6]!, area.val[7]!, area.val[8]!, area.val[9]!, area.val[10]!, area.val[11]!] := by
          rcases h12' : area.val with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
          all_goals simp_all [List.length]
        obtain ⟨hl, hr⟩ := halves stamps.val _ _ _ _ _ _ _ _ (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _)
          (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _) hstamps
        have hlv : (UScalar.cast UScalarTy.U32 sh).val = ((area.val[2]!.val * 256 + area.val[3]!.val) * 256 +
            area.val[4]!.val) * 256 + area.val[5]!.val := by
          rw [UScalar.cast_val_eq, hsh, div_shift32, pow_u32]; exact hl
        have hrv : (UScalar.cast UScalarTy.U32 stamps).val = ((area.val[6]!.val * 256 + area.val[7]!.val) * 256 +
            area.val[8]!.val) * 256 + area.val[9]!.val := by
          rw [UScalar.cast_val_eq, pow_u32]; exact hr
        have hpo : TcpProtoSpec.parseOptions (tb area.val) =
            .ok [.timestamps (UInt32.ofNat (UScalar.cast .U32 sh).val) (UInt32.ofNat (UScalar.cast .U32 stamps).val)] := by
          conv_lhs => rw [halist]
          simp only [tb, List.map_cons, List.map_nil]
          have hu0 : UInt8.ofNat area.val[0]!.val = 8 := by rw [hb0]; rfl
          have hu1 : UInt8.ofNat area.val[1]!.val = 10 := by rw [hb1]; rfl
          have hu10 : UInt8.ofNat area.val[10]!.val = 0 := by rw [hb10]; rfl
          have hu11 : UInt8.ofNat area.val[11]!.val = 0 := by rw [hb11]; rfl
          rw [hu0, hu1, hu10, hu11]
          rw [TcpProtoSpec.parseOptions.eq_3]
          have h10 : UInt8.toNat 10 - 2 = 8 := rfl
          simp (config := {decide := true}) only [TcpProtoSpec.kindEol, TcpProtoSpec.kindNop,
            TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule, TcpProtoSpec.kindMss,
            TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted, TcpProtoSpec.kindSack,
            TcpProtoSpec.kindTimestamps, List.length_cons, List.length_nil, ↓reduceIte, h10,
            List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
          rw [TcpProtoSpec.parseOptions.eq_3]
          simp (config := {decide := true}) only [TcpProtoSpec.kindEol, List.all_cons, List.all_nil,
            Bool.and_self, ↓reduceIte, TcpProtoSpec.decodeOption, TcpProtoSpec.kindTimestamps,
            TcpProtoSpec.be32At, TcpProtoSpec.be16At, TcpProtoSpec.byteAt, List.getD_cons_zero,
            List.getD_cons_succ, toNat_ofNat_u8]
          rw [hlv, hrv]
          exact congrArg Except.ok (congrArg (fun x => [x])
            (congrArg₂ TcpProtoSpec.TcpOption.timestamps
              (congrArg UInt32.ofNat (by omega))
              (congrArg UInt32.ofNat (by omega))))
        rw [hpo]
        simp only [OptOut, List.nil_append]
        have hnone : s.timestamps = none := by
          obtain ⟨_, _, c, _, _, _⟩ := hs; cases ht : s.timestamps <;> simp [tsOf, ht] at c ⊢
        exact rep_ts_none hs hnone rfl
      · have hbf1 : (decide (w0 = 2058#u16) && decide (w10 = 0#u16)) = false := by
          by_cases h1 : w0 = 2058#u16 <;> by_cases h2 : w10 = 0#u16
          · exact False.elim (hcase1 ⟨h1, h2⟩)
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        simp only [hbf1, Bool.false_eq_true, ↓reduceIte]
        step with be32_spec area 0#usize (by scalar_tac) as ⟨w32, hw32⟩
        by_cases hcase2 : w32 = 16844810#u32
        · simp only [hcase2, ↓reduceIte]
          step with be64_in_spec area 4#usize (by scalar_tac) as ⟨stamps, hstamps⟩
          step with absent_spec as ⟨s, hs, _⟩
          step as ⟨sh, hsh, _⟩
          simp only [lift, bind_ok, WP.spec_ok]
          have hw32' : w32.val = ((area.val[0]!.val * 256 + area.val[1]!.val) * 256 + area.val[2]!.val) * 256 + area.val[3]!.val := by
            simpa using hw32
          have hwv : w32.val = 16844810 := by rw [hcase2]; rfl
          have hb0 : area.val[0]!.val = 1 := by
            have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have := u8_lt area.val[2]!; have := u8_lt area.val[3]!
            omega
          have hb1 : area.val[1]!.val = 1 := by
            have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have := u8_lt area.val[2]!; have := u8_lt area.val[3]!
            omega
          have hb2 : area.val[2]!.val = 8 := by
            have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have := u8_lt area.val[2]!; have := u8_lt area.val[3]!
            omega
          have hb3 : area.val[3]!.val = 10 := by
            have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have := u8_lt area.val[2]!; have := u8_lt area.val[3]!
            omega
          have halist : area.val = [area.val[0]!, area.val[1]!, area.val[2]!, area.val[3]!, area.val[4]!,
              area.val[5]!, area.val[6]!, area.val[7]!, area.val[8]!, area.val[9]!, area.val[10]!, area.val[11]!] := by
            rcases h12' : area.val with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
            all_goals simp_all [List.length]
          obtain ⟨hl, hr⟩ := halves stamps.val _ _ _ _ _ _ _ _ (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _)
            (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _) hstamps
          have hlv : (UScalar.cast UScalarTy.U32 sh).val = ((area.val[4]!.val * 256 + area.val[5]!.val) * 256 +
              area.val[6]!.val) * 256 + area.val[7]!.val := by
            rw [UScalar.cast_val_eq, hsh, div_shift32, pow_u32]; exact hl
          have hrv : (UScalar.cast UScalarTy.U32 stamps).val = ((area.val[8]!.val * 256 + area.val[9]!.val) * 256 +
              area.val[10]!.val) * 256 + area.val[11]!.val := by
            rw [UScalar.cast_val_eq, pow_u32]; exact hr
          have hpo : TcpProtoSpec.parseOptions (tb area.val) =
              .ok [.timestamps (UInt32.ofNat (UScalar.cast .U32 sh).val) (UInt32.ofNat (UScalar.cast .U32 stamps).val)] := by
            conv_lhs => rw [halist]
            simp only [tb, List.map_cons, List.map_nil]
            have hu0 : UInt8.ofNat area.val[0]!.val = 1 := by rw [hb0]; rfl
            have hu1 : UInt8.ofNat area.val[1]!.val = 1 := by rw [hb1]; rfl
            have hu2 : UInt8.ofNat area.val[2]!.val = 8 := by rw [hb2]; rfl
            have hu3 : UInt8.ofNat area.val[3]!.val = 10 := by rw [hb3]; rfl
            rw [hu0, hu1, hu2, hu3]
            rw [TcpProtoSpec.parseOptions.eq_3]
            simp (config := {decide := true}) only [TcpProtoSpec.kindEol, TcpProtoSpec.kindNop, ↓reduceIte]
            rw [TcpProtoSpec.parseOptions.eq_3]
            simp (config := {decide := true}) only [TcpProtoSpec.kindEol, TcpProtoSpec.kindNop, ↓reduceIte]
            rw [TcpProtoSpec.parseOptions.eq_3]
            have h10 : UInt8.toNat 10 - 2 = 8 := rfl
            simp (config := {decide := true}) only [TcpProtoSpec.kindEol, TcpProtoSpec.kindNop,
              TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule, TcpProtoSpec.kindMss,
              TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted, TcpProtoSpec.kindSack,
              TcpProtoSpec.kindTimestamps, List.length_cons, List.length_nil, ↓reduceIte, h10,
              List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
            rw [TcpProtoSpec.parseOptions.eq_1]
            simp (config := {decide := true}) only [TcpProtoSpec.decodeOption, TcpProtoSpec.kindTimestamps,
              TcpProtoSpec.be32At, TcpProtoSpec.be16At, TcpProtoSpec.byteAt, List.getD_cons_zero,
              List.getD_cons_succ, toNat_ofNat_u8]
            rw [hlv, hrv]
            exact congrArg Except.ok (congrArg (fun x => [x])
              (congrArg₂ TcpProtoSpec.TcpOption.timestamps
                (congrArg UInt32.ofNat (by omega))
                (congrArg UInt32.ofNat (by omega))))
          rw [hpo]
          simp only [OptOut, List.nil_append]
          have hnone : s.timestamps = none := by
            obtain ⟨_, _, c, _, _, _⟩ := hs; cases ht : s.timestamps <;> simp [tsOf, ht] at c ⊢
          exact rep_ts_none hs hnone rfl
        · simp only [hcase2, ↓reduceIte]
          exact options_general_spec area h40
    · have hne12 : Slice.len area ≠ 12#usize := by intro h; apply h12; have := congrArg UScalar.val h; simpa using this
      simp only [hne12, ↓reduceIte]
      exact options_general_spec area h40

/-- Both timestamp shortcuts and the general receive parser select the exact
first values of the tolerated option stream. -/
theorem options_received_spec (area : Slice U8) (h40 : area.length ≤ 40) :
    segment.options_received area ⦃ result =>
      ∃ options, TcpProtoSpec.OptionsTolerated (tb area.val) options ∧ Rep result options ⦄ := by
  have hav : area.val.length = area.length := rfl
  unfold segment.options_received
  step as ⟨empty, hempty⟩
  by_cases hemp : area.length = 0
  · have hbt : empty = true := by rw [hempty]; exact hemp
    simp only [hbt, ↓reduceIte]
    step with absent_spec as ⟨s, hs, _⟩
    have hnil : area.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil]
    exact ⟨[], .nil, hs⟩
  · have hbf : empty = false := by
      cases he : empty
      · rfl
      · exfalso; exact hemp (hempty.mp he)
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    by_cases h12 : area.length = 12
    · have hlen12 : Slice.len area = 12#usize := UScalar.eq_of_val_eq (by simpa using h12)
      simp only [hlen12, ↓reduceIte]
      step with be16_spec area 0#usize (by scalar_tac) as ⟨w0, hw0⟩
      step as ⟨w10, hw10⟩
      by_cases hcase1 : w0 = 2058#u16 ∧ w10 = segment.EOL
      · obtain ⟨hc0, hc10⟩ := hcase1
        simp only [hc0, hc10, decide_true, Bool.and_self, ↓reduceIte]
        step with be64_in_spec area 2#usize (by scalar_tac) as ⟨stamps, hstamps⟩
        step with absent_spec as ⟨s, hs, _⟩
        step as ⟨sh, hsh, _⟩
        simp only [lift, bind_ok, WP.spec_ok]
        have hw0' : w0.val = area.val[0]!.val * 256 + area.val[1]!.val := by simpa using hw0
        have hb0 : area.val[0]!.val = 8 := by
          have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have : w0.val = 2058 := by rw [hc0]; rfl
          omega
        have hb1 : area.val[1]!.val = 10 := by
          have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have : w0.val = 2058 := by rw [hc0]; rfl
          omega
        have hb10 : area.val[10]!.val = 0 := by
          have same : area.val[10]! = w10 := by
            simp [hw10, List.getElem!_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : 10 < area.val.length)]
          rw [same, hc10, segment.EOL]
          rfl
        have halist : area.val = [area.val[0]!, area.val[1]!, area.val[2]!, area.val[3]!, area.val[4]!,
            area.val[5]!, area.val[6]!, area.val[7]!, area.val[8]!, area.val[9]!, area.val[10]!, area.val[11]!] := by
          rcases h12' : area.val with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
          all_goals simp_all [List.length]
        obtain ⟨hl, hr⟩ := halves stamps.val _ _ _ _ _ _ _ _ (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _)
          (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _) hstamps
        have hlv : (UScalar.cast UScalarTy.U32 sh).val = ((area.val[2]!.val * 256 + area.val[3]!.val) * 256 +
            area.val[4]!.val) * 256 + area.val[5]!.val := by
          rw [UScalar.cast_val_eq, hsh, div_shift32, pow_u32]; exact hl
        have hrv : (UScalar.cast UScalarTy.U32 stamps).val = ((area.val[6]!.val * 256 + area.val[7]!.val) * 256 +
            area.val[8]!.val) * 256 + area.val[9]!.val := by
          rw [UScalar.cast_val_eq, pow_u32]; exact hr
        refine ⟨[.timestamps (UInt32.ofNat (UScalar.cast .U32 sh).val)
          (UInt32.ofNat (UScalar.cast .U32 stamps).val)], ?_, ?_⟩
        · rw [halist]
          simp only [tb, List.map_cons, List.map_nil]
          have hu0 : UInt8.ofNat area.val[0]!.val = 8 := by rw [hb0]; rfl
          have hu1 : UInt8.ofNat area.val[1]!.val = 10 := by rw [hb1]; rfl
          have hu10 : UInt8.ofNat area.val[10]!.val = 0 := by rw [hb10]; rfl
          rw [hu0, hu1, hu10]
          have decoded : TcpProtoSpec.decodeOption 8
              [UInt8.ofNat area.val[2]!.val, UInt8.ofNat area.val[3]!.val,
               UInt8.ofNat area.val[4]!.val, UInt8.ofNat area.val[5]!.val,
               UInt8.ofNat area.val[6]!.val, UInt8.ofNat area.val[7]!.val,
               UInt8.ofNat area.val[8]!.val, UInt8.ofNat area.val[9]!.val] =
              .timestamps (UInt32.ofNat (UScalar.cast .U32 sh).val)
                (UInt32.ofNat (UScalar.cast .U32 stamps).val) := by
            simp (config := {decide := true}) only [TcpProtoSpec.decodeOption,
              TcpProtoSpec.kindTimestamps, TcpProtoSpec.kindMss, TcpProtoSpec.kindWindowScale,
              TcpProtoSpec.kindSackPermitted, TcpProtoSpec.kindSack, ↓reduceIte,
              TcpProtoSpec.be32At, TcpProtoSpec.be16At, TcpProtoSpec.byteAt,
              List.getD_cons_zero, List.getD_cons_succ, toNat_ofNat_u8]
            rw [hlv, hrv]
            exact congrArg₂ TcpProtoSpec.TcpOption.timestamps
              (congrArg UInt32.ofNat (by omega)) (congrArg UInt32.ofNat (by omega))
          rw [← decoded]
          exact TcpProtoSpec.OptionsTolerated.option (by decide) (by decide)
            (by decide) (by change 8 ≤ 10; omega) (by decide) (.eol _)
        · have hnone : s.timestamps = none := by
            obtain ⟨_, _, c, _, _, _⟩ := hs; cases ht : s.timestamps <;> simp [tsOf, ht] at c ⊢
          exact rep_ts_none hs hnone rfl
      · have hbf1 : (decide (w0 = 2058#u16) && decide (w10 = segment.EOL)) = false := by
          by_cases h1 : w0 = 2058#u16 <;> by_cases h2 : w10 = segment.EOL
          · exact False.elim (hcase1 ⟨h1, h2⟩)
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        simp only [hbf1, Bool.false_eq_true, ↓reduceIte]
        step with be32_spec area 0#usize (by scalar_tac) as ⟨w32, hw32⟩
        by_cases hcase2 : w32 = 16844810#u32
        · simp only [hcase2, ↓reduceIte]
          step with be64_in_spec area 4#usize (by scalar_tac) as ⟨stamps, hstamps⟩
          step with absent_spec as ⟨s, hs, _⟩
          step as ⟨sh, hsh, _⟩
          simp only [lift, bind_ok, WP.spec_ok]
          have hw32' : w32.val = ((area.val[0]!.val * 256 + area.val[1]!.val) * 256 + area.val[2]!.val) * 256 + area.val[3]!.val := by
            simpa using hw32
          have hwv : w32.val = 16844810 := by rw [hcase2]; rfl
          have hb0 : area.val[0]!.val = 1 := by
            have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have := u8_lt area.val[2]!; have := u8_lt area.val[3]!
            omega
          have hb1 : area.val[1]!.val = 1 := by
            have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have := u8_lt area.val[2]!; have := u8_lt area.val[3]!
            omega
          have hb2 : area.val[2]!.val = 8 := by
            have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have := u8_lt area.val[2]!; have := u8_lt area.val[3]!
            omega
          have hb3 : area.val[3]!.val = 10 := by
            have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have := u8_lt area.val[2]!; have := u8_lt area.val[3]!
            omega
          have halist : area.val = [area.val[0]!, area.val[1]!, area.val[2]!, area.val[3]!, area.val[4]!,
              area.val[5]!, area.val[6]!, area.val[7]!, area.val[8]!, area.val[9]!, area.val[10]!, area.val[11]!] := by
            rcases h12' : area.val with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
            all_goals simp_all [List.length]
          obtain ⟨hl, hr⟩ := halves stamps.val _ _ _ _ _ _ _ _ (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _)
            (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _) hstamps
          have hlv : (UScalar.cast UScalarTy.U32 sh).val = ((area.val[4]!.val * 256 + area.val[5]!.val) * 256 +
              area.val[6]!.val) * 256 + area.val[7]!.val := by
            rw [UScalar.cast_val_eq, hsh, div_shift32, pow_u32]; exact hl
          have hrv : (UScalar.cast UScalarTy.U32 stamps).val = ((area.val[8]!.val * 256 + area.val[9]!.val) * 256 +
              area.val[10]!.val) * 256 + area.val[11]!.val := by
            rw [UScalar.cast_val_eq, pow_u32]; exact hr
          refine ⟨[.timestamps (UInt32.ofNat (UScalar.cast .U32 sh).val)
            (UInt32.ofNat (UScalar.cast .U32 stamps).val)], ?_, ?_⟩
          · rw [halist]
            simp only [tb, List.map_cons, List.map_nil]
            have hu0 : UInt8.ofNat area.val[0]!.val = 1 := by rw [hb0]; rfl
            have hu1 : UInt8.ofNat area.val[1]!.val = 1 := by rw [hb1]; rfl
            have hu2 : UInt8.ofNat area.val[2]!.val = 8 := by rw [hb2]; rfl
            have hu3 : UInt8.ofNat area.val[3]!.val = 10 := by rw [hb3]; rfl
            rw [hu0, hu1, hu2, hu3]
            have decoded : TcpProtoSpec.decodeOption 8
                [UInt8.ofNat area.val[4]!.val, UInt8.ofNat area.val[5]!.val,
                 UInt8.ofNat area.val[6]!.val, UInt8.ofNat area.val[7]!.val,
                 UInt8.ofNat area.val[8]!.val, UInt8.ofNat area.val[9]!.val,
                 UInt8.ofNat area.val[10]!.val, UInt8.ofNat area.val[11]!.val] =
                .timestamps (UInt32.ofNat (UScalar.cast .U32 sh).val)
                  (UInt32.ofNat (UScalar.cast .U32 stamps).val) := by
              simp (config := {decide := true}) only [TcpProtoSpec.decodeOption,
                TcpProtoSpec.kindTimestamps, TcpProtoSpec.kindMss, TcpProtoSpec.kindWindowScale,
                TcpProtoSpec.kindSackPermitted, TcpProtoSpec.kindSack, ↓reduceIte,
                TcpProtoSpec.be32At, TcpProtoSpec.be16At, TcpProtoSpec.byteAt,
                List.getD_cons_zero, List.getD_cons_succ, toNat_ofNat_u8]
              rw [hlv, hrv]
              exact congrArg₂ TcpProtoSpec.TcpOption.timestamps
                (congrArg UInt32.ofNat (by omega)) (congrArg UInt32.ofNat (by omega))
            rw [← decoded]
            exact .nop (.nop (TcpProtoSpec.OptionsTolerated.option (by decide) (by decide)
              (by decide) (by change 8 ≤ 8; omega) (by decide) .nil))
          · have hnone : s.timestamps = none := by
              obtain ⟨_, _, c, _, _, _⟩ := hs; cases ht : s.timestamps <;> simp [tsOf, ht] at c ⊢
            exact rep_ts_none hs hnone rfl
        · simp only [hcase2, ↓reduceIte]
          exact options_received_general_spec area h40
    · have hne12 : Slice.len area ≠ 12#usize := by intro h; apply h12; have := congrArg UScalar.val h; simpa using this
      simp only [hne12, ↓reduceIte]
      exact options_received_general_spec area h40

#print axioms options_received_spec

/-- The header fields of the translation as the spec's header. -/
def hdrOf (f : segment.Fields) : TcpProtoSpec.Header :=
  { srcPort := UInt16.ofNat f.source_port.val, dstPort := UInt16.ofNat f.destination_port.val,
    seq := UInt32.ofNat f.sequence.val, ack := UInt32.ofNat f.acknowledgment.val,
    dataOffset := f.data_offset.val, reserved := f.reserved.val,
    flags := TcpProtoSpec.Flags.ofNat f.flags.val, window := UInt16.ofNat f.window.val,
    checksum := UInt16.ofNat f.checksum.val, urgent := UInt16.ofNat f.urgent.val }

theorem hdrOf_eq (f : segment.Fields) (bs : TcpProtoSpec.Bytes) (h : FieldsOk f bs) :
    hdrOf f = TcpProtoSpec.parseHeader bs := by
  obtain ⟨a, b, c, d, e, g, k, w, x, y⟩ := h
  simp only [hdrOf, TcpProtoSpec.parseHeader, a, b, c, d, e, g, k, w, x, y]

/-- The translation's result on a segment against the spec's. -/
def DecOut (bytes : List U8) :
    core.result.Result segment.Decoded segment.DecodeError →
      Except TcpProtoSpec.DecodeError TcpProtoSpec.Segment → Prop
  | .Ok d, .ok seg => hdrOf d.fields = seg.header ∧ Rep d.options seg.options ∧
      seg.data = tb (bytes.drop (4 * d.fields.data_offset.val))
  | .Err e, .error e' => errOf e = e'
  | _, _ => False

theorem decode_spec (net : segment.Network) (bytes : Slice U8) :
    segment.decode net bytes ⦃ r => DecOut bytes.val r (TcpProtoSpec.decode (netOf net) (tb bytes.val)) ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  unfold segment.decode TcpProtoSpec.decode
  simp only [tb_length]
  by_cases h20 : bytes.length < 20
  · have : Slice.len bytes < segment.FIXED_LEN := by simp [segment.FIXED_LEN]; scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, TcpProtoSpec.fixedHeaderLen, hav, h20]
    simp [DecOut, errOf]
  · have : ¬ Slice.len bytes < segment.FIXED_LEN := by simp [segment.FIXED_LEN]; scalar_tac
    simp only [this, ↓reduceIte, TcpProtoSpec.fixedHeaderLen, hav, h20]
    obtain ⟨m, hm, hmv⟩ : ∃ m, segment.max_segment_len net = ok m ∧
        m.val = TcpProtoSpec.maxSegmentLen (netOf net) := by
      cases net <;> exact ⟨_, rfl, by simp [netOf, TcpProtoSpec.maxSegmentLen]⟩
    rw [hm]
    simp only [bind_ok]
    by_cases hlong : TcpProtoSpec.maxSegmentLen (netOf net) < bytes.length
    · have : m < Slice.len bytes := by scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok, hlong]
      simp [DecOut, errOf]
    · have : ¬ m < Slice.len bytes := by scalar_tac
      simp only [this, ↓reduceIte, hlong]
      step as ⟨offByte, hoffByte⟩
      step as ⟨data_offset, hdo_shr, _⟩
      have h12 : bytes.val[12]! = offByte := by
        simp [hoffByte, List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : 12 < bytes.val.length)]
      have hdo_val : data_offset.val = (TcpProtoSpec.parseHeader (tb bytes.val)).dataOffset := by
        simp only [TcpProtoSpec.parseHeader]
        rw [hdo_shr, Nat.shiftRight_eq_div_pow, byteAt_tb _ _ (by omega), h12]
      have hoff16 : data_offset.val < 16 := by
        rw [hdo_shr, Nat.shiftRight_eq_div_pow]; have := u8_lt offByte; omega
      by_cases h5 : data_offset.val < 5
      · have : data_offset < 5#u8 := by scalar_tac
        have h5' : (TcpProtoSpec.parseHeader (tb bytes.val)).dataOffset < 5 := by omega
        simp only [this, ↓reduceIte, WP.spec_ok, h5']
        simp [DecOut, errOf]
      · have : ¬ data_offset < 5#u8 := by scalar_tac
        have h5' : ¬ (TcpProtoSpec.parseHeader (tb bytes.val)).dataOffset < 5 := by omega
        simp only [this, ↓reduceIte, h5']
        simp only [lift, bind_ok]
        step as ⟨hl, hhl⟩
        have hhlv : hl.val = 4 * data_offset.val := by
          have : (UScalar.cast UScalarTy.Usize data_offset).val = data_offset.val := by scalar_tac
          omega
        by_cases hbey : bytes.length < 4 * data_offset.val
        · have : Slice.len bytes < hl := by scalar_tac
          have hbey' : bytes.length < 4 * (TcpProtoSpec.parseHeader (tb bytes.val)).dataOffset := by omega
          simp only [this, ↓reduceIte, WP.spec_ok, hbey']
          simp [DecOut, errOf]
        · have : ¬ Slice.len bytes < hl := by scalar_tac
          have hbey' : ¬ bytes.length < 4 * (TcpProtoSpec.parseHeader (tb bytes.val)).dataOffset := by omega
          simp only [this, ↓reduceIte, hbey']
          step with checksum_ok_spec net bytes (by omega) (by omega) as ⟨b, hb⟩
          rw [← hb]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, Bool.not_false]
            simp [DecOut, errOf]
          · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
            step with fields_spec bytes (by omega) as ⟨f, hf⟩
            have hh := hdrOf_eq f _ hf
            have hfoff : f.data_offset.val = data_offset.val := by
              have : (hdrOf f).dataOffset = (TcpProtoSpec.parseHeader (tb bytes.val)).dataOffset := by rw [hh]
              change f.data_offset.val = _ at this
              omega
            step as ⟨sl, hsl⟩
            · simp [segment.FIXED_LEN]; scalar_tac
            have hF : (segment.FIXED_LEN).val = 20 := by simp [segment.FIXED_LEN]
            have hHL : TcpProtoSpec.headerLen (tb bytes.val) = hl.val := by
              unfold TcpProtoSpec.headerLen; rw [← hf.off]; omega
            have hsv : tb sl.val = TcpProtoSpec.optionArea (tb bytes.val) := by
              rw [hsl, TcpProtoSpec.optionArea, hHL, hF, List.slice, ← tb_drop, ← tb_take]
              rfl
            have h40 : sl.length ≤ 40 := by
              have : sl.val.length ≤ 40 := by rw [hsl, hF, List.slice]; simp; omega
              exact this
            step with options_spec sl h40 as ⟨r, hr⟩
            rw [hsv] at hr
            have hpay : TcpProtoSpec.payload (tb bytes.val) = tb (bytes.val.drop (4 * f.data_offset.val)) := by
              rw [TcpProtoSpec.payload, hHL, tb_drop]; congr 1; omega
            cases r with
            | Ok o =>
              simp only [WP.spec_ok]
              cases hpo : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea (tb bytes.val)) with
              | ok os =>
                rw [hpo] at hr
                simp only [OptOut, List.nil_append] at hr
                exact ⟨hh, hr, hpay⟩
              | error e => rw [hpo] at hr; simp [OptOut] at hr
            | Err e =>
              simp only [WP.spec_ok]
              cases hpo : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea (tb bytes.val)) with
              | ok os => rw [hpo] at hr; simp [OptOut] at hr
              | error e' =>
                rw [hpo] at hr
                simp only [OptOut] at hr
                exact hr

/-! ## Writing octets -/

theorem u16_to_be_bytes (x : U16) :
    (core.num.U16.to_be_bytes x).val = Wire.beBytes 2 x.val := by
  have number : Wire.beNat (core.num.U16.to_be_bytes x).val = x.val := by
    have digits := core.num.U16.to_be_bytes.step_spec x
    simp only [lift, WP.spec_ok] at digits
    have mapped : (x.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv = x.bv.toBEBytes := by
      rw [List.map_map]
      exact List.map_id _
    rw [digits, ← fromBEBytes_toNat, mapped]
    rw [BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toBEBytes, List.reverse_reverse]
    rw [BitVec.fromLEBytes_toLEBytes (w := 16) (by decide)]
    rfl
  have bytes := Wire.beBytes_beNat (core.num.U16.to_be_bytes x).val
  have size : (core.num.U16.to_be_bytes x).val.length = 2 := by simp
  rw [size, number] at bytes
  exact bytes.symm

/-- `l` with the octets `w` written from `a` on. -/
def wr (l : List U8) (a : Nat) (w : List U8) : List U8 := l.take a ++ w ++ l.drop (a + w.length)

theorem wr_length (l : List U8) (a : Nat) (w : List U8) (h : a + w.length ≤ l.length) :
    (wr l a w).length = l.length := by
  simp [wr]; omega

theorem set_wr (l : List U8) (a : Nat) (x : U8) (h : a < l.length) : l.set a x = wr l a [x] := by
  unfold wr
  simp [List.set_eq_take_append_cons_drop, h]

theorem wr_wr (l : List U8) (a : Nat) (w1 w2 : List U8) (h : a + w1.length + w2.length ≤ l.length) :
    wr (wr l a w1) (a + w1.length) w2 = wr l a (w1 ++ w2) := by
  unfold wr
  have h1 : (l.take a).length = a := by simp; omega
  rw [List.take_append, List.take_append]
  simp [h1, List.drop_append, List.take_drop, List.drop_drop]
  have e1 : List.take (a + w1.length) (List.take a l) = List.take a l := by
    rw [List.take_take]; congr 1; omega
  have e2 : List.drop (a + w1.length + w2.length) (List.take a l) = [] :=
    List.drop_eq_nil_of_le (by simp; omega)
  have e3 : List.drop (a + w1.length + w2.length - a) w1 = [] := List.drop_eq_nil_of_le (by omega)
  have e4 : a + w1.length + (a + w1.length + w2.length - a - w1.length) = a + (w1.length + w2.length) := by
    omega
  rw [e1, e2, e3, e4]
  simp

theorem wr_set (l : List U8) (a : Nat) (w : List U8) (x : U8) (h : a + w.length + 1 ≤ l.length) :
    (wr l a w).set (a + w.length) x = wr l a (w ++ [x]) := by
  rw [set_wr _ _ _ (by rw [wr_length _ _ _ (by omega)]; omega), wr_wr _ _ _ _ (by simp; omega)]

theorem set2 (l : List U8) (a : Nat) (x y : U8) (h : a + 2 ≤ l.length) :
    (l.set a x).set (a + 1) y = wr l a [x, y] := by
  rw [set_wr l a x (by omega)]
  exact wr_set l a [x] y (by simp; omega)

theorem set3 (l : List U8) (a : Nat) (x y z : U8) (h : a + 3 ≤ l.length) :
    ((l.set a x).set (a + 1) y).set (a + 2) z = wr l a [x, y, z] := by
  rw [set2 l a x y (by omega)]
  rw [show a + 2 = a + [x, y].length from rfl, wr_set l a [x, y] z (by simp; omega)]
  rfl

theorem set4 (l : List U8) (a : Nat) (x y z u : U8) (h : a + 4 ≤ l.length) :
    ((((l.set a x).set (a + 1) y).set (a + 2) z).set (a + 3) u) = wr l a [x, y, z, u] := by
  rw [set2 l a x y (by omega)]
  rw [show a + 2 = a + [x, y].length from rfl, wr_set l a [x, y] z (by simp; omega)]
  rw [show a + 3 = a + ([x, y] ++ [z]).length from rfl, wr_set l a _ u (by simp; omega)]
  rfl

theorem upd (s : Slice U8) (i : Usize) (x : U8) (h : i.val < s.length) :
    Slice.update s i x ⦃ r => r = s.set i x ⦄ := by
  have := Slice.update_spec s i x h
  exact this

theorem setSlice_wr (l w : List U8) (a : Nat) (h : a + w.length ≤ l.length) : l.setSlice! a w = wr l a w := by
  simp [List.setSlice!, wr, Nat.min_eq_left (by omega : w.length ≤ l.length - a)]

theorem put16_spec (bytes : Slice U8) (at' : Usize) (v : U16) (h : at'.val + 2 ≤ bytes.length) :
    segment.put16 bytes at' v ⦃ b => b.val = wr bytes.val at'.val (Wire.beBytes 2 v.val) ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  unfold segment.put16
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice (core.num.U16.to_be_bytes v))
    (by simp [hsl, hi, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
  rw [hback, hs2, Slice.setSlice!_val]
  simp only [Array.to_slice, Slice.from_val]
  rw [u16_to_be_bytes, setSlice_wr _ _ _ (by simp [Wire.beBytes]; omega)]

theorem put32_spec (bytes : Slice U8) (at' : Usize) (v : U32) (h : at'.val + 4 ≤ bytes.length) :
    segment.put32 bytes at' v ⦃ b => b.val = wr bytes.val at'.val (Wire.beBytes 4 v.val) ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  unfold segment.put32
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice (core.num.U32.to_be_bytes v))
    (by simp [hsl, hi, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
  rw [hback, hs2, Slice.setSlice!_val]
  simp only [Array.to_slice, Slice.from_val]
  rw [u32_to_be_bytes, setSlice_wr _ _ _ (by simp [Wire.beBytes]; omega)]

theorem u64_to_be_bytes (x : U64) :
    (core.num.U64.to_be_bytes x).val = Wire.beBytes 8 x.val := by
  have number : Wire.beNat (core.num.U64.to_be_bytes x).val = x.val := by
    have digits := core.num.U64.to_be_bytes.step_spec x
    simp only [lift, WP.spec_ok] at digits
    have mapped : (x.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv = x.bv.toBEBytes := by
      rw [List.map_map]
      exact List.map_id _
    rw [digits, ← fromBEBytes_toNat, mapped]
    rw [BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toBEBytes, List.reverse_reverse]
    rw [BitVec.fromLEBytes_toLEBytes (w := 64) (by decide)]
    rfl
  have bytes := Wire.beBytes_beNat (core.num.U64.to_be_bytes x).val
  have size : (core.num.U64.to_be_bytes x).val.length = 8 := by simp
  rw [size, number] at bytes
  exact bytes.symm

theorem put64_spec (bytes : Slice U8) (at' : Usize) (v : U64) (h : at'.val + 8 ≤ bytes.length) :
    segment.put64 bytes at' v ⦃ b => b.val = wr bytes.val at'.val (Wire.beBytes 8 v.val) ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  unfold segment.put64
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice (core.num.U64.to_be_bytes v))
    (by simp [hsl, hi, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
  rw [hback, hs2, Slice.setSlice!_val]
  simp only [Array.to_slice, Slice.from_val]
  rw [u64_to_be_bytes, setSlice_wr _ _ _ (by simp [Wire.beBytes]; omega)]

/-- The `a + b` big-endian octets of a number are those of its high part,
then those of its low part. -/
theorem be_split : ∀ (a b x y : Nat), y < 256 ^ b →
    Wire.beBytes (a + b) (x * 256 ^ b + y) = Wire.beBytes a x ++ Wire.beBytes b y
  | 0, b, x, y, hy => by
    rw [Nat.zero_add, show Wire.beBytes 0 x = [] from rfl, List.nil_append,
      ← Wire.beBytes_beNat.beBytes_mod b (x * 256 ^ b + y), ← Wire.beBytes_beNat.beBytes_mod b y,
      Nat.add_comm, Nat.add_mul_mod_self_right]
  | a + 1, b, x, y, hy => by
    have hp : 0 < 256 ^ b := pow_pos (by norm_num) _
    have hd : (x * 256 ^ b + y) / 256 ^ b = x := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hy, Nat.zero_add]
    have e1 : Wire.beBytes (a + 1 + b) (x * 256 ^ b + y) =
        Wire.byte ((x * 256 ^ b + y) / 256 ^ (a + b)) :: Wire.beBytes (a + b) (x * 256 ^ b + y) := by
      rw [show a + 1 + b = (a + b) + 1 by omega]; rfl
    rw [e1, be_split a b x y hy]
    show _ = (Wire.byte (x / 256 ^ a) :: Wire.beBytes a x) ++ Wire.beBytes b y
    rw [pow_add, Nat.mul_comm (256 ^ a), ← Nat.div_div_eq_div_mul, hd]
    rfl

theorem be_one (b : U8) : Wire.beBytes 1 b.val = [b] := by
  simp [Wire.beBytes, Wire.byte_val_self]

theorem be_one_nat (n : Nat) : Wire.beBytes 1 n = [Wire.byte n] := by
  simp [Wire.beBytes]

/-- A header's last four octets zeroed first, then octets from 0 written
over all but fewer than four of them: the octets, then zeros. -/
theorem wr_pad (l : List U8) (hl : Nat) (W : List U8) (h4 : 4 ≤ hl) (hW1 : hl - 4 ≤ W.length)
    (hW2 : W.length ≤ hl) (hll : hl ≤ l.length) :
    wr (wr l (hl - 4) [0#u8, 0#u8, 0#u8, 0#u8]) 0 W = wr l 0 (W ++ List.replicate (hl - W.length) 0#u8) := by
  have hz : ([0#u8, 0#u8, 0#u8, 0#u8] : List U8) = List.replicate 4 0#u8 := rfl
  rw [hz]
  unfold wr
  have ht : (l.take (hl - 4)).length = hl - 4 := by simp; omega
  simp only [List.take_zero, List.nil_append, List.length_append, List.length_replicate, Nat.zero_add]
  rw [List.append_assoc W]
  congr 1
  rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by rw [ht]; omega), List.nil_append, ht,
    List.drop_append, List.drop_replicate, List.length_replicate,
    show W.length - (hl - 4) - 4 = 0 by omega, List.drop_zero]
  congr 1
  · congr 1; omega
  · congr 1; omega

/-! ## The options as sent -/

def mssR (s : segment.Summary) : List U8 :=
  match s.mss with
  | some m => [2#u8, 4#u8] ++ Wire.beBytes 2 m.val
  | none => []

def wsR (s : segment.Summary) : List U8 :=
  match s.window_scale with
  | some c => [3#u8, 3#u8, c]
  | none => []

def tsR (s : segment.Summary) : List U8 :=
  match s.timestamps with
  | some t => [8#u8, 10#u8] ++ Wire.beBytes 4 t.value.val ++ Wire.beBytes 4 t.echo.val
  | none => []

def spR (s : segment.Summary) : List U8 :=
  match s.sack_permitted with
  | .Yes => [4#u8, 2#u8]
  | .No => []

def blocksR : List segment.SackBlock → List U8
  | [] => []
  | b :: r => Wire.beBytes 4 b.left.val ++ Wire.beBytes 4 b.right.val ++ blocksR r

@[simp] theorem blocksR_length (bs : List segment.SackBlock) : (blocksR bs).length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b r ih => simp [blocksR, ih, Wire.beBytes]; omega

def sackR (s : segment.Summary) : List U8 :=
  if 0 < s.sack_len.val then
    [5#u8, Wire.byte (2 + 8 * s.sack_len.val)] ++ blocksR (s.sack.val.take s.sack_len.val)
  else []

/-- The option octets `put_options` writes. -/
def optBytesR (s : segment.Summary) : List U8 := mssR s ++ wsR s ++ tsR s ++ spR s ++ sackR s

theorem wr_nil (l : List U8) (a : Nat) : wr l a [] = l := by simp [wr]

theorem wr_wr' (l : List U8) (a b : Nat) (w1 w2 : List U8) (hb : b = a + w1.length)
    (h : a + w1.length + w2.length ≤ l.length) :
    wr (wr l a w1) b w2 = wr l a (w1 ++ w2) := by
  subst hb; exact wr_wr l a w1 w2 h

theorem put_mss_spec (bytes : Slice U8) (s : segment.Summary) (h : 20 + (mssR s).length ≤ bytes.length) :
    (match s.mss with
      | none => ok (bytes, segment.FIXED_LEN)
      | some mss => do
        let bytes2 ← Slice.update bytes segment.FIXED_LEN segment.MSS
        let i ← segment.FIXED_LEN + 1#usize
        let bytes3 ← Slice.update bytes2 i 4#u8
        let i1 ← segment.FIXED_LEN + 2#usize
        let bytes4 ← segment.put16 bytes3 i1 mss
        let at1 ← segment.FIXED_LEN + 4#usize
        ok (bytes4, at1)) ⦃ p => p.1.val = wr bytes.val 20 (mssR s) ∧ p.2.val = 20 + (mssR s).length ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  have hF : (segment.FIXED_LEN).val = 20 := by simp [segment.FIXED_LEN]
  cases hm : s.mss with
  | none => simp [mssR, hm, wr_nil, hF]
  | some m =>
    simp only [mssR, hm] at h ⊢
    simp [Wire.beBytes] at h
    step with upd bytes segment.FIXED_LEN _ (by omega) as ⟨b1, hb1⟩
    step as ⟨a1, ha1⟩
    step with upd b1 a1 _ (by rw [hb1]; simp; omega) as ⟨b2, hb2⟩
    step as ⟨a2, ha2⟩
    step with put16_spec b2 a2 m (by rw [hb2, hb1]; simp; omega) as ⟨b3, hb3⟩
    step as ⟨a3, ha3⟩
    refine ⟨?_, by simp [Wire.beBytes]; omega⟩
    rw [hb3, hb2, Slice.set_val_eq, hb1, Slice.set_val_eq, ha1, hF, ha2, hF, set2 _ _ _ _ (by omega),
      wr_wr' _ _ _ _ _ (by simp) (by simp [Wire.beBytes]; omega)]
    simp [segment.MSS]

theorem put_ws_spec (b : Slice U8) (at' : Usize) (s : segment.Summary)
    (h : at'.val + (wsR s).length ≤ b.length) :
    (match s.window_scale with
      | none => ok (b, at')
      | some shift => do
        let bytes3 ← Slice.update b at' segment.WINDOW_SCALE
        let i ← at' + 1#usize
        let bytes4 ← Slice.update bytes3 i 3#u8
        let i1 ← at' + 2#usize
        let s ← Slice.update bytes4 i1 shift
        let at2 ← at' + 3#usize
        ok (s, at2)) ⦃ p => p.1.val = wr b.val at'.val (wsR s) ∧ p.2.val = at'.val + (wsR s).length ⦄ := by
  have hav : b.val.length = b.length := rfl
  cases hm : s.window_scale with
  | none => simp [wsR, hm, wr_nil]
  | some c =>
    simp only [wsR, hm] at h ⊢
    simp at h
    step with upd b at' _ (by omega) as ⟨b1, hb1⟩
    step as ⟨a1, ha1⟩
    step with upd b1 a1 _ (by rw [hb1]; simp; omega) as ⟨b2, hb2⟩
    step as ⟨a2, ha2⟩
    step with upd b2 a2 _ (by rw [hb2, hb1]; simp; omega) as ⟨b3, hb3⟩
    step as ⟨a3, ha3⟩
    refine ⟨?_, by simp; omega⟩
    rw [hb3, Slice.set_val_eq, hb2, Slice.set_val_eq, hb1, Slice.set_val_eq, ha1, ha2,
      set3 _ _ _ _ _ (by omega)]
    simp [segment.WINDOW_SCALE]

theorem put_ts_spec (b : Slice U8) (at' : Usize) (s : segment.Summary)
    (h : at'.val + (tsR s).length ≤ b.length) :
    (match s.timestamps with
      | none => ok (b, at')
      | some stamps => do
        let i ← lift (core.convert.num.FromU16U8.from segment.TIMESTAMPS)
        let i1 ← i <<< 8#i32
        let i2 ← i1 + 10#u16
        let bytes4 ← segment.put16 b at' i2
        let i3 ← at' + 2#usize
        let i4 ← lift (core.convert.num.FromU64U32.from stamps.value)
        let i5 ← i4 <<< 32#i32
        let i6 ← lift (core.convert.num.FromU64U32.from stamps.echo)
        let i7 ← i5 + i6
        let bytes5 ← segment.put64 bytes4 i3 i7
        let at3 ← at' + 10#usize
        ok (bytes5, at3)) ⦃ p => p.1.val = wr b.val at'.val (tsR s) ∧ p.2.val = at'.val + (tsR s).length ⦄ := by
  have hav : b.val.length = b.length := rfl
  cases hm : s.timestamps with
  | none => simp [tsR, hm, wr_nil]
  | some t =>
    simp only [tsR, hm] at h ⊢
    simp [Wire.beBytes] at h
    have hv : t.value.val < 4294967296 := by scalar_tac
    have he : t.echo.val < 4294967296 := by scalar_tac
    simp only [lift, bind_ok]
    step as ⟨i1, hi1, _⟩
    step as ⟨i2, hi2⟩
    have e16 : U16.size = 65536 := by rw [U16.size_def, U16.numBits_def]; rfl
    have hi2v : i2.val = 2058 := by
      rw [hi2, hi1, Nat.shiftLeft_eq, e16, core.convert.num.FromU16U8.from_val_eq]; simp [segment.TIMESTAMPS]
    step with put16_spec b at' i2 (by omega) as ⟨b1, hb1⟩
    step as ⟨a2, ha2⟩
    step as ⟨i5, hi5, _⟩
    have hi5v : i5.val = t.value.val * 4294967296 := by
      rw [hi5, Nat.shiftLeft_eq, core.convert.num.FromU64U32.from_val_eq]
      have e2 : U64.size = 18446744073709551616 := by rw [U64.size_def, U64.numBits_def]; rfl
      rw [e2, show (2 : Nat) ^ 32 = 4294967296 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    step as ⟨i7, hi7⟩
    have hb1l : b1.length = b.length := by
      have e := congrArg List.length hb1
      rw [wr_length _ _ _ (by simp [Wire.beBytes]; omega)] at e
      exact e
    step with put64_spec b1 a2 i7 (by rw [hb1l]; omega) as ⟨b2, hb2⟩
    step as ⟨a3, ha3⟩
    refine ⟨?_, by simp [Wire.beBytes]; omega⟩
    have hw16 : Wire.beBytes 2 i2.val = [8#u8, 10#u8] := by rw [hi2v]; rfl
    have hw64 : Wire.beBytes 8 i7.val = Wire.beBytes 4 t.value.val ++ Wire.beBytes 4 t.echo.val := by
      rw [hi7, hi5v, core.convert.num.FromU64U32.from_val_eq]
      exact be_split 4 4 t.value.val t.echo.val (by norm_num; omega)
    rw [hb2, hb1, ha2, hw16, hw64,
      wr_wr' b.val at'.val (at'.val + 2) _ _ (by simp) (by simp [Wire.beBytes]; omega)]
    simp [segment.TIMESTAMPS]

theorem slice_len_set (b : Slice U8) (i : Usize) (x : U8) : (b.set i x).length = b.length := by
  simp [Slice.length, Slice.set_val_eq]

theorem put_loop_spec (a : Std.Array segment.SackBlock 4#usize) (count : Usize) (hc : count.val ≤ 4) :
    ∀ k (bytes : Slice U8) (at' block : Usize), block.val + k = count.val → at'.val + 8 * k ≤ bytes.length →
      segment.put_options_loop bytes a at' count block ⦃ p =>
        p.1.val = at'.val + 8 * k ∧ p.2.val = wr bytes.val at'.val (blocksR ((a.val.drop block.val).take k)) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro bytes at' block hb hl
    rw [segment.put_options_loop]
    have : ¬ block < count := by scalar_tac
    simp [this, blocksR, wr_nil]
  | succ k ih =>
    intro bytes at' block hb hl
    have hav : bytes.val.length = bytes.length := rfl
    rw [segment.put_options_loop]
    have : block < count := by scalar_tac
    simp only [this, ↓reduceIte]
    step as ⟨sb, hsb⟩
    step with put32_spec bytes at' sb.left (by omega) as ⟨b1, hb1⟩
    step as ⟨a4, ha4⟩
    have hb1l : b1.length = bytes.length := by
      have e := congrArg List.length hb1
      rw [wr_length _ _ _ (by simp [Wire.beBytes]; omega)] at e
      exact e
    step with put32_spec b1 a4 sb.right (by rw [hb1l]; omega) as ⟨b2, hb2⟩
    have hb2l : b2.length = bytes.length := by
      have e := congrArg List.length hb2
      have : b1.val.length = b1.length := rfl
      rw [wr_length _ _ _ (by simp [Wire.beBytes]; omega)] at e
      rw [← hb1l]; exact e
    step as ⟨a8, ha8⟩
    step as ⟨bl1, hbl1⟩
    step with ih b2 a8 bl1 (by omega) (by rw [hb2l]; omega) as ⟨p, he, hb3⟩
    refine ⟨by omega, ?_⟩
    have hbl : block.val < a.val.length := by simp; omega
    rw [hb3, hb2, hb1, ha4, ha8, hbl1]
    rw [List.drop_eq_getElem_cons hbl, List.take_succ_cons, blocksR]
    rw [wr_wr' bytes.val at'.val (at'.val + 4) _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes]; omega)]
    rw [wr_wr' bytes.val at'.val (at'.val + 8) _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes]; omega)]
    rw [hsb]

theorem put_sack_spec (b : Slice U8) (at' : Usize) (s : segment.Summary) (hs : s.sack_len.val ≤ 4)
    (h : at'.val + (sackR s).length ≤ b.length) :
    (if s.sack_len > 0#u8 then do
      let count ← lift (UScalar.cast .Usize s.sack_len)
      let bytes5 ← Slice.update b at' segment.SACK
      let i ← 8#usize * count
      let i1 ← 2#usize + i
      let i2 ← at' + 1#usize
      let i3 ← lift (UScalar.cast .U8 i1)
      let s1 ← Slice.update bytes5 i2 i3
      let at4 ← at' + 2#usize
      segment.put_options_loop s1 s.sack at4 count 0#usize
    else ok (at', b)) ⦃ p => p.1.val = at'.val + (sackR s).length ∧ p.2.val = wr b.val at'.val (sackR s) ⦄ := by
  have hav : b.val.length = b.length := rfl
  by_cases h0 : 0 < s.sack_len.val
  · have : s.sack_len > 0#u8 := by scalar_tac
    simp only [this, ↓reduceIte]
    simp only [sackR, h0, ↓reduceIte] at h ⊢
    simp at h
    step as ⟨count, hcount⟩
    have hcv : count.val = s.sack_len.val := by simp [hcount]
    step with upd b at' _ (by omega) as ⟨b1, hb1⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step with upd b1 i2 _ (by rw [hb1]; simp; omega) as ⟨b2, hb2⟩
    step as ⟨a2, ha2⟩
    have hb2l : b2.length = b.length := by rw [hb2, hb1, slice_len_set, slice_len_set]
    step with put_loop_spec s.sack count (by omega) count.val b2 a2 0#usize (by simp)
      (by rw [hb2l]; omega) as ⟨p, hp1, hp2⟩
    refine ⟨by simp; omega, ?_⟩
    rw [hp2, hb2, Slice.set_val_eq, hb1, Slice.set_val_eq, ha2, hi2, set2 _ _ _ _ (by omega),
      wr_wr' _ _ _ _ _ (by simp) (by simp; omega)]
    have hi3v : i3 = Wire.byte (2 + 8 * s.sack_len.val) := by
      apply UScalar.eq_of_val_eq
      rw [hi3, Wire.byte_val]
      simp [UScalar.cast_val_eq, hi1, hi, hcv]
    simp [hi3v, segment.SACK, hcv]
  · have : ¬ s.sack_len > 0#u8 := by scalar_tac
    simp only [this, ↓reduceIte, sackR, h0, WP.spec_ok]
    simp [wr_nil]

theorem put_options_spec (bytes : Slice U8) (s : segment.Summary) (hs : s.sack_len.val ≤ 4)
    (h : 20 + (optBytesR s).length ≤ bytes.length) :
    segment.put_options bytes s ⦃ p =>
      p.1.val = 20 + (optBytesR s).length ∧ p.2.val = wr bytes.val 20 (optBytesR s) ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  have hlen : ∀ (b : Slice U8) (w : List U8) (a : Nat), b.val = wr bytes.val a w → a + w.length ≤ bytes.length →
      b.length = bytes.length := by
    intro b w a hb ha
    have e := congrArg List.length hb
    rw [wr_length _ _ _ (by omega)] at e
    exact e
  unfold segment.put_options
  simp only [optBytesR, List.length_append] at h
  apply WP.spec_bind (put_mss_spec bytes s (by omega))
  rintro ⟨b1, a1⟩ ⟨hb1, ha1⟩
  simp only at hb1 ha1 ⊢
  apply WP.spec_bind (put_ws_spec b1 a1 s (by rw [hlen b1 _ _ hb1 (by omega)]; omega))
  rintro ⟨b2, a2⟩ ⟨hb2, ha2⟩
  simp only at hb2 ha2 ⊢
  rw [hb1, ha1, wr_wr' _ _ _ _ _ rfl (by omega)] at hb2
  rw [ha1] at ha2
  apply WP.spec_bind (put_ts_spec b2 a2 s (by rw [hlen b2 _ _ hb2 (by simp; omega)]; omega))
  rintro ⟨b3, a3⟩ ⟨hb3, ha3⟩
  simp only at hb3 ha3 ⊢
  rw [hb2, ha2, wr_wr' _ _ _ _ _ (by simp; omega) (by simp; omega)] at hb3
  rw [ha2] at ha3
  have hb3l := hlen b3 _ _ hb3 (by simp; omega)
  cases hsp : s.sack_permitted with
  | No =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    have hsr : spR s = [] := by simp [spR, hsp]
    apply WP.spec_mono (put_sack_spec b3 a3 s hs (by rw [hb3l]; simp [hsr] at h; omega))
    rintro ⟨e, b4⟩ ⟨he, hb4⟩
    simp only at he hb4 ⊢
    refine ⟨by rw [he, ha3]; simp [optBytesR, hsr]; omega, ?_⟩
    rw [hb4, hb3, ha3, wr_wr' _ _ _ _ _ (by simp [hsr]; omega) (by simp [hsr]; omega)]
    simp [optBytesR, hsr]
  | Yes =>
    simp only [bind_ok, ↓reduceIte]
    have hsr : spR s = [4#u8, 2#u8] := by simp [spR, hsp]
    simp only [hsr] at h
    step with upd b3 a3 _ (by rw [hb3l]; simp at h; omega) as ⟨c1, hc1⟩
    step as ⟨i, hi⟩
    step with upd c1 i _ (by rw [hc1, slice_len_set, hb3l]; simp at h; omega) as ⟨c2, hc2⟩
    step as ⟨a4, ha4⟩
    have hc2v : c2.val = wr bytes.val 20 (mssR s ++ wsR s ++ tsR s ++ spR s) := by
      rw [hc2, Slice.set_val_eq, hc1, Slice.set_val_eq, hi, hb3, set2 _ _ _ _ (by
        rw [wr_length _ _ _ (by simp; omega)]; simp at h ⊢; omega)]
      rw [wr_wr' _ _ _ _ _ (by simp; omega) (by simp at h ⊢; omega), hsr]
      simp [segment.SACK_PERMITTED]
    have hc2l := hlen c2 _ _ hc2v (by simp [hsr] at h ⊢; omega)
    apply WP.spec_mono (put_sack_spec c2 a4 s hs (by rw [hc2l]; simp at h; omega))
    rintro ⟨e, b4⟩ ⟨he, hb4⟩
    simp only at he hb4 ⊢
    refine ⟨by rw [he, ha4, ha3]; simp [optBytesR, hsr]; omega, ?_⟩
    rw [hb4, hc2v, ha4, ha3, wr_wr' _ _ _ _ _ (by simp [hsr]; omega) (by simp [hsr] at h ⊢; omega)]
    simp [optBytesR]

theorem options_len_spec (s : segment.Summary) (hs : s.sack_len.val ≤ 4) :
    segment.options_len s ⦃ n => n.val = (optBytesR s).length ⦄ := by
  unfold segment.options_len
  have hm : (mssR s).length = if s.mss.isSome then 4 else 0 := by
    cases h : s.mss <;> simp [mssR, h, Wire.beBytes]
  have hw : (wsR s).length = if s.window_scale.isSome then 3 else 0 := by
    cases h : s.window_scale <;> simp [wsR, h]
  have ht : (tsR s).length = if s.timestamps.isSome then 10 else 0 := by
    cases h : s.timestamps <;> simp [tsR, h, Wire.beBytes]
  have hp : (spR s).length = match s.sack_permitted with | .Yes => 2 | .No => 0 := by
    cases h : s.sack_permitted <;> simp [spR, h]
  have hk : (sackR s).length = if 0 < s.sack_len.val then 2 + 8 * s.sack_len.val else 0 := by
    unfold sackR
    split
    · simp; omega
    · simp
  simp only [optBytesR, List.length_append, hm, hw, ht, hp, hk, core.option.Option.is_some]
  cases s.mss <;> cases s.window_scale <;> cases s.timestamps <;> cases s.sack_permitted <;>
    simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, bind_ok] <;>
    step* <;> (have : ¬ 0 < s.sack_len.val := by scalar_tac) <;> simp_all

/-- What `header_len` decides. -/
def HlOut (net : segment.Network) (o : segment.Outgoing) (extra payload : Nat) : Option Usize → Prop
  | some hl => o.options.sack_len.val ≤ 4 ∧ (optBytesR o.options).length + extra ≤ 40 ∧
      hl.val = 20 + ((optBytesR o.options).length + extra + 3) / 4 * 4 ∧
      hl.val + payload ≤ TcpProtoSpec.maxSegmentLen (netOf net)
  | none => 4 < o.options.sack_len.val ∨ 40 < (optBytesR o.options).length + extra ∨
      TcpProtoSpec.maxSegmentLen (netOf net) < 20 + ((optBytesR o.options).length + extra + 3) / 4 * 4 + payload

theorem header_len_spec (net : segment.Network) (o : segment.Outgoing) (extra payload : Usize) :
    segment.header_len net o extra payload ⦃ r => HlOut net o extra.val payload.val r ⦄ := by
  unfold segment.header_len
  simp only [lift, bind_ok]
  have hcv : (UScalar.cast UScalarTy.Usize o.options.sack_len).val = o.options.sack_len.val := by simp
  by_cases h4 : 4 < o.options.sack_len.val
  · have : UScalar.cast UScalarTy.Usize o.options.sack_len > segment.SACK_MAX := by
      simp [segment.SACK_MAX]; scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, HlOut, h4, true_or]
  · have : ¬ UScalar.cast UScalarTy.Usize o.options.sack_len > segment.SACK_MAX := by
      simp [segment.SACK_MAX]; scalar_tac
    simp only [this, ↓reduceIte]
    step with options_len_spec o.options (by omega) as ⟨n, hn⟩
    by_cases h40 : 40 < n.val
    · have : n > segment.AREA_MAX := by simp [segment.AREA_MAX]; scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok, HlOut]
      right; left; omega
    · have : ¬ n > segment.AREA_MAX := by simp [segment.AREA_MAX]; scalar_tac
      simp only [this, ↓reduceIte]
      step as ⟨i1, hi1⟩
      by_cases hx : i1.val < extra.val
      · have : i1 < extra := by scalar_tac
        simp only [this, ↓reduceIte, WP.spec_ok, HlOut]
        right; left; simp [segment.AREA_MAX] at hi1; omega
      · have : ¬ i1 < extra := by scalar_tac
        simp only [this, ↓reduceIte]
        step as ⟨i2, hi2⟩
        step with core.num.Usize.div_ceil.spec as ⟨i3, hi3⟩
        have hdc : i3.val = (i2.val + 3) / 4 := by rw [hi3, Nat.ceilDiv_eq_add_pred_div]; omega
        have hi3b : i3.val ≤ 10 := by
          have : (segment.AREA_MAX).val = 40 := by simp [segment.AREA_MAX]
          omega
        step with Usize.mul_spec (x := i3) (y := 4#usize) (by simp; scalar_tac) as ⟨i4, hi4⟩
        step with Usize.add_spec (x := segment.FIXED_LEN) (y := i4) (by simp [segment.FIXED_LEN]; scalar_tac) as ⟨hl, hhl⟩
        obtain ⟨m, hm, hmv⟩ : ∃ m, segment.max_segment_len net = ok m ∧
            m.val = TcpProtoSpec.maxSegmentLen (netOf net) := by
          cases net <;> exact ⟨_, rfl, by simp [netOf, TcpProtoSpec.maxSegmentLen]⟩
        rw [hm, bind_ok]
        have hF : (segment.FIXED_LEN).val = 20 := by simp [segment.FIXED_LEN]
        have hA : (segment.AREA_MAX).val = 40 := by simp [segment.AREA_MAX]
        have hmx : 65515 ≤ m.val := by
          rw [hmv]; cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
        step as ⟨i6, hi6⟩
        by_cases hp : i6.val < payload.val
        · have : i6 < payload := by scalar_tac
          simp only [this, ↓reduceIte, WP.spec_ok, HlOut]
          right; right; omega
        · have : ¬ i6 < payload := by scalar_tac
          simp only [this, ↓reduceIte, WP.spec_ok, HlOut]
          refine ⟨by omega, by omega, by omega, by omega⟩

theorem copy_loop_spec (extra : Slice U8) (e : Usize) :
    ∀ k (bytes : Slice U8) (at' : Usize), at'.val + k = extra.length → e.val + extra.length ≤ bytes.length →
      segment.put_header_loop bytes extra e at' ⦃ b =>
        b.val = wr bytes.val (e.val + at'.val) (extra.val.drop at'.val) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro bytes at' hk hl
    rw [segment.put_header_loop]
    have : ¬ at' < Slice.len extra := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have : extra.val.drop at'.val = [] := by simp; have : extra.val.length = extra.length := rfl; omega
    rw [this, wr_nil]
  | succ k ih =>
    intro bytes at' hk hl
    have hev : extra.val.length = extra.length := rfl
    have hav : bytes.val.length = bytes.length := rfl
    rw [segment.put_header_loop]
    have : at' < Slice.len extra := by scalar_tac
    simp only [this, ↓reduceIte]
    step as ⟨x, hx⟩
    step as ⟨i2, hi2⟩
    step with upd bytes i2 x (by omega) as ⟨b1, hb1⟩
    step as ⟨a1, ha1⟩
    step with ih b1 a1 (by omega) (by rw [hb1, slice_len_set]; omega) as ⟨b2, hb2⟩
    rw [hb2, hb1, Slice.set_val_eq, hi2, ha1, set_wr _ _ _ (by omega)]
    rw [wr_wr' _ _ _ _ _ (by simp; omega) (by simp; omega)]
    rw [drop_cons_bang extra.val at'.val (by omega)]
    simp [hx, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : at'.val < extra.val.length)]

/-- The twenty octets of the fixed header `put_header` writes, checksum zero. -/
def fixedHeader (o : segment.Outgoing) (hl : Nat) : List U8 :=
  Wire.beBytes 2 o.source_port.val ++ Wire.beBytes 2 o.destination_port.val ++
    Wire.beBytes 4 o.sequence.val ++ Wire.beBytes 4 o.acknowledgment.val ++
    [Wire.byte (hl / 4 * 16), o.flags] ++ Wire.beBytes 2 o.window.val ++ [0#u8, 0#u8] ++
    Wire.beBytes 2 o.urgent.val

@[simp] theorem fixedHeader_length (o : segment.Outgoing) (hl : Nat) : (fixedHeader o hl).length = 20 := by
  simp [fixedHeader, Wire.beBytes]

theorem wr_set' (l : List U8) (a i : Nat) (w : List U8) (x : U8) (hi : i = a + w.length)
    (h : a + w.length + 1 ≤ l.length) : (wr l a w).set i x = wr l a (w ++ [x]) := by
  subst hi; exact wr_set l a w x h

theorem put_header_spec (bytes : Slice U8) (o : segment.Outgoing) (extra : Slice U8) (hl : Usize)
    (hs : o.options.sack_len.val ≤ 4)
    (hfit : 20 + (optBytesR o.options).length + extra.length ≤ hl.val)
    (hpad : hl.val < 24 + (optBytesR o.options).length + extra.length) (h64 : hl.val < 64)
    (hlb : hl.val ≤ bytes.length) :
    segment.put_header bytes o extra hl ⦃ b =>
      b.val = wr bytes.val 0 (fixedHeader o hl.val ++ optBytesR o.options ++ extra.val ++
        List.replicate (hl.val - 20 - (optBytesR o.options).length - extra.length) 0#u8) ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  have hev : extra.val.length = extra.length := rfl
  have hlen : ∀ (b : Slice U8) (z : List U8) (w : List U8) (a : Nat), z.length = bytes.length →
      b.val = wr z a w → a + w.length ≤ bytes.length → b.length = bytes.length := by
    intro b z w a hz hb ha
    have e := congrArg List.length hb
    rw [wr_length _ _ _ (by omega)] at e
    show b.val.length = _
    rw [e, hz]
  have e2 : U64.size = 18446744073709551616 := by rw [U64.size_def, U64.numBits_def]; rfl
  have hsp : o.source_port.val < 65536 := by scalar_tac
  have hdp : o.destination_port.val < 65536 := by scalar_tac
  have hsq : o.sequence.val < 4294967296 := by scalar_tac
  have hak : o.acknowledgment.val < 4294967296 := by scalar_tac
  have hfl : o.flags.val < 256 := by scalar_tac
  have hwn : o.window.val < 65536 := by scalar_tac
  have hur : o.urgent.val < 65536 := by scalar_tac
  unfold segment.put_header
  simp only [lift, bind_ok]
  -- The last word zero.
  step as ⟨i, hi⟩
  step with put32_spec bytes i 0#u32 (by omega) as ⟨b0, hb0⟩
  have hz : Wire.beBytes 4 0 = [0#u8, 0#u8, 0#u8, 0#u8] := by simp [Wire.beBytes]; rfl
  rw [hz] at hb0
  have hZl : (wr bytes.val (hl.val - 4) [0#u8, 0#u8, 0#u8, 0#u8]).length = bytes.length := by
    rw [wr_length _ _ _ (by simp; omega)]
  have hb0l : b0.length = bytes.length := hlen b0 bytes.val _ _ hav (by rw [hb0, hi]) (by simp; omega)
  have hb0v : b0.val.length = bytes.length := hb0l
  -- The ports and Sequence Number.
  step as ⟨i2, hi2, _⟩
  step as ⟨i4, hi4, _⟩
  have hi2v : i2.val = o.source_port.val * 281474976710656 := by
    rw [hi2, Nat.shiftLeft_eq, core.convert.num.FromU64U16.from_val_eq, e2,
      show (2 : Nat) ^ 48 = 281474976710656 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have hi4v : i4.val = o.destination_port.val * 4294967296 := by
    rw [hi4, Nat.shiftLeft_eq, core.convert.num.FromU64U16.from_val_eq, e2,
      show (2 : Nat) ^ 32 = 4294967296 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i5, hi5⟩
  step as ⟨i7, hi7⟩
  step with put64_spec b0 0#usize i7 (by rw [hb0l]; simp; omega) as ⟨b1, hb1⟩
  have hW0 : Wire.beBytes 8 i7.val = Wire.beBytes 2 o.source_port.val ++ Wire.beBytes 2 o.destination_port.val ++
      Wire.beBytes 4 o.sequence.val := by
    rw [hi7, hi5, hi2v, hi4v, core.convert.num.FromU64U32.from_val_eq, List.append_assoc,
      show o.source_port.val * 281474976710656 + o.destination_port.val * 4294967296 + o.sequence.val =
        o.source_port.val * 256 ^ 6 + (o.destination_port.val * 256 ^ 4 + o.sequence.val) by ring,
      ← be_split 2 4 _ _ (by norm_num; omega)]
    exact be_split 2 6 _ _ (by norm_num; omega)
  rw [hW0] at hb1
  have hb1l : b1.length = bytes.length := hlen b1 _ _ _ hZl (by rw [hb1, hb0, hi]) (by simp [Wire.beBytes]; omega)
  -- Acknowledgment Number, Data Offset, the control bits and Window.
  step as ⟨i9, hi9, _⟩
  have hi9v : i9.val = o.acknowledgment.val * 4294967296 := by
    rw [hi9, Nat.shiftLeft_eq, core.convert.num.FromU64U32.from_val_eq, e2,
      show (2 : Nat) ^ 32 = 4294967296 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i10, hi10⟩
  step as ⟨i12, hi12, _⟩
  have hi11v : (UScalar.cast UScalarTy.U64 i10).val = hl.val / 4 := by
    rw [UScalar.cast_val_eq, hi10]
    rw [show (2 : Nat) ^ UScalarTy.U64.numBits = 18446744073709551616 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have hi12v : i12.val = hl.val / 4 * 268435456 := by
    rw [hi12, hi11v, Nat.shiftLeft_eq, e2, show (2 : Nat) ^ 28 = 268435456 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i13, hi13⟩
  step as ⟨i15, hi15, _⟩
  have hi15v : i15.val = o.flags.val * 65536 := by
    rw [hi15, Nat.shiftLeft_eq, core.convert.num.FromU64U8.from_val_eq, e2,
      show (2 : Nat) ^ 16 = 65536 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i16, hi16⟩
  step as ⟨i18, hi18⟩
  step with put64_spec b1 8#usize i18 (by rw [hb1l]; simp; omega) as ⟨b2, hb2⟩
  have hW1 : Wire.beBytes 8 i18.val = Wire.beBytes 4 o.acknowledgment.val ++
      ([Wire.byte (hl.val / 4 * 16), o.flags] ++ Wire.beBytes 2 o.window.val) := by
    rw [hi18, hi16, hi13, hi9v, hi12v, hi15v, core.convert.num.FromU64U16.from_val_eq,
      show o.acknowledgment.val * 4294967296 + hl.val / 4 * 268435456 + o.flags.val * 65536 + o.window.val =
        o.acknowledgment.val * 256 ^ 4 + ((hl.val / 4 * 16) * 256 ^ 3 + (o.flags.val * 256 ^ 2 + o.window.val)) by
        ring,
      be_split 4 4 _ _ (by norm_num; omega),
      show (4 : Nat) = 1 + 3 from rfl, be_split 1 3 _ _ (by norm_num; omega),
      show (3 : Nat) = 1 + 2 from rfl, be_split 1 2 _ _ (by norm_num; omega)]
    simp [be_one_nat, Wire.byte_val_self]
  rw [hW1] at hb2
  rw [hb1, wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes]; omega)] at hb2
  have hb2l : b2.length = bytes.length := hlen b2 _ _ _ hZl (by rw [hb2, hb0, hi]) (by simp [Wire.beBytes]; omega)
  -- A zero checksum and Urgent Pointer.
  step with put32_spec b2 16#usize _ (by rw [hb2l]; simp; omega) as ⟨b3, hb3⟩
  have h00 : Wire.beBytes 2 0 = [0#u8, 0#u8] := by simp [Wire.beBytes]; rfl
  have hW2 : Wire.beBytes 4 (core.convert.num.FromU32U16.from o.urgent).val =
      [0#u8, 0#u8] ++ Wire.beBytes 2 o.urgent.val := by
    have hsp := be_split 2 2 0 o.urgent.val (by norm_num; omega)
    rw [Nat.zero_mul, Nat.zero_add, h00] at hsp
    rw [core.convert.num.FromU32U16.from_val_eq]
    exact hsp
  rw [hW2] at hb3
  rw [hb2, wr_wr' _ _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes]; omega)] at hb3
  have hH : Wire.beBytes 2 o.source_port.val ++ Wire.beBytes 2 o.destination_port.val ++
      Wire.beBytes 4 o.sequence.val ++ (Wire.beBytes 4 o.acknowledgment.val ++
      ([Wire.byte (hl.val / 4 * 16), o.flags] ++ Wire.beBytes 2 o.window.val)) ++
      ([0#u8, 0#u8] ++ Wire.beBytes 2 o.urgent.val) = fixedHeader o hl.val := by
    simp [fixedHeader]
  rw [hH] at hb3
  have hb3l : b3.length = bytes.length := hlen b3 _ _ _ hZl (by rw [hb3, hb0, hi]) (by simp; omega)
  -- The options and `extra`.
  step with put_options_spec b3 o.options hs (by rw [hb3l]; omega) as ⟨e, b4, he, hb4⟩
  have he' : e.val = 20 + (optBytesR o.options).length := he
  rw [hb3, wr_wr' _ _ _ _ _ (by simp) (by simp; omega)] at hb4
  have hb4l : b4.length = bytes.length := hlen b4 _ _ _ hZl (by rw [hb4, hb0, hi]) (by simp; omega)
  step with copy_loop_spec extra e extra.length b4 0#usize (by simp) (by rw [hb4l]; omega) as ⟨b5, hb5⟩
  rw [hb4, he, Nat.add_zero, List.drop_zero, wr_wr' _ _ _ _ _ (by simp) (by simp; omega)] at hb5
  rw [hb5, hb0, hi]
  rw [wr_pad bytes.val hl.val _ (by omega) (by simp; omega) (by simp; omega) (by omega)]
  have hc : hl.val - (fixedHeader o hl.val ++ optBytesR o.options ++ extra.val).length =
      hl.val - 20 - (optBytesR o.options).length - extra.length := by
    simp only [List.length_append, fixedHeader_length, hev]
    omega
  rw [hc]

/-- `fixed_sum` is the sum of the fixed header's words, modulo 65535. -/
theorem fixed_sum_spec (o : segment.Outgoing) (hl : Usize) (h64 : hl.val < 64) :
    segment.fixed_sum o hl ⦃ v =>
      v.val % 65535 = (Wire.words16 (fixedHeader o hl.val)).sum % 65535 ∧ v.val < 17179869184 ⦄ := by
  have m1 := words16_beBytes_mod 1 o.source_port.val
  have m2 := words16_beBytes_mod 1 o.destination_port.val
  have m3 := words16_beBytes_mod 2 o.sequence.val
  have m4 := words16_beBytes_mod 2 o.acknowledgment.val
  have m5 := words16_beBytes_mod 1 o.window.val
  have m6 := words16_beBytes_mod 1 o.urgent.val
  simp only [show 2 * 2 = 4 from rfl, show 2 * 1 = 2 from rfl, show (65536 : Nat) ^ 2 = 4294967296 from rfl,
    pow_one] at m1 m2 m3 m4 m5 m6
  have hw : (Wire.words16 (fixedHeader o hl.val)).sum = (Wire.words16 (Wire.beBytes 2 o.source_port.val)).sum +
      (Wire.words16 (Wire.beBytes 2 o.destination_port.val)).sum + (Wire.words16 (Wire.beBytes 4 o.sequence.val)).sum +
      (Wire.words16 (Wire.beBytes 4 o.acknowledgment.val)).sum + (hl.val / 4 * 16 * 256 + o.flags.val) +
      (Wire.words16 (Wire.beBytes 2 o.window.val)).sum + (Wire.words16 (Wire.beBytes 2 o.urgent.val)).sum := by
    simp only [fixedHeader]
    rw [Wire.words16_sum_append _ _ (by simp [Wire.beBytes]), Wire.words16_sum_append _ _ (by simp [Wire.beBytes]),
      Wire.words16_sum_append _ _ (by simp [Wire.beBytes]), Wire.words16_sum_append _ _ (by simp [Wire.beBytes]),
      Wire.words16_sum_append _ _ (by simp [Wire.beBytes]), Wire.words16_sum_append _ _ (by simp [Wire.beBytes]),
      Wire.words16_sum_append _ _ (by simp [Wire.beBytes])]
    simp only [Wire.words16, List.sum_cons, List.sum_nil, Wire.byte_val]
    have : hl.val / 4 * 16 % 256 = hl.val / 4 * 16 := Nat.mod_eq_of_lt (by omega)
    rw [this]
    simp
  unfold segment.fixed_sum
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨off, hoff, _⟩
  step as ⟨i4, hi4⟩
  step as ⟨i6, hi6⟩
  step as ⟨i8, hi8⟩
  step as ⟨i10, hi10, _⟩
  step as ⟨i11, hi11⟩
  step as ⟨i13, hi13⟩
  step as ⟨i15, hi15⟩
  step as ⟨v, hv⟩
  have hiv : i.val = hl.val / 4 := by simp [hi]
  have hoffv : off.val = hl.val / 4 * 16 := by
    rw [hoff, UScalar.cast_val_eq, Nat.shiftLeft_eq, hiv]
    have e1 : (2 : Nat) ^ UScalarTy.U8.numBits = 256 := rfl
    have e2 : (2 : Nat) ^ 4 = 16 := rfl
    have e3 : U8.size = 256 := by rw [U8.size_def, U8.numBits_def]; rfl
    rw [e1, e2, e3]
    omega
  have h10 : i10.val = hl.val / 4 * 16 * 256 := by
    rw [hi10, U8.cast_U64_val_eq, Nat.shiftLeft_eq, hoffv]
    have e1 : (2 : Nat) ^ 8 = 256 := rfl
    have e2 : U64.size = 18446744073709551616 := by rw [U64.size_def, U64.numBits_def]; rfl
    rw [e1, e2]
    omega
  simp only [U16.cast_U64_val_eq, U32.cast_U64_val_eq, U8.cast_U64_val_eq] at hi4 hi6 hi8 hi11 hi13 hi15 hv
  have b1 : o.source_port.val < 65536 := by scalar_tac
  have b2 : o.destination_port.val < 65536 := by scalar_tac
  have b3 : o.window.val < 65536 := by scalar_tac
  have b4 : o.urgent.val < 65536 := by scalar_tac
  have b5 : o.sequence.val < 4294967296 := by scalar_tac
  have b6 : o.acknowledgment.val < 4294967296 := by scalar_tac
  have b7 : o.flags.val < 256 := by scalar_tac
  refine ⟨?_, ?_⟩ <;> omega

/-! ## The header's checksum from the numbers it holds -/

/-- The words of `l` added, each octet weighed by where it stands in its
word: 256 for the high octet, which the first is when `hi`, and 1 for the
low one. -/
def wt : List U8 → Bool → Nat
  | [], _ => 0
  | x :: l, true => x.val * 256 + wt l false
  | x :: l, false => x.val + wt l true

theorem words16_wt : ∀ l : List U8, (Wire.words16 l).sum = wt l true
  | [] => rfl
  | [a] => by simp [Wire.words16, wt]
  | a :: b :: l => by
    simp only [Wire.words16, List.sum_cons, wt, words16_wt l]
    omega

theorem wt_append : ∀ (a b : List U8) (p : Bool),
    wt (a ++ b) p = wt a p + wt b (if a.length % 2 = 0 then p else !p)
  | [], b, p => by simp [wt]
  | x :: a, b, true => by
    have ih := wt_append a b false
    simp only [List.cons_append, wt, ih, List.length_cons]
    by_cases h : a.length % 2 = 0
    · have h' : ¬ (a.length + 1) % 2 = 0 := by omega
      simp only [h, h', ↓reduceIte, Bool.not_true]
      omega
    · have h' : (a.length + 1) % 2 = 0 := by omega
      simp only [h, h', ↓reduceIte, Bool.not_false]
      omega
  | x :: a, b, false => by
    have ih := wt_append a b true
    simp only [List.cons_append, wt, ih, List.length_cons]
    by_cases h : a.length % 2 = 0
    · have h' : ¬ (a.length + 1) % 2 = 0 := by omega
      simp only [h, h', ↓reduceIte, Bool.not_false]
      omega
    · have h' : (a.length + 1) % 2 = 0 := by omega
      simp only [h, h', ↓reduceIte, Bool.not_true]
      omega

theorem wt_even (a b : List U8) (h : a.length % 2 = 0) : wt (a ++ b) true = wt a true + wt b true := by
  rw [wt_append]; simp [h]

/-- Octets moved by one move each to the other half of its word: their
sum is multiplied by 256, which is the same modulo 65535 as the words
there, since 256 * 256 is 1 more than 65535. -/
theorem wt_swap : ∀ l : List U8,
    (256 * wt l true) % 65535 = wt l false % 65535 ∧ (256 * wt l false) % 65535 = wt l true % 65535
  | [] => by simp [wt]
  | x :: l => by
    obtain ⟨h1, h2⟩ := wt_swap l
    simp only [wt]
    constructor <;> omega

@[simp] theorem wt_zeros : ∀ (k : Nat) (p : Bool), wt (List.replicate k 0#u8) p = 0
  | 0, p => by simp [wt]
  | k + 1, true => by simp [List.replicate_succ, wt, wt_zeros k false]
  | k + 1, false => by simp [List.replicate_succ, wt, wt_zeros k true]

theorem wt_be (k n : Nat) : wt (Wire.beBytes (2 * k) n) true % 65535 = n % 65536 ^ k % 65535 := by
  rw [← words16_wt]; exact words16_beBytes_mod k n

/-- What `weigh` gives. -/
theorem weigh_spec (sum : U64) (at' : Usize) (h : sum.val < 281474976710656) :
    segment.weigh sum at' ⦃ r => r.val = if at'.val % 2 = 0 then sum.val else 256 * sum.val ⦄ := by
  unfold segment.weigh
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok]
  by_cases h2 : at'.val % 2 = 0
  · have : (at'.val % (2#usize : Usize).val == 0) = true := by simp [h2]
    simp only [this, ↓reduceIte, WP.spec_ok, h2]
  · have : (at'.val % (2#usize : Usize).val == 0) = false := by simp [h2]
    simp only [this, Bool.false_eq_true, ↓reduceIte, h2]
    step with U64.mul_spec (x := sum) (y := 256#u64) (by simp; scalar_tac) as ⟨r, hr⟩
    rw [hr]; ring

/-- Where `options_sum` stands after the option octets `P`: its sum equal,
modulo 65535, to their words', below `B`, and its place after them. -/
def SumAt (P : List U8) (sum : U64) (at' : Usize) (B : Nat) : Prop :=
  sum.val % 65535 = wt P true % 65535 ∧ at'.val = 20 + P.length ∧ sum.val < B

/-- One more option, `Q`, whose words from an even octet add up, modulo
65535, to `c`, added to the sum weighed by where it starts. -/
theorem sumAt_step {P Q : List U8} {sum : U64} {at' : Usize} {B c w : Nat} (h : SumAt P sum at' B)
    (hc : wt Q true % 65535 = c % 65535) (hw : w = if at'.val % 2 = 0 then c else 256 * c) :
    (sum.val + w) % 65535 = wt (P ++ Q) true % 65535 := by
  obtain ⟨hs, ha, -⟩ := h
  rw [wt_append]
  by_cases hp : P.length % 2 = 0
  · have hap : at'.val % 2 = 0 := by omega
    simp only [hp, ↓reduceIte] at ⊢
    simp only [hap, ↓reduceIte] at hw
    omega
  · have hap : ¬ at'.val % 2 = 0 := by omega
    simp only [hp, ↓reduceIte, Bool.not_true] at ⊢
    simp only [hap, ↓reduceIte] at hw
    have := (wt_swap Q).1
    omega

theorem sum_mss_spec (s : segment.Summary) :
    (match s.mss with
      | none => ok (0#u64, segment.FIXED_LEN)
      | some mss => do
        let i ← lift (UScalar.cast .U64 mss)
        let i1 ← segment.MSS_HEAD + i
        let sum1 ← 0#u64 + i1
        let at1 ← segment.FIXED_LEN + 4#usize
        ok (sum1, at1)) ⦃ p => SumAt (mssR s) p.1 p.2 131072 ⦄ := by
  have hF : (segment.FIXED_LEN).val = 20 := by simp [segment.FIXED_LEN]
  cases hm : s.mss with
  | none => simp [SumAt, mssR, hm, wt, hF]
  | some m =>
    simp only [segment.MSS_HEAD]
    have hm16 : m.val < 65536 := by scalar_tac
    step as ⟨i, hi⟩
    have hiv : i.val = m.val := by rw [hi]; simp
    step as ⟨i1, hi1⟩
    step as ⟨s1, hs1⟩
    step as ⟨a1, ha1⟩
    have hwt : wt (mssR s) true % 65535 = (516 + m.val) % 65535 := by
      have := wt_be 1 m.val
      simp only [Nat.mul_one, pow_one, Nat.mod_eq_of_lt hm16] at this
      simp [mssR, hm, wt]
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hwt, hs1, hi1, hiv]; simp
    · rw [ha1, hF]; simp [mssR, hm, Wire.beBytes]
    · rw [hs1, hi1, hiv]; simp; omega

theorem sum_ws_spec (s : segment.Summary) (P : List U8) (sum : U64) (at' : Usize)
    (h : SumAt P sum at' 131072) (hP : P.length ≤ 4) :
    (match s.window_scale with
      | none => ok (sum, at')
      | some shift => do
        let i ← lift (UScalar.cast .U64 shift)
        let i1 ← i * 256#u64
        let i2 ← segment.WINDOW_SCALE_HEAD + i1
        let i3 ← segment.weigh i2 at'
        let sum2 ← sum + i3
        let at2 ← at' + 3#usize
        ok (sum2, at2)) ⦃ p => SumAt (P ++ wsR s) p.1 p.2 67108864 ⦄ := by
  obtain ⟨hs, ha, hb⟩ := h
  cases hm : s.window_scale with
  | none => simp [SumAt, wsR, hm, hs, ha]; omega
  | some c =>
    simp only [segment.WINDOW_SCALE_HEAD]
    have hc : c.val < 256 := by scalar_tac
    step as ⟨i, hi⟩
    have hiv : i.val = c.val := by rw [hi]; simp
    step with U64.mul_spec (x := i) (y := 256#u64) (by simp; scalar_tac) as ⟨i1, hi1⟩
    have hi1v : i1.val = c.val * 256 := by rw [hi1, hiv]
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = 771 + 256 * c.val := by
      rw [hi2, hi1v]; simp; ring
    step with weigh_spec i2 at' (by omega) as ⟨i3, hi3⟩
    have hi3b : i3.val ≤ 256 * 66051 := by rw [hi3]; split <;> omega
    step as ⟨s2, hs2⟩
    step as ⟨a2, ha2⟩
    have hwt : wt (wsR s) true % 65535 = i2.val % 65535 := by
      simp [wsR, hm, wt, hi2v]; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hs2]; exact sumAt_step ⟨hs, ha, hb⟩ hwt hi3
    · rw [ha2]; simp [wsR, hm]; omega
    · rw [hs2]; omega

theorem sum_ts_spec (s : segment.Summary) (P : List U8) (sum : U64) (at' : Usize)
    (h : SumAt P sum at' 67108864) (hP : P.length ≤ 7) :
    (match s.timestamps with
      | none => ok (sum, at')
      | some stamps => do
        let i ← lift (UScalar.cast .U64 stamps.value)
        let i1 ← segment.TIMESTAMPS_HEAD + i
        let i2 ← lift (UScalar.cast .U64 stamps.echo)
        let i3 ← i1 + i2
        let i4 ← segment.weigh i3 at'
        let sum3 ← sum + i4
        let at3 ← at' + 10#usize
        ok (sum3, at3)) ⦃ p => SumAt (P ++ tsR s) p.1 p.2 8796093022208 ⦄ := by
  obtain ⟨hs, ha, hb⟩ := h
  cases hm : s.timestamps with
  | none => simp [SumAt, tsR, hm, hs, ha]; omega
  | some t =>
    simp only [segment.TIMESTAMPS_HEAD]
    have hv : t.value.val < 4294967296 := by scalar_tac
    have he : t.echo.val < 4294967296 := by scalar_tac
    step as ⟨i, hi⟩
    have hiv : i.val = t.value.val := by rw [hi]; simp
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = t.echo.val := by rw [hi2]; simp
    step as ⟨i3, hi3⟩
    have hi3v : i3.val = 2058 + t.value.val + t.echo.val := by
      rw [hi3, hi1, hiv, hi2v]
    step with weigh_spec i3 at' (by omega) as ⟨i4, hi4⟩
    have hi4b : i4.val ≤ 256 * 8589936648 := by rw [hi4]; split <;> omega
    step as ⟨s3, hs3⟩
    step as ⟨a3, ha3⟩
    have hwt : wt (tsR s) true % 65535 = i3.val % 65535 := by
      have h1 := wt_be 2 t.value.val
      have h2 := wt_be 2 t.echo.val
      simp only [show 2 * 2 = 4 from rfl, show (65536 : Nat) ^ 2 = 4294967296 from rfl,
        Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt he] at h1 h2
      have hsplit : wt (Wire.beBytes 4 t.value.val ++ Wire.beBytes 4 t.echo.val) true =
          wt (Wire.beBytes 4 t.value.val) true + wt (Wire.beBytes 4 t.echo.val) true :=
        wt_even _ _ (by simp [Wire.beBytes])
      simp only [tsR, hm, List.cons_append, List.nil_append, List.append_assoc]
      simp only [wt, hsplit]
      simp
      rw [hi3v]
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hs3]; exact sumAt_step ⟨hs, ha, hb⟩ hwt hi4
    · rw [ha3]; simp [tsR, hm, Wire.beBytes]; omega
    · rw [hs3]; omega

/-- The sum of the edges of SACK blocks. -/
def blkSum : List segment.SackBlock → Nat
  | [] => 0
  | b :: r => b.left.val + b.right.val + blkSum r

theorem wt_blocks : ∀ bs : List segment.SackBlock, wt (blocksR bs) true % 65535 = blkSum bs % 65535
  | [] => by simp [blocksR, blkSum, wt]
  | b :: r => by
    have ih := wt_blocks r
    have hl : b.left.val < 4294967296 := by scalar_tac
    have hr : b.right.val < 4294967296 := by scalar_tac
    have h1 := wt_be 2 b.left.val
    have h2 := wt_be 2 b.right.val
    simp only [show 2 * 2 = 4 from rfl, show (65536 : Nat) ^ 2 = 4294967296 from rfl,
      Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] at h1 h2
    simp only [blocksR, blkSum]
    rw [List.append_assoc, wt_even _ _ (by simp [Wire.beBytes]), wt_even _ _ (by simp [Wire.beBytes])]
    omega

theorem blkSum_le : ∀ bs : List segment.SackBlock, blkSum bs ≤ 8589934590 * bs.length
  | [] => by simp [blkSum]
  | b :: r => by
    have := blkSum_le r
    have hl : b.left.val < 4294967296 := by scalar_tac
    have hr : b.right.val < 4294967296 := by scalar_tac
    simp only [blkSum, List.length_cons]
    omega

theorem sack_sum_loop_spec (s : segment.Summary) (count : Usize) (hc : count.val ≤ 4) :
    ∀ k (sum block : Usize) (acc : U64), block.val + k = count.val →
      acc.val + 8589934590 * k < 1099511627776 →
      segment.sack_sum_loop s count acc block ⦃ v =>
        v.val = acc.val + blkSum ((s.sack.val.drop block.val).take k) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro sum block acc hb ha
    rw [segment.sack_sum_loop]
    have : ¬ block < count := by scalar_tac
    simp [this, blkSum]
  | succ k ih =>
    intro sum block acc hb ha
    rw [segment.sack_sum_loop]
    have : block < count := by scalar_tac
    simp only [this, ↓reduceIte]
    have hbl : block.val < s.sack.val.length := by simp; omega
    step as ⟨sb, hsb⟩
    have hl : sb.left.val < 4294967296 := by scalar_tac
    have hr : sb.right.val < 4294967296 := by scalar_tac
    step as ⟨i, hi⟩
    have hiv : i.val = sb.left.val := by rw [hi]; simp
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = sb.right.val := by rw [hi1]; simp
    step as ⟨i2, hi2⟩
    step as ⟨s1, hs1⟩
    step as ⟨b1, hb1⟩
    have hrest : blkSum ((s.sack.val.drop b1.val).take k) ≤ 8589934590 * 4 := by
      have := blkSum_le ((s.sack.val.drop b1.val).take k)
      have : ((s.sack.val.drop b1.val).take k).length ≤ 4 := by simp
      nlinarith
    step with ih sum b1 s1 (by omega) (by rw [hs1, hi2, hiv, hi1v]; omega) as ⟨v, hv⟩
    rw [hv, hs1, hi2, hiv, hi1v, hb1, List.drop_eq_getElem_cons hbl, List.take_succ_cons, blkSum, hsb]
    omega

theorem sack_sum_spec (s : segment.Summary) (count : Usize) (hc0 : 0 < count.val) (hc : count.val ≤ 4)
    (hcs : count.val = s.sack_len.val) :
    segment.sack_sum s count ⦃ v => v.val % 65535 = wt (sackR s) true % 65535 ∧ v.val < 68719476736 ⦄ := by
  unfold segment.sack_sum
  simp only [segment.SACK_HEAD]
  step as ⟨i1, hi1⟩
  step as ⟨i, hi⟩
  have hiv : i.val = count.val := by rw [hi]; simp
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have hi4v : i4.val = 1282 + 8 * count.val := by
    rw [hi4, hi1, hi3, hiv]
  step with sack_sum_loop_spec s count hc count.val count 0#usize i4 (by simp) (by rw [hi4v]; omega) as ⟨v, hv⟩
  have hbound := blkSum_le ((s.sack.val.drop 0).take count.val)
  have hlen : ((s.sack.val.drop 0).take count.val).length ≤ 4 := by simp
  refine ⟨?_, by rw [hv]; nlinarith⟩
  have hsr : sackR s = [5#u8, Wire.byte (2 + 8 * s.sack_len.val)] ++ blocksR (s.sack.val.take s.sack_len.val) := by
    simp [sackR, show 0 < s.sack_len.val by omega]
  have hw := wt_blocks (s.sack.val.take s.sack_len.val)
  rw [List.drop_zero] at hv
  rw [hsr, hv, hi4v, ← hcs]
  rw [← hcs] at hw
  simp only [List.cons_append, List.nil_append, wt, Wire.byte_val]
  rw [Nat.mod_eq_of_lt (show 2 + 8 * count.val < 256 by omega)]
  simp
  omega

theorem sum_sack_spec (s : segment.Summary) (hs : s.sack_len.val ≤ 4) (P : List U8) (sum : U64) (at' : Usize)
    (h : SumAt P sum at' 17592186044416) (hP : P.length ≤ 19) :
    (if s.sack_len > 0#u8 then do
        let count ← lift (UScalar.cast .Usize s.sack_len)
        let i ← segment.sack_sum s count
        let i1 ← segment.weigh i at'
        let sum4 ← sum + i1
        let i2 ← 8#usize * count
        let i3 ← 2#usize + i2
        let at4 ← at' + i3
        ok (sum4, at4)
      else ok (sum, at')) ⦃ p => SumAt (P ++ sackR s) p.1 p.2 70368744177664 ⦄ := by
  obtain ⟨hs0, ha0, hb0⟩ := h
  by_cases h0 : 0 < s.sack_len.val
  · have : s.sack_len > 0#u8 := by scalar_tac
    simp only [this, ↓reduceIte, lift, bind_ok]
    have hcv : (UScalar.cast UScalarTy.Usize s.sack_len).val = s.sack_len.val := by simp
    have hsum := sack_sum_spec s (UScalar.cast UScalarTy.Usize s.sack_len) (by omega) (by omega) hcv
    step with hsum as ⟨v, hv1, hv2⟩
    step with weigh_spec v at' (by omega) as ⟨i1, hi1⟩
    have hi1b : i1.val ≤ 256 * 68719476736 := by rw [hi1]; split <;> omega
    step as ⟨s4, hs4⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have hat : at'.val ≤ 39 := by omega
    step as ⟨a4, ha4⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hs4]; exact sumAt_step ⟨hs0, ha0, hb0⟩ hv1.symm hi1
    · rw [ha4, hi3, hi2, ha0]
      simp [sackR, h0, hcv]
      omega
    · rw [hs4]; omega
  · have : ¬ s.sack_len > 0#u8 := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    have hsr : sackR s = [] := by simp [sackR, h0]
    simp only [hsr, List.append_nil]
    exact ⟨hs0, ha0, by omega⟩

/-- What `options_sum` gives: where the options end, and a sum equal,
modulo 65535, to the sum of their words. -/
theorem options_sum_spec (s : segment.Summary) (hs : s.sack_len.val ≤ 4) :
    segment.options_sum s ⦃ p =>
      p.1.val % 65535 = wt (optBytesR s) true % 65535 ∧ p.2.val = 20 + (optBytesR s).length ∧
        p.1.val < 70368744177664 ⦄ := by
  unfold segment.options_sum
  have hml : (mssR s).length ≤ 4 := by unfold mssR; split <;> simp [Wire.beBytes]
  have hwl : (wsR s).length ≤ 3 := by unfold wsR; split <;> simp
  have htl : (tsR s).length ≤ 10 := by unfold tsR; split <;> simp [Wire.beBytes]
  have hpl : (spR s).length ≤ 2 := by unfold spR; split <;> simp
  apply WP.spec_bind (sum_mss_spec s)
  rintro ⟨sum, at1⟩ h1
  simp only at h1 ⊢
  apply WP.spec_bind (sum_ws_spec s _ sum at1 h1 hml)
  rintro ⟨sum1, at2⟩ h2
  simp only at h2 ⊢
  apply WP.spec_bind (sum_ts_spec s _ sum1 at2 h2 (by simp; omega))
  rintro ⟨sum2, at3⟩ h3
  simp only at h3 ⊢
  obtain ⟨hs3, ha3, hb3⟩ := h3
  have ha3' : at3.val ≤ 37 := by rw [ha3]; simp; omega
  cases hp : s.sack_permitted with
  | No =>
    have hsr : spR s = [] := by simp [spR, hp]
    have h4 : SumAt (mssR s ++ wsR s ++ tsR s ++ spR s) sum2 at3 17592186044416 :=
      ⟨by rw [hsr, List.append_nil]; exact hs3, by rw [hsr, List.append_nil]; exact ha3, by omega⟩
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact sum_sack_spec s hs _ sum2 at3 h4 (by simp; omega)
  | Yes =>
    simp only [bind_ok, ↓reduceIte]
    step with weigh_spec segment.SACK_PERMITTED_HEAD at3 (by simp [segment.SACK_PERMITTED_HEAD]) as ⟨w, hw⟩
    have hwb : w.val ≤ 256 * 1026 := by
      rw [hw]; split <;> simp [segment.SACK_PERMITTED_HEAD]
    step as ⟨s4, hs4⟩
    step as ⟨a4, ha4⟩
    have hwt : wt (spR s) true % 65535 = (segment.SACK_PERMITTED_HEAD).val % 65535 := by
      simp [spR, hp, wt, segment.SACK_PERMITTED_HEAD]
    have h4 : SumAt (mssR s ++ wsR s ++ tsR s ++ spR s) s4 a4 17592186044416 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hs4]; exact sumAt_step ⟨hs3, ha3, hb3⟩ hwt hw
      · rw [ha4, ha3]; simp [spR, hp]; omega
      · rw [hs4]; omega
    exact sum_sack_spec s hs _ s4 a4 h4 (by simp; omega)

/-- The octets `begin` writes into a header of `length` octets. -/
def hdrR (o : segment.Outgoing) (extra : List U8) (length : Nat) : List U8 :=
  fixedHeader o length ++ optBytesR o.options ++ extra ++
    List.replicate (length - 20 - (optBytesR o.options).length - extra.length) 0#u8

/-- The words of the header `put_header` writes: the fixed header's, the
options', and those of `extra` weighed by where it starts; the padding
adds nothing. -/
theorem words16_hdrR (net : segment.Network) (o : segment.Outgoing) (extra : List U8) (len hl : Nat) :
    (Wire.words16 (pseudoBytes net len ++ hdrR o extra hl)).sum =
      (Wire.words16 (pseudoBytes net len)).sum + (Wire.words16 (fixedHeader o hl)).sum +
        (wt (optBytesR o.options) true + wt extra ((optBytesR o.options).length % 2 = 0)) := by
  unfold hdrR
  rw [Wire.words16_sum_append _ _ (pseudoBytes_even _ _), List.append_assoc, List.append_assoc,
    Wire.words16_sum_append _ _ (by simp), words16_wt (optBytesR o.options ++ _),
    wt_append, wt_append, wt_zeros]
  by_cases hp : (optBytesR o.options).length % 2 = 0 <;> simp [hp] <;> omega

/-- The end of `header_sum`: the pseudo-header, the fixed header, the
options and `extra` added, then folded. -/
theorem header_total_spec (net : segment.Network) (o : segment.Outgoing) (extra : Slice U8) (hl payload : Usize)
    (ov rest : U64) (ho1 : ov.val % 65535 = wt (optBytesR o.options) true % 65535)
    (ho3 : ov.val < 70368744177664)
    (hr1 : rest.val % 65535 = wt extra.val ((optBytesR o.options).length % 2 = 0) % 65535)
    (hr2 : rest.val < 16777216) (hfit : 20 + (optBytesR o.options).length + extra.length ≤ hl.val)
    (h4 : hl.val % 4 = 0) (h64 : hl.val < 64)
    (hmax : hl.val + payload.val ≤ TcpProtoSpec.maxSegmentLen (netOf net)) :
    (do
      let i ← hl + payload
      let i1 ← segment.pseudo_sum net i
      let i2 ← segment.fixed_sum o hl
      let i3 ← i1 + i2
      let i4 ← i3 + ov
      let i5 ← i4 + rest
      fictionet_codec.checksum.Internet.of_total i5) ⦃ t =>
        Holds t (pseudoBytes net (hl.val + payload.val) ++ hdrR o extra.val hl.val) ⦄ := by
  have hmx : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
    cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
  have hxl : extra.val.length = extra.length := rfl
  step as ⟨i, hi⟩
  have hiv : i.val = hl.val + payload.val := by simp [hi]
  step with pseudo_sum_spec net i (by omega) as ⟨p, hp1, hp2, hp3, hp4⟩
  step with fixed_sum_spec o hl h64 as ⟨f, hf1, hf2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  rw [hiv] at hp1 hp3
  have hW := words16_hdrR net o extra.val (hl.val + payload.val) hl.val
  apply holds_of_total
  · rw [List.length_append]
    have := pseudoBytes_even net (hl.val + payload.val)
    simp [hdrR]
    omega
  · apply foldCarries_congr
    · rw [hW, hi5, hi4, hi3]
      omega
    · rw [hW]
      omega

/-- `header_sum` holds the pseudo-header and every octet of the header
`put_header` writes, summed from the numbers they hold. -/
theorem header_sum_spec (net : segment.Network) (o : segment.Outgoing) (extra : Slice U8) (hl payload : Usize)
    (hs : o.options.sack_len.val ≤ 4) (hfit : 20 + (optBytesR o.options).length + extra.length ≤ hl.val)
    (h4 : hl.val % 4 = 0) (h64 : hl.val < 64) (hmax : hl.val + payload.val ≤ TcpProtoSpec.maxSegmentLen (netOf net)) :
    segment.header_sum net o extra hl payload ⦃ t =>
      Holds t (pseudoBytes net (hl.val + payload.val) ++ hdrR o extra.val hl.val) ⦄ := by
  have hxl : extra.val.length = extra.length := rfl
  unfold segment.header_sum
  step with options_sum_spec o.options hs as ⟨ov, e, ho1, ho2, ho3⟩
  by_cases he : extra.length = 0
  · have hev : extra.val = [] := List.eq_nil_of_length_eq_zero (by rw [hxl]; exact he)
    simp only [core.slice.Slice.is_empty, he, decide_true, bind_ok, ↓reduceIte]
    exact header_total_spec net o extra hl payload ov 0#u64 ho1 ho3 (by simp [hev, wt]) (by simp) hfit h4 h64 hmax
  · simp only [core.slice.Slice.is_empty, he, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte]
    step with internet_spec extra as ⟨c, hc⟩
    have hnot : (~~~c).val = 65535 - c.val := by
      show (~~~c.bv).toNat = _
      rw [BitVec.toNat_not]; rfl
    have hos1 := Wire.foldCarries_lt (Wire.words16 extra.val).sum
    have hic : Wire.internetChecksum extra.val = 65535 - Wire.foldCarries (Wire.words16 extra.val).sum := rfl
    have hfrom := core.convert.num.FromU64U16.from_val_eq (~~~c)
    have hiv : (core.convert.num.FromU64U16.from (~~~c)).val = Wire.foldCarries (Wire.words16 extra.val).sum := by
      rw [hfrom, hnot, hc, hic]; omega
    simp only [lift, bind_ok]
    step with weigh_spec (core.convert.num.FromU64U16.from (~~~c)) e (by rw [hiv]; omega) as ⟨w, hw⟩
    apply header_total_spec net o extra hl payload ov w ho1 ho3 ?_ ?_ hfit h4 h64 hmax
    · have hm := foldCarries_mod65535 (Wire.words16 extra.val).sum
      rw [words16_wt] at hm
      rw [hw, hiv]
      by_cases hp : (optBytesR o.options).length % 2 = 0
      · have : e.val % 2 = 0 := by omega
        simp only [this, ↓reduceIte, hp, decide_true]
        rw [words16_wt]
        omega
      · have : ¬ e.val % 2 = 0 := by omega
        simp only [this, ↓reduceIte, hp, decide_false]
        have := (wt_swap extra.val).1
        rw [words16_wt]
        omega
    · rw [hw, hiv]; split <;> omega

/-! ## The segment as the spec encodes it -/

/-- The options a summary sends, in the order `put_options` writes them. -/
def optsOf (s : segment.Summary) : List TcpProtoSpec.TcpOption :=
  (match s.mss with | some m => [.mss (UInt16.ofNat m.val)] | none => []) ++
  (match s.window_scale with | some c => [.windowScale (UInt8.ofNat c.val)] | none => []) ++
  (match s.timestamps with
    | some t => [.timestamps (UInt32.ofNat t.value.val) (UInt32.ofNat t.echo.val)] | none => []) ++
  (match s.sack_permitted with | .Yes => [.sackPermitted] | .No => []) ++
  (if 0 < s.sack_len.val then [.sack ((s.sack.val.take s.sack_len.val).map blk)] else [])

theorem tb_append (a b : List U8) : tb (a ++ b) = tb a ++ tb b := by simp [tb]

theorem tb_be2 (n : Nat) : tb (Wire.beBytes 2 n) = [UInt8.ofNat (n / 256), UInt8.ofNat n] := by
  rw [beBytes_tb]; simp [TcpProtoSpec.beBytes, List.range_succ]

theorem tb_be4 (n : Nat) : tb (Wire.beBytes 4 n) =
    [UInt8.ofNat (n / 16777216), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256), UInt8.ofNat n] := by
  rw [beBytes_tb]; simp [TcpProtoSpec.beBytes, List.range_succ]

theorem u16_toNat (v : U16) : (UInt16.ofNat v.val).toNat = v.val := by
  have := v.hBounds; simp [UInt16.toNat_ofNat]

theorem u32_toNat (v : U32) : (UInt32.ofNat v.val).toNat = v.val := by
  have := v.hBounds; simp [UInt32.toNat_ofNat]

theorem blocksR_tb (bs : List segment.SackBlock) :
    tb (blocksR bs) = TcpProtoSpec.WireRoundTrip.sackBytes (bs.map blk) := by
  induction bs with
  | nil => rfl
  | cons b r ih =>
    simp only [blocksR, List.map_cons, TcpProtoSpec.WireRoundTrip.sackBytes, tb_append, ih, tb_be4,
      TcpProtoSpec.WireRoundTrip.be4, blk, u32_toNat]

theorem optBytes_tb (s : segment.Summary) (hs : s.sack_len.val ≤ 4) :
    tb (optBytesR s) = TcpProtoSpec.WireRoundTrip.optionBytes (optsOf s) := by
  unfold optBytesR optsOf TcpProtoSpec.WireRoundTrip.optionBytes
  simp only [List.flatMap_append, tb_append]
  congr 1
  congr 1
  congr 1
  congr 1
  · cases h : s.mss <;> simp [mssR, h, tb_append, TcpProtoSpec.WireRoundTrip.encodeOption, u16_toNat,
      TcpProtoSpec.kindMss, tb]
    exact tb_be2 _
  · cases h : s.window_scale <;> simp [wsR, h, TcpProtoSpec.WireRoundTrip.encodeOption,
      TcpProtoSpec.kindWindowScale, tb]
  · cases h : s.timestamps <;> simp [tsR, h, tb_append, TcpProtoSpec.WireRoundTrip.encodeOption,
      TcpProtoSpec.WireRoundTrip.be4, u32_toNat, TcpProtoSpec.kindTimestamps, tb]
    have h1 := tb_be4 (s.timestamps.get (by simp [h])).value.val
    have h2 := tb_be4 (s.timestamps.get (by simp [h])).echo.val
    simp only [tb, h, Option.get_some] at h1 h2
    rw [h1, h2]; rfl
  · cases h : s.sack_permitted <;> simp [spR, h, TcpProtoSpec.WireRoundTrip.encodeOption,
      TcpProtoSpec.kindSackPermitted, tb]
  · unfold sackR
    split
    · simp only [tb_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        TcpProtoSpec.WireRoundTrip.encodeOption, blocksR_tb, List.length_map]
      have : (s.sack.val.take s.sack_len.val).length = s.sack_len.val := by simp; omega
      rw [this]
      simp only [tb, List.map_cons, List.map_nil, List.cons_append, List.nil_append, TcpProtoSpec.kindSack]
      congr 2
      apply UInt8.toNat.inj
      simp [Wire.byte_val, UInt8.toNat_ofNat]
    · simp [tb]

theorem flags_roundtrip : ∀ b : Nat, b < 256 →
    TcpProtoSpec.WireRoundTrip.flagsByte (TcpProtoSpec.Flags.ofNat b) = b := by
  intro b hb
  simp only [TcpProtoSpec.WireRoundTrip.flagsByte, TcpProtoSpec.Flags.ofNat]
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.pow_zero, Nat.div_one, decide_eq_true_eq]
  have hc : ∀ (c m : Nat), c % 2 = c % 2 → (if c % 2 = 1 then m else 0) = c % 2 * m := by
    intro c m _
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h]
  rw [hc _ 128 rfl, hc _ 64 rfl, hc _ 32 rfl, hc _ 16 rfl, hc _ 8 rfl, hc _ 4 rfl, hc _ 2 rfl, hc _ 1 rfl]
  omega

/-- The spec's checksum of octets whose checksum field is zero is the
Internet checksum of the pseudo-header and the octets. -/
theorem computed_eq (net : segment.Network) (X : List U8) (h18 : 18 ≤ X.length)
    (h16 : X[16]! = 0#u8) (h17 : X[17]! = 0#u8) :
    TcpProtoSpec.computedChecksum (netOf net) (tb X) = Wire.internetChecksum (pseudoBytes net X.length ++ X) := by
  unfold TcpProtoSpec.computedChecksum TcpProtoSpec.onesComplement Wire.internetChecksum
  rw [zeroField_tb _ h18, tb_length, ← pseudoBytes_tb, ← tb_append, onesSum_tb]
  congr 1
  unfold Wire.onesSum
  rw [words16_zero_field _ _ (pseudoBytes_even _ _) h18]
  have hX : X = X.take 16 ++ [0#u8, 0#u8] ++ X.drop 18 := by
    have hd : X.drop 16 = X[16]! :: X[17]! :: X.drop 18 := by
      rw [drop_cons_bang _ 16 (by omega), drop_cons_bang _ 17 (by omega)]
    rw [h16, h17] at hd
    conv => lhs; rw [← List.take_append_drop 16 X, hd]
    simp
  have key : (Wire.words16 (pseudoBytes net X.length ++ X)).sum =
      (Wire.words16 (pseudoBytes net X.length ++ X.take 16 ++ X.drop 18)).sum := by
    have := words16_zero_field (pseudoBytes net X.length) X (pseudoBytes_even _ _) h18
    rw [← hX] at this
    exact this
  rw [key]

/-- The header the segment carries before framing. -/
def hdr0 (o : segment.Outgoing) : TcpProtoSpec.Header :=
  { srcPort := UInt16.ofNat o.source_port.val, dstPort := UInt16.ofNat o.destination_port.val,
    seq := UInt32.ofNat o.sequence.val, ack := UInt32.ofNat o.acknowledgment.val,
    dataOffset := 0, reserved := 0, flags := TcpProtoSpec.Flags.ofNat o.flags.val,
    window := UInt16.ofNat o.window.val, checksum := 0, urgent := UInt16.ofNat o.urgent.val }

theorem headerBytes_fixedHeader (o : segment.Outgoing) (hl : Nat) (h : hl < 64) (c : UInt16) :
    TcpProtoSpec.WireRoundTrip.headerBytes { hdr0 o with dataOffset := hl / 4, reserved := 0, checksum := c } =
      (tb (fixedHeader o hl)).take 16 ++ [UInt8.ofNat (c.toNat / 256), UInt8.ofNat c.toNat] ++ (tb (fixedHeader o hl)).drop 18 := by
  simp only [TcpProtoSpec.WireRoundTrip.headerBytes, hdr0, fixedHeader, tb_append, tb_be2, tb_be4, u16_toNat, u32_toNat,
    flags_roundtrip _ (u8_lt o.flags)]
  simp only [tb, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero, List.append_nil]
  have hb : UInt8.ofNat (Wire.byte (hl / 4 * 16)).val = UInt8.ofNat (hl / 4 * 16 + 0) := by
    rw [Wire.byte_val, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  rw [hb]

/-- The segment a sender gives `encode_with`: its fields, the summary's
options and then the options `xs` of `extra`, and the payload. -/
def segOf (o : segment.Outgoing) (xs : List TcpProtoSpec.TcpOption) (payload : List U8) :
    TcpProtoSpec.Segment :=
  { header := hdr0 o, options := optsOf o.options ++ xs, data := tb payload }

theorem area_eq (o : segment.Outgoing) (xs : List TcpProtoSpec.TcpOption) (extra : List U8)
    (hx : tb extra = TcpProtoSpec.WireRoundTrip.optionBytes xs) (hs : o.options.sack_len.val ≤ 4) :
    TcpProtoSpec.WireRoundTrip.optionAreaOf (optsOf o.options ++ xs) =
      tb (optBytesR o.options ++ extra ++
        List.replicate ((4 - ((optBytesR o.options).length + extra.length) % 4) % 4) 0#u8) := by
  unfold TcpProtoSpec.WireRoundTrip.optionAreaOf
  have hob : TcpProtoSpec.WireRoundTrip.optionBytes (optsOf o.options ++ xs) = tb (optBytesR o.options ++ extra) := by
    rw [tb_append, optBytes_tb _ hs, hx]
    simp [TcpProtoSpec.WireRoundTrip.optionBytes, List.flatMap_append]
  rw [hob, tb_append (optBytesR o.options ++ extra)]
  simp [tb]

theorem encode_eq (net : segment.Network) (o : segment.Outgoing) (xs : List TcpProtoSpec.TcpOption)
    (extra payload : List U8) (hx : tb extra = TcpProtoSpec.WireRoundTrip.optionBytes xs)
    (hs : o.options.sack_len.val ≤ 4) (hL : (optBytesR o.options).length + extra.length ≤ 40) (hl : Nat)
    (hhl : hl = 20 + ((optBytesR o.options).length + extra.length + 3) / 4 * 4) :
    tb (wr (fixedHeader o hl ++ optBytesR o.options ++ extra ++
        List.replicate (hl - 20 - (optBytesR o.options).length - extra.length) 0#u8) 16
        (Wire.beBytes 2 (Wire.internetChecksum (pseudoBytes net (hl + payload.length) ++
          (fixedHeader o hl ++ optBytesR o.options ++ extra ++
            List.replicate (hl - 20 - (optBytesR o.options).length - extra.length) 0#u8) ++ payload))) ++
      payload) = TcpProtoSpec.WireRoundTrip.encode (netOf net) (segOf o xs payload) := by
  have hpad : hl - 20 - (optBytesR o.options).length - extra.length =
      (4 - ((optBytesR o.options).length + extra.length) % 4) % 4 := by omega
  rw [hpad]
  generalize hR : fixedHeader o hl ++ optBytesR o.options ++ extra ++
    List.replicate ((4 - ((optBytesR o.options).length + extra.length) % 4) % 4) 0#u8 = R
  have hRl : R.length = hl := by rw [← hR]; simp; omega
  have harea := area_eq o xs extra hx hs
  have hal : (TcpProtoSpec.WireRoundTrip.optionAreaOf (optsOf o.options ++ xs)).length = hl - 20 := by
    rw [harea, tb_length]; simp; omega
  have hframe : ∀ c, TcpProtoSpec.WireRoundTrip.frame (segOf o xs payload) c =
      { hdr0 o with dataOffset := hl / 4, reserved := 0, checksum := c } := by
    intro c
    simp only [TcpProtoSpec.WireRoundTrip.frame, segOf, hal]
    congr 1
    omega
  have h0 : TcpProtoSpec.WireRoundTrip.headerBytes (TcpProtoSpec.WireRoundTrip.frame (segOf o xs payload) 0) =
      tb (fixedHeader o hl) := by
    rw [hframe, headerBytes_fixedHeader _ _ (by omega)]
    simp [fixedHeader, tb, Wire.beBytes]
  have hraw : TcpProtoSpec.WireRoundTrip.raw (segOf o xs payload) = tb (R ++ payload) := by
    unfold TcpProtoSpec.WireRoundTrip.raw
    rw [h0, ← hR]
    simp only [segOf, harea, tb_append, List.append_assoc]
  have hcs : (TcpProtoSpec.WireRoundTrip.checksumOf (netOf net) (segOf o xs payload)).toNat =
      Wire.internetChecksum (pseudoBytes net (hl + payload.length) ++ R ++ payload) := by
    unfold TcpProtoSpec.WireRoundTrip.checksumOf
    have h16 : (R ++ payload)[16]! = 0#u8 := by
      rw [← hR]; simp [List.getElem!_eq_getElem?_getD, fixedHeader, Wire.beBytes]
    have h17 : (R ++ payload)[17]! = 0#u8 := by
      rw [← hR]; simp [List.getElem!_eq_getElem?_getD, fixedHeader, Wire.beBytes]
    rw [hraw, computed_eq net _ (by simp; omega) h16 h17]
    rw [UInt16.toNat_ofNat_of_lt' (by unfold Wire.internetChecksum; simp [UInt16.size]; omega)]
    simp [hRl, List.append_assoc]
  unfold TcpProtoSpec.WireRoundTrip.encode
  rw [hframe, headerBytes_fixedHeader _ _ (by omega), hcs]
  generalize Wire.internetChecksum (pseudoBytes net (hl + payload.length) ++ R ++ payload) = X
  simp only [segOf]
  rw [harea, ← tb_be2]
  have hbl : (Wire.beBytes 2 X).length = 2 := by simp [Wire.beBytes]
  have h20l := fixedHeader_length o hl
  unfold wr
  rw [hbl, ← hR, List.append_assoc (fixedHeader o hl), List.append_assoc (fixedHeader o hl),
    List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
  simp only [tb_append, tb_take, tb_drop, List.append_assoc]

theorem take_wr_append (R Z B : List U8) (h : 16 + B.length ≤ R.length) :
    (wr (R ++ Z) 16 B).take R.length = wr R 16 B := by
  unfold wr
  have e1 : List.take 16 (R ++ Z) = List.take 16 R := List.take_append_of_le_length (by omega)
  have e2 : List.drop (16 + B.length) (R ++ Z) = List.drop (16 + B.length) R ++ Z :=
    List.drop_append_of_le_length (by omega)
  rw [e1, e2]
  simp only [← List.append_assoc]
  exact List.take_left' (by simp; omega)

theorem encode_with_spec (net : segment.Network) (o : segment.Outgoing) (extra payload : Slice U8)
    (xs : List TcpProtoSpec.TcpOption) (hx : tb extra.val = TcpProtoSpec.WireRoundTrip.optionBytes xs) :
    segment.encode_with net o extra payload ⦃ r => match r with
      | some h => HlOut net o extra.length payload.length (some (UScalar.cast UScalarTy.Usize h.len)) ∧
          tb (h.bytes.val.take h.len.val ++ payload.val) =
            TcpProtoSpec.WireRoundTrip.encode (netOf net) (segOf o xs payload.val)
      | none => HlOut net o extra.length payload.length none ⦄ := by
  unfold segment.encode_with
  step with header_len_spec net o (Slice.len extra) (Slice.len payload) as ⟨r, hr⟩
  cases r with
  | none => simpa using hr
  | some hl =>
    simp only
    obtain ⟨hs, hL, hhl, hmax⟩ := hr
    simp only [Slice.len_val] at hL hhl hmax
    have hxl : extra.val.length = extra.length := rfl
    have hpl : payload.val.length = payload.length := rfl
    have hmx : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
      cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
    step as ⟨sl, back, hsl, hback⟩
    have hsll : sl.length = 60 := by
      show sl.val.length = 60
      rw [hsl, Array.repeat_val]; simp
    step with put_header_spec sl o extra hl hs (by omega) (by omega) (by omega) (by omega) as ⟨s1, hs1⟩
    generalize hR : fixedHeader o hl.val ++ optBytesR o.options ++ extra.val ++
      List.replicate (hl.val - 20 - (optBytesR o.options).length - extra.length) 0#u8 = R at hs1
    have hRl : R.length = hl.val := by rw [← hR]; simp; omega
    have hs1l : s1.val.length = 60 := by
      have : sl.val.length = 60 := hsll
      rw [hs1, wr_length _ _ _ (by rw [hRl]; omega)]
      exact this
    have hback : ∀ t : Slice U8, t.val.length = 60 → (back t).val = t.val := by
      intro t ht; rw [hback]; exact Array.from_slice_val _ _ (by simp [ht])
    step with header_sum_spec net o extra hl (Slice.len payload) hs (by omega) (by omega) (by omega)
      (by simp; omega) as ⟨t1, ht1⟩
    step with run_spec as ⟨n3, t3, hn3, ht3⟩
    have hh3 := holds_foldl payload.val _ _ ht1
    rw [← ht3] at hh3
    step as ⟨s3, back1, hs3, hback1⟩
    step with value_holds _ _ hh3 as ⟨c, hc⟩
    have hs3l : s3.length = 60 := by
      show s3.val.length = 60
      rw [hs3, hback s1 hs1l]; exact hs1l
    step with put16_spec s3 16#usize c (by rw [hs3l]; simp) as ⟨s4, hs4⟩
    step as ⟨i5, hi5⟩
    have hi5v : i5.val = hl.val := by rw [hi5]; simp [UScalar.cast_val_eq]; omega
    have hs3v : s3.val.length = 60 := hs3l
    have hs4l : s4.val.length = 60 := by rw [hs4, wr_length _ _ _ (by simp [Wire.beBytes]; omega)]; exact hs3l
    have hb1 : (back1 s4).val = s4.val := by rw [hback1]; exact Array.from_slice_val _ _ (by simp [hs4l])
    refine ⟨⟨hs, hL, by simp [hi5v]; omega, by simp [hi5v]; omega⟩, ?_⟩
    rw [hi5v, hb1, hs4, hs3, hback s1 hs1l, hs1]
    have hwr : (wr (wr sl.val 0 R) 16 (Wire.beBytes 2 c.val)).take hl.val = wr R 16 (Wire.beBytes 2 c.val) := by
      have e0 : wr sl.val 0 R = R ++ sl.val.drop R.length := by simp [wr]
      rw [e0, ← hRl, take_wr_append _ _ _ (by simp [Wire.beBytes]; omega)]
    have hpl' : (Slice.len payload).val = payload.val.length := by simp
    rw [hwr, hc, hpl', ← hR]
    unfold hdrR
    exact encode_eq net o xs extra.val payload.val hx hs (by rw [hxl]; omega) hl.val (by rw [hxl]; omega)

theorem wr_append_left (R Z B : List U8) (h : 16 + B.length ≤ R.length) :
    wr (R ++ Z) 16 B = wr R 16 B ++ Z := by
  unfold wr
  have e1 : List.take 16 (R ++ Z) = List.take 16 R := List.take_append_of_le_length (by omega)
  have e2 : List.drop (16 + B.length) (R ++ Z) = List.drop (16 + B.length) R ++ Z :=
    List.drop_append_of_le_length (by omega)
  rw [e1, e2]
  simp

theorem hl_some_unique {net : segment.Network} {o : segment.Outgoing} {e p : Nat} {a b : Usize}
    (ha : HlOut net o e p (some a)) (hb : HlOut net o e p (some b)) : a.val = b.val := by
  simp only [HlOut] at ha hb; omega

theorem hl_none_some {net : segment.Network} {o : segment.Outgoing} {e p : Nat} {a : Usize}
    (hn : HlOut net o e p none) (ha : HlOut net o e p (some a)) : False := by
  simp only [HlOut] at hn ha; omega

theorem setSlice_zero (l s : List U8) (h : s.length ≤ l.length) : l.setSlice! 0 s = s ++ l.drop s.length := by
  simp [List.setSlice!, Nat.min_eq_left h]

theorem begin_spec (net : segment.Network) (o : segment.Outgoing) (extra header : Slice U8) (payload : Usize) :
    segment.begin net o extra header payload ⦃ p => match p.1 with
      | none => p.2 = header ∧ ¬ HlOut net o extra.length payload.val (some (Slice.len header))
      | some sum => HlOut net o extra.length payload.val (some (Slice.len header)) ∧
          p.2.val = hdrR o extra.val header.length ∧
          Holds sum (pseudoBytes net (header.length + payload.val) ++ p.2.val) ⦄ := by
  have hxl : extra.val.length = extra.length := rfl
  have hhv : header.val.length = header.length := rfl
  unfold segment.begin
  step with header_len_spec net o (Slice.len extra) payload as ⟨r, hr⟩
  simp only [Slice.len_val] at hr
  cases r with
  | none =>
    simp only [WP.spec_ok]
    exact ⟨trivial, fun h => hl_none_some hr h⟩
  | some n =>
    simp only
    by_cases hn : n.val = header.length
    · have hne : (n != Slice.len header) = false := by
        simp; apply UScalar.eq_of_val_eq; simp [hn]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hr' := hr
      obtain ⟨hs, hL, hhl, hmax⟩ := hr
      have hfit : 20 + (optBytesR o.options).length + extra.length ≤ (Slice.len header).val := by
        simp only [Slice.len_val]; omega
      have hlb : (Slice.len header).val ≤ header.length := by simp
      step with put_header_spec header o extra (Slice.len header) hs hfit (by simp only [Slice.len_val]; omega)
        (by simp only [Slice.len_val]; omega) hlb as ⟨h1, hh1⟩
      have hmx : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
        cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
      have hlv : (Slice.len header).val = header.length := by simp
      have hR : h1.val = hdrR o extra.val header.length := by
        rw [hh1]; simp only [Slice.len_val, hxl]
        have hRl : (hdrR o extra.val header.length).length = header.length := by
          simp [hdrR]; omega
        unfold hdrR at hRl ⊢
        simp only [wr, List.take_zero, List.nil_append, hRl]
        rw [List.drop_of_length_le (by omega), List.append_nil]
      have hh1l : h1.length = header.length := by
        show h1.val.length = header.val.length
        rw [hR]; simp [hdrR]; omega
      step with header_sum_spec net o extra (Slice.len header) payload hs hfit (by rw [hlv]; omega)
        (by rw [hlv]; omega) (by rw [hlv]; omega) as ⟨t, ht⟩
      have hnv : n = Slice.len header := UScalar.eq_of_val_eq (by simp [hn])
      refine ⟨hnv ▸ hr', hR, ?_⟩
      rw [hlv] at ht
      rw [hR]
      exact ht
    · have hne : (n != Slice.len header) = true := by
        simp; intro e; apply hn; rw [e]
      simp only [hne, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, fun h => hn (by have := hl_some_unique hr h; simpa using this)⟩

theorem write_spec (net : segment.Network) (o : segment.Outgoing) (extra : Slice U8) (length : Usize)
    (octets : Slice U8) (xs : List TcpProtoSpec.TcpOption)
    (hx : tb extra.val = TcpProtoSpec.WireRoundTrip.optionBytes xs) :
    segment.write net o extra length octets ⦃ r =>
      match r.1 with
      | true => HlOut net o extra.length (octets.length - length.val) (some length) ∧
          length.val ≤ octets.length ∧
          tb r.2.val = TcpProtoSpec.WireRoundTrip.encode (netOf net) (segOf o xs (octets.val.drop length.val))
      | false => r.2 = octets ∧
          ¬ (length.val ≤ octets.length ∧ HlOut net o extra.length (octets.length - length.val) (some length)) ⦄ := by
  unfold segment.write
  have hav : octets.val.length = octets.length := rfl
  have hxl : extra.val.length = extra.length := rfl
  by_cases hshort : octets.length < length.val
  · have : Slice.len octets < length := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨trivial, fun h => by omega⟩
  · have : ¬ Slice.len octets < length := by scalar_tac
    simp only [this, ↓reduceIte]
    step as ⟨pl, hpl⟩
    have hplv : pl.val = octets.length - length.val := by simp [hpl]
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := length } octets
      (by simp; omega) as ⟨s, back, hs, hsl, hback⟩
    have hslen : Slice.len s = length := UScalar.eq_of_val_eq (by simp [hsl])
    step with begin_spec net o extra s pl as ⟨r, s1, hp⟩
    cases r with
    | none =>
      simp only at hp
      obtain ⟨hs1, hn⟩ := hp
      simp only [WP.spec_ok]
      refine ⟨?_, ?_⟩
      · apply Slice.ext
        rw [hback, hs1, hs]
        simp only [List.slice, List.drop_zero, Nat.sub_zero]
        rw [setSlice_zero _ _ (by simp), List.length_take, Nat.min_eq_left (by omega), List.take_append_drop]
      · rintro ⟨-, hh⟩
        rw [hslen, hplv] at hn
        exact hn hh
    | some sum =>
      simp only at hp
      obtain ⟨hh, hs1, hsum⟩ := hp
      have hsv : s.val.length = length.val := hsl
      have hs1l : s1.val.length = length.val := by
        rw [hs1]; simp [hdrR]; simp [HlOut] at hh; omega
      have hob : (back s1).val = s1.val ++ octets.val.drop length.val := by
        rw [hback, setSlice_zero _ _ (by omega), hs1l]
      step as ⟨s2, hs2⟩
      step with run_spec as ⟨n3, t3, hn3, ht3⟩
      have hh3 := holds_foldl s2.val _ _ hsum
      rw [← ht3] at hh3
      unfold segment.seal
      step with value_holds _ _ hh3 as ⟨c, hc⟩
      have hbl : (back s1).length = octets.length := by
        show (back s1).val.length = octets.val.length
        rw [hob]; simp; omega
      have h16 : 16 + 2 ≤ (back s1).length := by rw [hbl]; simp [HlOut] at hh; omega
      step with put16_spec (back s1) 16#usize c (by simpa using h16) as ⟨o2, ho2⟩
      rw [hslen, hplv] at hh
      refine ⟨hh, by omega, ?_⟩
      obtain ⟨hsx, hL, hhl, hmax⟩ := hh
      have hs2v : s2.val = octets.val.drop length.val := by
        rw [hs2, hob, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
          List.nil_append]
      rw [ho2, hob, hc, hs2v, hs1, hsl]
      have hRl : (hdrR o extra.val length.val).length = length.val := by simp [hdrR]; omega
      rw [wr_append_left _ _ _ (by simp [Wire.beBytes]; omega), tb_append]
      have hpay : (List.drop length.val octets.val).length = octets.length - length.val := by simp
      rw [show length.val + pl.val = length.val + (List.drop length.val octets.val).length by rw [hpay, hplv],
        ← tb_append]
      unfold hdrR
      rw [hxl]
      exact encode_eq net o xs extra.val _ hx hsx (by rw [hxl]; omega) length.val (by rw [hxl]; omega)

end TcpSegmentRfc
