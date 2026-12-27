import FictionetProtoTcp
import CodecMeaning.Checksum
import TcpProtoSpec.WireRoundTrip
import TcpSegmentRfc.Constants

/-! # The whole-segment codec, in the RFC spec's terms

What each function of `crates/protocols/tcp/src/segment.rs` computes, over its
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

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-! ## Octets as the spec reads them -/

/-- The octets of the translation as the spec's octets. -/
def tb (l : List U8) : TcpProtoSpec.Bytes := l.map fun b => UInt8.ofNat b.val

theorem u8_lt (b : U8) : b.val < 256 := by scalar_tac

@[simp] theorem toNat_ofNat_u8 (b : U8) : (UInt8.ofNat b.val).toNat = b.val := by
  have := u8_lt b
  simp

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
  simp_all [Wire.beNat]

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
  simp_all [Wire.beNat]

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
    · simp_all [u8_ne_iff]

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
  rewrite [segment.Summary.absent_eq]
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
      simp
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
  simp only [tb_cons, TcpProtoSpec.sackBlocks, Nat.add_assoc]
  simp only [TcpProtoSpec.be32At, TcpProtoSpec.be16At, TcpProtoSpec.byteAt, List.getD_cons_zero,
    List.getD_cons_succ, toNat_ofNat_u8, Nat.reduceAdd]
  refine congrArg₂ List.cons (congrArg₂ TcpProtoSpec.SackBlock.mk (congrArg _ (by ring))
    (congrArg _ (by ring))) rfl

theorem take_set_succ {α : Type} (l : List α) (n : Nat) (x : α) (h : n < l.length) :
    (l.set n x).take (n + 1) = l.take n ++ [x] := by
  rw [List.take_add_one]
  simp [h, List.take_set]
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
  · simp [d]
  · simp [List.filterMap_append, sackOf, f]

theorem rep_mss_some {s : segment.Summary} {pre} {v : UInt16} {m : U16} (h : Rep s pre)
    (hn : s.mss = some m) : Rep s (pre ++ [.mss v]) := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  refine ⟨?_, ?_, ?_, ?_, e, ?_⟩
  · simp only [List.filterMap_append, List.head?_append, ← a]; simp [hn]
  · simp [List.filterMap_append, wsOf, b]
  · simp [List.filterMap_append, tsOf, c]
  · simp [d]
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
  · simp [d]
  · simp [List.filterMap_append, sackOf, f]

theorem rep_ws_some {s : segment.Summary} {pre} {v : UInt8} {m : U8} (h : Rep s pre)
    (hn : s.window_scale = some m) : Rep s (pre ++ [.windowScale v]) := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  refine ⟨?_, ?_, ?_, ?_, e, ?_⟩
  · simp [List.filterMap_append, mssOf, a]
  · simp only [List.filterMap_append, List.head?_append, ← b]; simp [hn]
  · simp [List.filterMap_append, tsOf, c]
  · simp [d]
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
  · simp [d]
  · simp [List.filterMap_append, sackOf, f]

theorem rep_ts_some {s : segment.Summary} {pre} {v e : UInt32} {t : segment.Timestamps} (h : Rep s pre)
    (hn : s.timestamps = some t) : Rep s (pre ++ [.timestamps v e]) := by
  obtain ⟨a, b, c, d, e', f⟩ := h
  refine ⟨?_, ?_, ?_, ?_, e', ?_⟩
  · simp [List.filterMap_append, mssOf, a]
  · simp [List.filterMap_append, wsOf, b]
  · simp only [List.filterMap_append, List.head?_append, ← c]; simp [hn]
  · simp [d]
  · simp [List.filterMap_append, sackOf, f]

theorem rep_sp {s : segment.Summary} {pre} (h : Rep s pre) :
    Rep { s with sack_permitted := .Yes } (pre ++ [.sackPermitted]) := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  refine ⟨?_, ?_, ?_, ?_, e, ?_⟩
  · simp [List.filterMap_append, mssOf, a]
  · simp [List.filterMap_append, wsOf, b]
  · simp [List.filterMap_append, tsOf, c]
  · simp [isYes]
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
  · simp [d, h4]
  · simp [List.filterMap_append, sackOf, h6, f]

/-- A byte of the option data window. -/
theorem byteAt_win (l : List U8) (a n i : Nat) (hi : i < n) (hl : a + n ≤ l.length) :
    TcpProtoSpec.byteAt (tb ((l.drop a).take n)) i = l[a + i]!.val := by
  rw [byteAt_tb _ _ (by simp; omega)]
  simp [List.getElem!_eq_getElem?_getD, hi, List.getElem?_drop]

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
      simp (config := {decide := true}) [TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule] at hw
      omega
    subst h4
    simp (config := {decide := true}) only [TcpProtoSpec.decodeOption, ↓reduceIte]
    cases hm : s.mss with
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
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
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        WP.spec_ok]
      exact ⟨rep_mss_some hr hm, hmono _ hi⟩
  · -- Window Scale
    have h3 : len = 3 := by
      simp (config := {decide := true}) [TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule] at hw
      omega
    subst h3
    simp (config := {decide := true}) only [TcpProtoSpec.decodeOption, ↓reduceIte]
    cases hm : s.window_scale with
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      step
      refine ⟨rep_ws_none hr hm ?_, hmono _ hi⟩
      have hp : p + 2 < area.val.length := by omega
      simp [tb, List.getD_eq_getElem?_getD, hp, i_post, hat2]
    | some m =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        WP.spec_ok]
      exact ⟨rep_ws_some hr hm, hmono _ hi⟩
  · -- Timestamps
    have h10 : len = 10 := by
      simp (config := {decide := true}) [TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule] at hw
      omega
    subst h10
    simp (config := {decide := true}) only [TcpProtoSpec.decodeOption, ↓reduceIte]
    cases hm : s.timestamps with
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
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
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        WP.spec_ok]
      exact ⟨rep_ts_some hr hm, hmono _ hi⟩
  · -- SACK-Permitted
    simp (config := {decide := true}) only [TcpProtoSpec.decodeOption, ↓reduceIte,
      WP.spec_ok]
    exact ⟨rep_sp hr, hmono _ hi⟩
  · -- SACK
    have hs : 10 ≤ len ∧ (len - 2) % 8 = 0 := by
      simp (config := {decide := true}) [TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule] at hw
      omega
    simp (config := {decide := true}) only [TcpProtoSpec.decodeOption, ↓reduceIte]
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


end TcpSegmentRfc
