import FictionetLayerTcp
import TcpProtoSpec
import TcpSerialEquivalence

/-! # The acceptability test against RFC 9293, Table 6

`arrive::acceptable` is the first check SEGMENT ARRIVES runs in the
synchronized states and SYN-RECEIVED (RFC 9293 section 3.10.7.4). The layer
holds RCV.NXT as a position lifted to a `u64` (`seq.rs`): from `2^32` on, so
a sequence number half a cycle below it is still positive. `acceptable`
lifts SEG.SEQ to the position nearest RCV.NXT and tests the window on the
lifted positions.

The layer's test accepts every segment Table 6 accepts, and two kinds more
(`beyondTable6`): a zero-length segment at the right window edge,
RCV.NXT + RCV.WND, and a nonempty segment that starts before RCV.NXT and
ends at or past the right edge, so it covers the whole window.

`acceptable_rfc`: for RCV.NXT lifted at or past `2^32` (and below `2^62`, past
which the layer aborts the connection), a window up to `2^30` octets (RFC
7323 section 2.3's largest, `65535 * 2^14`, is below it) and a segment
shorter than `2^30` octets, `acceptable` answers `TcpProtoSpec.acceptable`
for RCV.NXT's wire value, the window and every segment whose sequence number
and length are the ones given, or `beyondTable6`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerAcceptable

/-! ## Sequence space in `rfc/tcp` -/

theorem inRange32_def (lo : UInt32) (n : Nat) (x : UInt32) : TcpProtoSpec.inRange32 lo n x =
      (SerialArithmetic.distance SerialArithmetic.tcpBits lo.toNat x.toNat).any (· < n) := rfl

theorem any_some_lt (v n : Nat) : (some v).any (· < n) = decide (v < n) := by
  simp only [Option.any_some]

theorem modTcp : SerialArithmetic.modulus SerialArithmetic.tcpBits = 4294967296 := by
  simp [SerialArithmetic.modulus, SerialArithmetic.tcpBits]

theorem valid32 (x : UInt32) : SerialArithmetic.Valid SerialArithmetic.tcpBits x.toNat :=
  ⟨by simp [SerialArithmetic.tcpBits], by rw [modTcp]; exact x.toNat_lt⟩

theorem distance32 (lo x : UInt32) :
    SerialArithmetic.distance SerialArithmetic.tcpBits lo.toNat x.toNat =
      some ((x.toNat + 4294967296 - lo.toNat) % 4294967296) := by
  unfold SerialArithmetic.distance
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨valid32 lo, valid32 x⟩), modTcp]

theorem inRange32_eq (lo : UInt32) (n : Nat) (x : UInt32) :
    TcpProtoSpec.inRange32 lo n x = decide ((x.toNat + 4294967296 - lo.toNat) % 4294967296 < n) := by
  rw [inRange32_def, distance32, any_some_lt]

/-! ## Lifted positions -/

/-- The forward distance from the low 32 bits of `B` to `s`. -/
def dist (B s : Nat) : Nat := (s + 4294967296 - B % 4294967296) % 4294967296

/-- The position of `s` nearest `B`, half a cycle away counting as below. -/
def lifted (B s : Nat) : Nat :=
  if dist B s < 2147483648 then B + dist B s else B + dist B s - 4294967296

theorem at_next (B s : Nat) (hB : 4294967296 ≤ B) (hs : s < 4294967296) :
    lifted B s = B ↔ s = B % 4294967296 := by
  unfold lifted dist; split <;> omega

theorem in_win (B W s : Nat) (hB : 4294967296 ≤ B) (hs : s < 4294967296) (hW : W ≤ 1073741824) :
    (B ≤ lifted B s ∧ lifted B s < B + W) ↔ dist B s < W := by
  unfold lifted; unfold dist at *; split <;> omega

theorem in_win_end (B W s L : Nat) (hB : 4294967296 ≤ B) (hs : s < 4294967296) (hW : W ≤ 1073741824)
    (hL1 : 1 ≤ L) (hL : L < 1073741824) :
    (B ≤ lifted B s + L - 1 ∧ lifted B s + L - 1 < B + W) ↔
      ((s + L - 1) % 4294967296 + 4294967296 - B % 4294967296) % 4294967296 < W := by
  unfold lifted; unfold dist at *; split <;> omega

/-- The layer's test on lifted positions. -/
def layerOk (B W s L : Nat) : Bool :=
  if L = 0 then
    if W = 0 then decide (lifted B s = B) else decide (B ≤ lifted B s ∧ lifted B s < B + W)
  else
    if W = 0 then false
    else
      decide (B ≤ lifted B s ∧ lifted B s < B + W) ||
        decide (B ≤ lifted B s + L - 1 ∧ lifted B s + L - 1 < B + W)

theorem seq_end (q : UInt32) (L : Nat) (hL : 0 < L) (hL' : L < 4294967296) :
    (q + UInt32.ofNat L - 1).toNat = (q.toNat + L - 1) % 4294967296 := by
  have hq : q.toNat < 4294967296 := q.toNat_lt
  have hd : (UInt32.ofNat L).toNat = L := UInt32.toNat_ofNat_of_lt' (by simpa using hL')
  rw [UInt32.toNat_sub, UInt32.toNat_add, hd]
  simp only [UInt32.toNat_one, Nat.reducePow, Nat.reduceMod]
  omega

/-- The layer's lifted test is Table 6 in sequence space. -/
theorem layerOk_eq (B W s L : Nat) (hB : 4294967296 ≤ B) (hs : s < 4294967296)
    (hW : W ≤ 1073741824) (hL : L < 1073741824) (seg : TcpProtoSpec.Segment)
    (hseq : seg.header.seq.toNat = s) (hlen : seg.segLen = L) :
    layerOk B W s L = TcpProtoSpec.acceptable (UInt32.ofNat B) W seg := by
  have hlo : (UInt32.ofNat B).toNat = B % 4294967296 := by simp
  unfold layerOk TcpProtoSpec.acceptable
  simp only [inRange32_eq, hlen, hseq, hlo]
  by_cases hL0 : L = 0
  · subst hL0
    have heq : (seg.header.seq == UInt32.ofNat B) = decide (s = B % 4294967296) := by
      rw [← hseq, ← hlo]
      by_cases h : seg.header.seq = UInt32.ofNat B
      · simp [h]
      · have hne : seg.header.seq.toNat ≠ (UInt32.ofNat B).toNat :=
          fun e => h (UInt32.toNat_inj.mp e)
        have l : (seg.header.seq == UInt32.ofNat B) = false := by simp [h]
        rw [l]
        exact (decide_eq_false hne).symm
    simp only [↓reduceIte, heq]
    by_cases hW0 : W = 0
    · simp only [hW0, ↓reduceIte, decide_eq_decide]; exact at_next B s hB hs
    · simp only [hW0, ↓reduceIte, decide_eq_decide]; exact in_win B W s hB hs hW
  · rw [seq_end _ _ (by omega) (by omega), hseq]
    simp only [hL0, ↓reduceIte]
    by_cases hW0 : W = 0
    · simp [hW0]
    · have h1 := in_win B W s hB hs hW
      have h2 := in_win_end B W s L hB hs hW (by omega) hL
      simp only [hW0, ↓reduceIte]
      unfold dist at h1
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq]
      rw [h1, h2]

/-- The segments the layer accepts that Table 6 does not: a zero-length
segment at the right window edge, and a nonempty one that starts before
RCV.NXT and ends at or past the right edge. -/
def beyondTable6 (B W s L : Nat) : Bool :=
  decide (L = 0 ∧ W ≠ 0 ∧ lifted B s = B + W) ||
    decide (L ≠ 0 ∧ W ≠ 0 ∧ lifted B s < B ∧ B + W ≤ lifted B s + L - 1)

/-- The layer's test as `arrive::acceptable` computes it, on lifted positions:
a zero-length segment from RCV.NXT to the right edge inclusive, a nonempty
one that overlaps the window. -/
def nativeOk (B W s L : Nat) : Bool :=
  if L = 0 then decide (B ≤ lifted B s ∧ lifted B s - B ≤ W)
  else decide (lifted B s - B < W ∧ B - lifted B s < L)

/-- The layer's test is Table 6's, on lifted positions, or `beyondTable6`. -/
theorem nativeOk_eq (B W s L : Nat) :
    nativeOk B W s L = (layerOk B W s L || beyondTable6 B W s L) := by
  unfold nativeOk layerOk beyondTable6
  generalize lifted B s = x
  rw [Bool.eq_iff_iff]
  by_cases hL : L = 0 <;> by_cases hW : W = 0 <;>
    simp only [hL, hW, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, true_and, ne_eq,
      not_true_eq_false, false_and, or_false, false_or, not_false_eq_true, Bool.false_eq_true,
      and_false] <;>
    constructor <;> intro h <;> first | exact h.elim | omega

/-! ## The translation's steps -/

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem and_low (x : U64) : (x &&& 4294967295#u64).val = x.val % 4294967296 := by
  simp only [UScalar.val_and]
  have : (4294967295#u64).val = 2 ^ 32 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

theorem sub0_spec (a b : U64) : seq.sub0 a b ⦃ r => r.val = a.val - b.val ⦄ := by
  simp only [seq.sub0, core.num.U64.saturating_sub, UScalar.saturating_sub, WP.spec_ok]
  have ha := a.hBounds
  simp only [UScalar.val, BitVec.toNat_ofNat] at *
  simp only [UScalarTy.numBits] at *
  omega

theorem sat_val (a b : U64) : (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  have h := sub0_spec a b
  simp only [seq.sub0, WP.spec_ok] at h
  exact h

theorem lift_seq_spec (base : U64) (s : U32) (h2 : base.val < 2 ^ 62) :
    seq.lift_seq base s ⦃ p => p.val = lifted base.val s.val ⦄ := by
  unfold seq.lift_seq
  simp only [seq.CYCLE, seq.HALF, lift, bind_ok]
  have hs : s.val < 4294967296 := by scalar_tac
  have h32 : UScalar.size UScalarTy.U32 = 4294967296 := by
    rw [UScalar.size_def, UScalarTy.U32_numBits_eq]; rfl
  have h64 : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
    rw [UScalar.size_def, UScalarTy.U64_numBits_eq]; rfl
  have hcast32 : (UScalar.cast UScalarTy.U32 base).val = base.val % 4294967296 := by
    rw [UScalar.cast_val_eq]; rfl
  have hd : (UScalar.cast UScalarTy.U64
      (core.num.U32.wrapping_sub s (UScalar.cast UScalarTy.U32 base))).val = dist base.val s.val := by
    rw [UScalar.cast_val_eq, core.num.U32.wrapping_sub_val_eq, h32, hcast32]
    have hlt : (s.val + (4294967296 - base.val % 4294967296)) % 4294967296 < 2 ^ UScalarTy.U64.numBits := by
      simp only [UScalarTy.U64_numBits_eq]; omega
    rw [Nat.mod_eq_of_lt hlt]
    unfold dist
    omega
  split
  · rename_i hlt
    simp only [WP.spec_ok, core.num.U64.wrapping_add_val_eq, h64, hd]
    have hlt' : dist base.val s.val < 2147483648 := by
      have : (UScalar.cast UScalarTy.U64
          (core.num.U32.wrapping_sub s (UScalar.cast UScalarTy.U32 base))).val < 2147483648 := by
        scalar_tac
      omega
    unfold lifted
    simp only [hlt', ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)
  · rename_i hlt
    have hge : 2147483648 ≤ dist base.val s.val := by
      have : ¬ (UScalar.cast UScalarTy.U64
          (core.num.U32.wrapping_sub s (UScalar.cast UScalarTy.U32 base))).val < 2147483648 := by
        scalar_tac
      omega
    have hsub : (core.num.U64.wrapping_sub 4294967296#u64
        (UScalar.cast UScalarTy.U64
          (core.num.U32.wrapping_sub s (UScalar.cast UScalarTy.U32 base)))).val =
        4294967296 - dist base.val s.val := by
      rw [core.num.U64.wrapping_sub_val_eq, h64, hd]
      have hdl : dist base.val s.val < 4294967296 := by unfold dist; omega
      have h1 : (4294967296#u64 : U64).val = 4294967296 := rfl
      rw [h1]
      omega
    step with sub0_spec as ⟨r, hr⟩
    rw [hr, hsub]
    unfold lifted
    have hnot : ¬ dist base.val s.val < 2147483648 := by omega
    simp only [hnot, ↓reduceIte]
    have hdl : dist base.val s.val < 4294967296 := by unfold dist; omega
    omega

theorem in_window_spec (n w p : U64) (h : n.val + w.val < 2 ^ 64) :
    seq.in_window n w p ⦃ b => b = decide (n.val ≤ p.val ∧ p.val < n.val + w.val) ⦄ := by
  unfold seq.in_window
  simp only [lift, bind_ok, WP.spec_ok]
  have h64 : UScalar.size UScalarTy.U64 = 2 ^ 64 := by
    rw [UScalar.size_def, UScalarTy.U64_numBits_eq]
  have hadd : (core.num.U64.wrapping_add n w).val = n.val + w.val := by
    rw [core.num.U64.wrapping_add_val_eq, h64, Nat.mod_eq_of_lt h]
  by_cases h1 : n ≤ p
  · by_cases h2 : p < core.num.U64.wrapping_add n w
    · have hp1 : n.val ≤ p.val := by scalar_tac
      have hp2 : p.val < n.val + w.val := by
        have : p.val < (core.num.U64.wrapping_add n w).val := by scalar_tac
        omega
      simp [h1, h2, hp1, hp2]
    · have hp2 : ¬ p.val < n.val + w.val := by
        have : ¬ p.val < (core.num.U64.wrapping_add n w).val := by scalar_tac
        omega
      simp [h1, h2, hp2]
  · have hp1 : ¬ n.val ≤ p.val := by scalar_tac
    simp [h1, hp1]

/-- The translated test is the layer's test on the lifted values. -/
theorem acceptable_spec (next window : U64) (sequence : U32) (len : U64)
    (hB : 4294967296 ≤ next.val) (hB2 : next.val < 2 ^ 62)
    (hW : window.val ≤ 1073741824) (hL : len.val < 1073741824) :
    arrive.acceptable next window sequence len ⦃ b =>
      b = nativeOk next.val window.val sequence.val len.val ⦄ := by
  unfold arrive.acceptable
  step with lift_seq_spec as ⟨p, hp⟩
  have h1 := sat_val p next
  have h2 := sat_val next p
  simp only [lift, bind_ok]
  unfold nativeOk
  split
  · rename_i h0
    have hl0 : len.val = 0 := by scalar_tac
    simp only [WP.spec_ok, hl0, ↓reduceIte, ← hp]
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨a, b⟩; refine ⟨?_, ?_⟩ <;> scalar_tac
    · rintro ⟨a, b⟩; refine ⟨?_, ?_⟩ <;> scalar_tac
  · rename_i h0
    have hl0 : len.val ≠ 0 := by intro e; exact h0 (by scalar_tac)
    simp only [WP.spec_ok, hl0, ↓reduceIte, ← hp]
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨a, b⟩; refine ⟨?_, ?_⟩ <;> scalar_tac
    · rintro ⟨a, b⟩; refine ⟨?_, ?_⟩ <;> scalar_tac

/-! ## The top theorem -/

/-- RFC 9293 section 3.10.7.4, Table 6: the layer's acceptability test is
`TcpProtoSpec.acceptable` on RCV.NXT's wire value, for every segment of the
sequence number and length it is given, or `beyondTable6`. -/
theorem acceptable_rfc (next window : U64) (sequence : U32) (len : U64)
    (seg : TcpProtoSpec.Segment)
    (hB : 4294967296 ≤ next.val) (hB2 : next.val < 2 ^ 62)
    (hW : window.val ≤ 1073741824) (hL : len.val < 1073741824)
    (hseq : seg.header.seq.toNat = sequence.val) (hlen : seg.segLen = len.val) :
    arrive.acceptable next window sequence len =
      ok (TcpProtoSpec.acceptable (UInt32.ofNat next.val) window.val seg ||
        beyondTable6 next.val window.val sequence.val len.val) := by
  have h := acceptable_spec next window sequence len hB hB2 hW hL
  obtain ⟨b, hb, hv⟩ := ok_of_spec h
  rw [hb, hv, nativeOk_eq, layerOk_eq next.val window.val sequence.val len.val hB sequence.hBounds hW hL
    seg hseq hlen]

/-- The layer accepts every segment Table 6 accepts. -/
theorem acceptable_of_rfc (next window : U64) (sequence : U32) (len : U64)
    (seg : TcpProtoSpec.Segment)
    (hB : 4294967296 ≤ next.val) (hB2 : next.val < 2 ^ 62)
    (hW : window.val ≤ 1073741824) (hL : len.val < 1073741824)
    (hseq : seg.header.seq.toNat = sequence.val) (hlen : seg.segLen = len.val)
    (h : TcpProtoSpec.acceptable (UInt32.ofNat next.val) window.val seg = true) :
    arrive.acceptable next window sequence len = ok true := by
  rw [acceptable_rfc next window sequence len seg hB hB2 hW hL hseq hlen, h, Bool.true_or]

#print axioms acceptable_rfc

end TcpLayerAcceptable
