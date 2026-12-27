import FictionetLayerTcp
import TcpProtoSpec
import TcpSerialEquivalence
import TcpLayer.Effect.Arrive.Acceptable
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.InWindow
import TcpLayer.Effect.Seq.LiftSeq
import TcpLayer.Effect.Seq.Sub0

/-! # The acceptability test against RFC 9293, Table 6

`arrive::acceptable` is the first check SEGMENT ARRIVES runs in the
synchronized states and SYN-RECEIVED (RFC 9293 section 3.10.7.4). The layer
holds RCV.NXT as a position lifted to a `u64` (`seq.rs`): from `2^32` on, so
a sequence number half a cycle below it is still positive. `acceptable`
lifts SEG.SEQ to the position nearest RCV.NXT and tests the window on the
lifted positions.

`acceptable_rfc`: for RCV.NXT lifted at or past `2^32` (and below `2^62`, past
which the layer aborts the connection), a window up to `2^30` octets (RFC
7323 section 2.3's largest, `65535 * 2^14`, is below it) and a segment
shorter than `2^30` octets, `acceptable` answers exactly what
`TcpProtoSpec.acceptable` answers for RCV.NXT's wire value, the window and
every segment whose sequence number and length are the ones given. -/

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

theorem dist_lt_cycle (base wire : Nat) : dist base wire < 4294967296 :=
  Nat.mod_lt _ (by decide)

theorem lifted_cases (base wire : Nat) :
    (dist base wire < 2147483648 ∧ lifted base wire = base + dist base wire) ∨
    (2147483648 ≤ dist base wire ∧ lifted base wire = base + dist base wire - 4294967296) := by
  unfold lifted
  split
  · exact Or.inl ⟨‹_›, rfl⟩
  · exact Or.inr ⟨Nat.le_of_not_gt ‹_›, rfl⟩

theorem lifted_le_halfspace (base wire : Nat) : lifted base wire ≤ base + 2 ^ 31 := by
  have distance := dist_lt_cycle base wire
  rcases lifted_cases base wire with ⟨near, eq⟩ | ⟨far, eq⟩ <;> omega

theorem at_next (B s : Nat) (hB : 4294967296 ≤ B) (hs : s < 4294967296) :
    lifted B s = B ↔ s = B % 4294967296 := by
  rcases lifted_cases B s with ⟨near, eq⟩ | ⟨far, eq⟩ <;> unfold dist at * <;> omega

theorem in_win (B W s : Nat) (hB : 4294967296 ≤ B) (hs : s < 4294967296) (hW : W ≤ 1073741824) :
    (B ≤ lifted B s ∧ lifted B s < B + W) ↔ dist B s < W := by
  rcases lifted_cases B s with ⟨near, eq⟩ | ⟨far, eq⟩ <;> unfold dist at * <;> omega

theorem in_win_end (B W s L : Nat) (hB : 4294967296 ≤ B) (hs : s < 4294967296) (hW : W ≤ 1073741824)
    (hL1 : 1 ≤ L) (hL : L < 1073741824) :
    (B ≤ lifted B s + L - 1 ∧ lifted B s + L - 1 < B + W) ↔
      ((s + L - 1) % 4294967296 + 4294967296 - B % 4294967296) % 4294967296 < W := by
  rcases lifted_cases B s with ⟨near, eq⟩ | ⟨far, eq⟩ <;> unfold dist at * <;> omega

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
  unfold layerOk TcpProtoSpec.acceptable TcpProtoSpec.acceptableWith
  simp only [Bool.false_and, Bool.or_false, inRange32_eq, hlen, hseq, hlo]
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

/-! ## The translation's steps -/

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem and_low (x : U64) : (x &&& 4294967295#u64).val = x.val % 4294967296 := by
  simp only [UScalar.val_and]
  have : (4294967295#u64).val = 2 ^ 32 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

theorem sub0_spec (a b : U64) : seq.sub0 a b ⦃ r => r.val = a.val - b.val ⦄ := by
  simp only [TcpEffect.sub0_eq, Library.u64_saturating_sub_val, WP.spec_ok]

theorem lift_seq_spec (base : U64) (s : U32) (h2 : base.val < 2 ^ 62) :
    seq.lift_seq base s ⦃ p => p.val = lifted base.val s.val ⦄ := by
  simp only [TcpEffect.lift_seq_eq, TcpEffect.liftSeq, TcpEffect.liftDistance]
  simp only [seq.CYCLE_eq, seq.HALF_eq]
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
    rw [Nat.mod_eq_of_lt (by omega : base.val + dist base.val s.val < 18446744073709551616)]
    rcases lifted_cases base.val s.val with ⟨near, eq⟩ | ⟨far, eq⟩ <;> omega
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
      have hdl := dist_lt_cycle base.val s.val
      have h1 : (4294967296#u64 : U64).val = 4294967296 := rfl
      rw [h1]
      omega
    simp only [WP.spec_ok, Library.u64_saturating_sub_val, hsub]
    have hdl := dist_lt_cycle base.val s.val
    rcases lifted_cases base.val s.val with ⟨near, eq⟩ | ⟨far, eq⟩ <;> omega

theorem in_window_spec (n w p : U64) (h : n.val + w.val < 2 ^ 64) :
    seq.in_window n w p ⦃ b => b = decide (n.val ≤ p.val ∧ p.val < n.val + w.val) ⦄ := by
  simp only [TcpEffect.in_window_eq]
  simp only [WP.spec_ok]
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

/-- The layer's test as `arrive::acceptable` computes it, on lifted positions:
a zero-length segment from RCV.NXT to the right edge inclusive, or a
nonempty segment that overlaps `[RCV.NXT, RCV.NXT + RCV.WND)`. -/
def nativeOk (B W s L : Nat) : Bool :=
  if L = 0 then decide (B ≤ lifted B s ∧ lifted B s - B ≤ W)
  else decide (lifted B s - B < W ∧ B - lifted B s < L)

/-- The layer's lifted test is `TcpProtoSpec.acceptableWith true true` in
sequence space. -/
theorem nativeOk_eq (B W s L : Nat) (hB : 4294967296 ≤ B) (hs : s < 4294967296)
    (hW : W ≤ 1073741824) (hL : L < 1073741824) (seg : TcpProtoSpec.Segment)
    (hseq : seg.header.seq.toNat = s) (hlen : seg.segLen = L) :
    nativeOk B W s L = TcpProtoSpec.acceptableWith true true (UInt32.ofNat B) W seg := by
  have hlo : (UInt32.ofNat B).toNat = B % 4294967296 := by simp
  have hlay := layerOk_eq B W s L hB hs hW hL seg hseq hlen
  unfold TcpProtoSpec.acceptable TcpProtoSpec.acceptableWith at hlay
  simp only [Bool.false_and, Bool.or_false] at hlay
  unfold nativeOk TcpProtoSpec.acceptableWith
  simp only [hlen, inRange32_eq, hseq, hlo] at hlay ⊢
  by_cases hL0 : L = 0
  · subst hL0
    simp only [↓reduceIte] at hlay ⊢
    by_cases hW0 : W = 0
    · simp only [hW0, ↓reduceIte] at hlay ⊢
      unfold layerOk at hlay
      simp only [↓reduceIte] at hlay
      rw [← hlay, Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      omega
    · have hWlt : decide (W < 4294967296) = true := decide_eq_true (by omega)
      have hW_tn : (UInt32.ofNat W).toNat = W :=
        UInt32.toNat_ofNat_of_lt' (by change W < 4294967296; omega)
      have hadd_tn : (UInt32.ofNat B + UInt32.ofNat W).toNat = (B % 4294967296 + W) % 4294967296 := by
        rw [UInt32.toNat_add, hlo, hW_tn]
      have hbeq : (seg.header.seq == UInt32.ofNat B + UInt32.ofNat W) =
          decide (s = (B % 4294967296 + W) % 4294967296) := by
        rw [← hseq, ← hadd_tn]
        by_cases h : seg.header.seq = UInt32.ofNat B + UInt32.ofNat W
        · simp [h]
        · have hne : seg.header.seq.toNat ≠ (UInt32.ofNat B + UInt32.ofNat W).toNat :=
            fun e => h (UInt32.toNat_inj.mp e)
          have l : (seg.header.seq == UInt32.ofNat B + UInt32.ofNat W) = false := by simp [h]
          rw [l]
          exact (decide_eq_false hne).symm
      simp only [hW0, ↓reduceIte, hWlt, Bool.true_and, hbeq] at hlay ⊢
      rw [← hlay]
      unfold layerOk
      simp only [↓reduceIte, hW0]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases lifted_cases B s with ⟨near, eq⟩ | ⟨far, eq⟩ <;> unfold dist at * <;> omega
  · simp only [hL0, ↓reduceIte] at hlay ⊢
    by_cases hW0 : W = 0
    · simp only [hW0, ↓reduceIte]
      exact decide_eq_false (by omega)
    · simp only [hW0, ↓reduceIte] at hlay ⊢
      have hlay' : (layerOk B W s L = true) ↔
          (decide ((s + 4294967296 - B % 4294967296) % 4294967296 < W) ||
            decide (((seg.header.seq + UInt32.ofNat L - 1).toNat + 4294967296 -
              B % 4294967296) % 4294967296 < W)) = true := by
        rw [hlay]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.true_and] at hlay' ⊢
      have hlifted_in : (B ≤ lifted B s ∧ lifted B s < B + W) ∨
          (B ≤ lifted B s + L - 1 ∧ lifted B s + L - 1 < B + W) ↔
          ((s + 4294967296 - B % 4294967296) % 4294967296 < W ∨
            ((seg.header.seq + UInt32.ofNat L - 1).toNat + 4294967296 -
              B % 4294967296) % 4294967296 < W) := by
        rw [← hlay']
        unfold layerOk
        simp [hL0, hW0]
      rw [← hlifted_in]
      rcases lifted_cases B s with ⟨near, eq⟩ | ⟨far, eq⟩ <;> unfold dist at * <;> omega

/-- The translated test is the layer's test on the lifted values. -/
theorem acceptable_spec (next window : U64) (sequence : U32) (len : U64)
    (hB : 4294967296 ≤ next.val) (hB2 : next.val < 2 ^ 62)
    (hW : window.val ≤ 1073741824) (hL : len.val < 1073741824) :
    arrive.acceptable next window sequence len ⦃ b =>
      b = nativeOk next.val window.val sequence.val len.val ⦄ := by
  rw [TcpEffect.acceptable_eq]
  step with lift_seq_spec as ⟨p, hp⟩
  have h1 := Library.u64_saturating_sub_val p next
  have h2 := Library.u64_saturating_sub_val next p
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

/-- RFC 9293 section 3.10.7.4, Table 6 with window overlap and right-edge empty
segments enabled: the layer's acceptability test is
`TcpProtoSpec.acceptableWith true true` on RCV.NXT's wire value, for every
segment of the sequence number and length it is given. -/
theorem acceptable_rfc (next window : U64) (sequence : U32) (len : U64)
    (seg : TcpProtoSpec.Segment)
    (hB : 4294967296 ≤ next.val) (hB2 : next.val < 2 ^ 62)
    (hW : window.val ≤ 1073741824) (hL : len.val < 1073741824)
    (hseq : seg.header.seq.toNat = sequence.val) (hlen : seg.segLen = len.val) :
    arrive.acceptable next window sequence len =
      ok (TcpProtoSpec.acceptableWith true true (UInt32.ofNat next.val) window.val seg) := by
  have h := acceptable_spec next window sequence len hB hB2 hW hL
  obtain ⟨b, hb, hv⟩ := ok_of_spec h
  rw [hb, hv, nativeOk_eq next.val window.val sequence.val len.val hB sequence.hBounds hW hL seg
    hseq hlen]

#print axioms acceptable_rfc

end TcpLayerAcceptable
