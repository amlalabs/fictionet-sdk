import TcpLayer.Lemmas.Row.Sack.DupAcks
import TcpLayer.Lemmas.Row.Sack.Native.IngestSackBlocksHist

/-! # The octet a new SACK block brings

`hasUnsackedOctet` (RFC 6675 section 2) compares a block with the merged intervals of the
history. The merged intervals have gaps between them, so a block that lies in none of them has an
octet that no block of the history has. -/

open TcpProtoSpec
open TcpProtoSpec.SackRecovery (Apart)
open TcpLayerScoreboard (apart_iff)
open TcpLayerTopRowSackMerge

set_option autoImplicit false

namespace TcpLayerTopRowSackDup

theorem insertSackInterval_apart : ∀ (l : List (Nat × Nat)) (iv : Nat × Nat), iv.1 < iv.2 →
    Apart l → Apart (insertSackInterval iv l)
  | [], iv, wide, _ => (apart_iff _).mpr
      ⟨by simpa [insertSackInterval] using wide, by simp [insertSackInterval]⟩
  | h :: t, iv, wide, ordered => by
    obtain ⟨wides, gaps⟩ := (apart_iff _).mp ordered
    obtain ⟨first, gaps⟩ := List.pairwise_cons.mp gaps
    have wideH := wides h List.mem_cons_self
    have tail : Apart t :=
      (apart_iff _).mpr ⟨fun r mem => wides r (List.mem_cons_of_mem _ mem), gaps⟩
    rw [insertSackInterval]
    split
    · rename_i before
      refine (apart_iff _).mpr ⟨List.forall_mem_cons.mpr ⟨wide, wides⟩, List.pairwise_cons.mpr
        ⟨List.forall_mem_cons.mpr ⟨before, fun q mem => ?_⟩, List.pairwise_cons.mpr ⟨first, gaps⟩⟩⟩
      have := first q mem
      omega
    · split
      · obtain ⟨widesT, gapsT⟩ := (apart_iff _).mp (insertSackInterval_apart t iv wide tail)
        refine (apart_iff _).mpr ⟨List.forall_mem_cons.mpr ⟨wideH, widesT⟩,
          List.pairwise_cons.mpr ⟨fun q mem => ?_, gapsT⟩⟩
        rcases (insertSackInterval_cover q.1 t iv).mp ⟨q, mem, Nat.le_refl _, widesT q mem⟩ with
          inside | ⟨r, memR, inside⟩
        · omega
        · have := first r memR
          omega
      · exact insertSackInterval_apart t _ (by dsimp only; omega) tail

theorem mergeSackIntervals_apart {ivs : List (Nat × Nat)} (wide : ∀ iv ∈ ivs, iv.1 < iv.2) :
    Apart (mergeSackIntervals ivs) := by
  suffices ∀ (ivs acc : List (Nat × Nat)), (∀ iv ∈ ivs, iv.1 < iv.2) → Apart acc →
      Apart (ivs.foldl (fun acc iv => insertSackInterval iv acc) acc) from
    this ivs [] wide ((apart_iff _).mpr ⟨by simp, by simp⟩)
  intro ivs
  induction ivs with
  | nil => exact fun _ _ ordered => ordered
  | cons iv ivs ih =>
    exact fun acc wide ordered => ih _ (fun r mem => wide r (List.mem_cons_of_mem _ mem))
      (insertSackInterval_apart acc iv (wide iv List.mem_cons_self) ordered)

/-- Moving the base back. -/
private theorem seqOff_unbase {U U' : Nat} (v : UInt32) (h1 : U ≤ U')
    (h2 : U' - U + seqOff U' v < 4294967296) : seqOff U v = U' - U + seqOff U' v := by
  have small : v.toNat < 4294967296 := v.toBitVec.isLt
  rw [seqOff_eq] at h2 ⊢
  rw [seqOff_eq]
  omega

/-- An edge at or before `p`, but not at or before the base, is no further from the base than `p`. -/
private theorem left_off {U p : Nat} {v : UInt32} (past : U ≤ p) (near : p - U < 2147483648)
    (before : le32 v (UInt32.ofNat p) = true) (after : ¬ le32 v (UInt32.ofNat U) = true) :
    seqOff U v ≤ p - U := by
  have small : v.toNat < 4294967296 := v.toBitVec.isLt
  rw [SendStream.le32_iff, UInt32.toNat_sub, TcpLayerArrive.ofNat32] at before after
  rw [seqOff_eq]
  simp only [Nat.reducePow] at before after
  omega

/-- The converse of `hasUnsackedOctet_of_uncovered`: a block with an octet not sacked before
passes the block test, and one of its octets past the new SND.UNA is in no block of the
history. -/
theorem uncovered_of_hasUnsackedOctet {U U' M : Nat} {H : List SackBlock} {b : SackBlock}
    (hUU' : U ≤ U') (hU'M : U' ≤ M) (hspan : M - U < 2147483648)
    (right : ∀ e ∈ H, 0 < seqOff U e.right ∧ seqOff U e.right ≤ M - U)
    (narrow : ∀ e ∈ H, lt32 e.left e.right = true)
    (new : hasUnsackedOctet (UInt32.ofNat U') (UInt32.ofNat M) H b = true) :
    TcpLayerTopRowSackNative.specValid U M b = true ∧
      ∃ p, U' < p ∧ U + seqOff U b.left ≤ p ∧ p < U + seqOff U b.right ∧
        ∀ e ∈ H, ¬ (le32 e.left (UInt32.ofNat p) = true ∧ lt32 (UInt32.ofNat p) e.right = true) := by
  have max : seqOff U' (UInt32.ofNat M) = M - U' := seqOff_ofNat hU'M (by omega)
  unfold hasUnsackedOctet at new
  split at new
  case isFalse => cases new
  rename_i valid
  simp only [Bool.and_eq_true, lt32_base_iff] at valid
  obtain ⟨⟨⟨⟨above, leftNear⟩, ordered⟩, -, rightNear⟩, inside⟩ := valid
  have wide := (lt32_seqOff_iff U' _ _ leftNear rightNear).mp ordered
  have below := (le32_seqOff_iff U' _ _ rightNear (by omega)).mp inside
  have left := seqOff_unbase b.left hUU' (by omega)
  have rightEnd := seqOff_unbase b.right hUU' (by omega)
  refine ⟨?_, ?_⟩
  · unfold TcpLayerTopRowSackNative.specValid
    simp only [Bool.and_eq_true, lt32_base_iff]
    exact ⟨⟨⟨⟨by omega, by omega⟩, ordered⟩, by omega, by omega⟩, inside⟩
  rw [left, rightEnd]
  by_contra covered
  push Not at covered
  simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq] at new
  refine (one_run_of_cover (mergeSackIntervals_apart ?_) wide ?_).elim fun run found =>
    new run found.1 found.2
  · intro iv member
    obtain ⟨e, -, value⟩ := List.mem_filterMap.mp member
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at value
    obtain ⟨-, wide, rfl⟩ := value
    exact wide
  · intro q low high
    obtain ⟨e, member, before, after⟩ := covered (U' + q) (by omega) (by omega) (by omega)
    have bound := (right e member).2
    have edge := TcpLayerTopRowSackNative.lt_off_of_lt32 (U := U) e.right (by omega) (by omega)
      hspan bound after
    have moved := seqOff_rebase (U' := U') e.right hUU' (by omega)
    have start : (if le32 e.left (UInt32.ofNat U') then 0 else seqOff U' e.left) ≤ q := by
      split
      · exact Nat.zero_le _
      · rename_i late
        have := left_off (by omega) (by omega) before late
        omega
    have finish : q < seqOff U' e.right := by omega
    refine (mergeSackIntervals_cover _ q).mpr ⟨(if le32 e.left (UInt32.ofNat U') then 0 else
      seqOff U' e.left, seqOff U' e.right), List.mem_filterMap.mpr ⟨e, member, ?_⟩, start,
      finish⟩
    rw [ite_eq_left]
    · exact ite_eq_left (Nat.lt_of_le_of_lt start finish)
    · exact ⟨⟨(lt32_base_iff U' _).mpr ⟨by omega, by omega⟩, narrow e member⟩,
        (le32_seqOff_iff U' _ _ (by omega) (by omega)).mpr (by omega)⟩

end TcpLayerTopRowSackDup
