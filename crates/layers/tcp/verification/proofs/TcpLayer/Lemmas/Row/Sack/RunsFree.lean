import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Row.Sack.SackedRuns

/-! # Text off the scoreboard is off the runs the text counts (`RunsAre.free`) -/

open TcpProtoSpec
open TcpProtoSpec.SackRecovery (Apart Board sacked)
open TcpLayerTopDataProcPos (inRange32_iff_nat ofNat32_add_eq le32_ofNat_false)

set_option autoImplicit false

namespace TcpLayerTopRowSack

/-- Text on no octet of the scoreboard is on no octet of the runs the text counts. -/
theorem RunsAre.free {U M : Nat} (span : M - U < 2147483648) {runs : List SackBlock} {board : Board}
    (are : RunsAre runs board) (apart : Apart board) (inside : ∀ q ∈ board, U ≤ q.1 ∧ q.2 ≤ M)
    {start text : Nat} (at_ : U ≤ start ∧ start + text ≤ M)
    (free : ∀ s, start ≤ s → s < start + text → sacked board s = false) :
    ∀ run ∈ runs, ∀ y, inRange32 (UInt32.ofNat start) text y = true → (le32 run.left y && lt32 y run.right) = false := by
  obtain ⟨order, perm, rfl⟩ := are
  intro run counted y within
  obtain ⟨q, listed, rfl⟩ := List.mem_map.mp counted
  have member := perm.mem_iff.mp listed
  have ends := inside q member
  have lt := (Separate.of_apart apart).holds q member
  obtain ⟨offset, small, rfl⟩ : ∃ offset < text, y = UInt32.ofNat (start + offset) := by
    refine ⟨_, (inRange32_iff_nat _ _ _).mp within, ?_⟩
    rw [← ofNat32_add_eq, UInt32.ofNat_toNat, UInt32.add_comm, UInt32.sub_add_cancel]
  refine Bool.eq_false_iff.mpr fun held => ?_
  obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp held
  refine List.any_eq_false.mp (free (start + offset) (by omega) (by omega)) q member ?_
  have := Nat.not_lt.mp fun before =>
    Bool.false_ne_true ((le32_ofNat_false before (by omega)).symm.trans left)
  have := of_decide_eq_true ((lt32_window span (by omega) ⟨by omega, ends.2⟩).symm.trans right)
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

end TcpLayerTopRowSack
