import FictionetLayerTcp.Groups.Tcp_single_row_idle_wake
import StorageLaws
import TcpLayer.Lemmas.Timers.Wake

/-! # `Tcp::single_row_idle_wake`, the one place TCP's proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- No reset is owed and nothing is put off when the two read together are 0. -/
private theorem owed_or_mask_zero (owed : Usize) (mask : U8)
    (hZero : (owed ||| UScalar.cast .Usize mask) = 0#usize) :
    owed = 0#usize ∧ mask = 0#u8 := by
  have maskCast : (UScalar.cast .Usize mask).val = mask.val := by
    rw [UScalar.cast_val_eq]
    have hlt : mask.val < 2 ^ UScalarTy.Usize.numBits := by
      have h8 : mask.val < 256 := by scalar_tac
      have hmin : 256 ≤ 2 ^ UScalarTy.Usize.numBits := by
        cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
      omega
    exact Nat.mod_eq_of_lt hlt
  have hVal : owed.val ||| (UScalar.cast .Usize mask).val = 0 := by
    rw [← UScalar.val_or, hZero]; rfl
  rw [Nat.or_eq_zero_iff] at hVal
  exact ⟨UScalar.eq_of_val_eq hVal.1, UScalar.eq_of_val_eq (maskCast ▸ hVal.2)⟩

/-- Why `Tcp::single_row_idle_wake` answers 0: a reset is owed, something is put off, there is more than
one place, the clock is in the upper half of its range, the place is empty, or its row owes something
or has its timer at 0. -/
def NoQuickWake {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (count : Usize) : Prop :=
  s.owed_len ≠ 0#usize ∨ s.deferred_mask ≠ 0#u8 ∨ 1 < count.val ∨ seq.FAR.val / 2 ≤ s.clock.val ∨
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows 0#usize = ok none ∨
    ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows 0#usize = ok (some row) ∧
      (row.owes = true ∨ row.incarnation.timers.wake = 0#u64)

/-- An answer of `Tcp::single_row_idle_wake` that is not 0 is the timer of the row at place 0. That row
owes nothing, no other place is there, no reset is owed, nothing is put off, and the clock is in the
lower half of its range. -/
theorem Tcp.single_row_idle_wake_timer {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {s : Tcp M Bf Rn Rw Ow} {w : U64} (run : fictionet_layer_tcp.Tcp.single_row_idle_wake mem s = ok w)
    (nonzero : w ≠ 0#u64) :
    s.owed_len = 0#usize ∧ s.deferred_mask = 0#u8 ∧ s.clock.val < seq.FAR.val / 2 ∧
      (∃ count, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count ∧
        count.val ≤ 1) ∧
      ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows 0#usize = ok (some row) ∧
        row.owes = false ∧ w = row.incarnation.timers.wake := by
  obtain ⟨half, halved, halfVal⟩ := TcpLayerTopTimersWake.far_half
  unfold fictionet_layer_tcp.Tcp.single_row_idle_wake at run
  simp only [lift, bind_ok, halved] at run
  split at run
  · rename_i none_owed
    obtain ⟨owed, mask⟩ := owed_or_mask_zero _ _ none_owed
    obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
    split at run
    · rename_i one
      split at run
      · rename_i early
        have early' : s.clock.val < half.val := early
        obtain ⟨read, present, run⟩ := Library.bind_ok_inv run
        cases read with
        | none => exact absurd (Library.ok_inj run).symm nonzero
        | some row =>
          dsimp only at run
          split at run
          · exact absurd (Library.ok_inj run).symm nonzero
          · rename_i quiet
            exact ⟨owed, mask, by omega, ⟨count, counted, by scalar_tac⟩, row, present, by simpa using quiet,
              (Library.ok_inj run).symm⟩
      · exact absurd (Library.ok_inj run).symm nonzero
    · exact absurd (Library.ok_inj run).symm nonzero
  · exact absurd (Library.ok_inj run).symm nonzero

/-- `Tcp::single_row_idle_wake` returns, and answers 0 only for a reason of `NoQuickWake`. -/
theorem Tcp.single_row_idle_wake_spec {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count) :
    ∃ w, fictionet_layer_tcp.Tcp.single_row_idle_wake mem s = ok w ∧
      (w = 0#u64 → NoQuickWake mem s count) := by
  obtain ⟨half, halved, halfVal⟩ := TcpLayerTopTimersWake.far_half
  obtain ⟨read, _, present, _⟩ := rows.1 s.rows 0#usize
  unfold fictionet_layer_tcp.Tcp.single_row_idle_wake
  simp only [lift, bind_ok, counted, halved, present]
  split
  · split
    · split
      · cases read with
        | none => exact ⟨_, rfl, fun _ => .inr (.inr (.inr (.inr (.inl present))))⟩
        | some row =>
          dsimp only
          split
          · rename_i owes
            exact ⟨_, rfl, fun _ => .inr (.inr (.inr (.inr (.inr ⟨row, present, .inl owes⟩))))⟩
          · exact ⟨_, rfl, fun zero => .inr (.inr (.inr (.inr (.inr ⟨row, present, .inr zero⟩))))⟩
      · rename_i late
        have late' : half.val ≤ s.clock.val := Nat.le_of_not_lt late
        exact ⟨_, rfl, fun _ => .inr (.inr (.inr (.inl (by omega))))⟩
    · exact ⟨_, rfl, fun _ => .inr (.inr (.inl (by scalar_tac)))⟩
  · rename_i some_owed
    refine ⟨_, rfl, fun _ => ?_⟩
    by_contra no_reason
    simp only [NoQuickWake, not_or, not_not] at no_reason
    apply some_owed
    rw [no_reason.1, no_reason.2.1]
    exact UScalar.eq_of_val_eq (by rw [UScalar.val_or, UScalar.cast_val_eq]; simp)

end TcpEffect
