import FictionetLayerTcp.Groups.Tcp_single_row_idle_wake
import StorageLaws
import TcpLayer.Lemmas.Timers.Wake

/-! # `Tcp::single_row_idle_wake`, the one place TCP's proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- No reset is owed and nothing is put off when the two read together are 0. -/
theorem owed_or_mask_zero (owed : Usize) (mask : U8)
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

/-- `Tcp::single_row_idle_wake` answers 0, or the timer of the row of a host with one place that owes
nothing, puts nothing off, and has a clock in the lower half of its range. -/
theorem Tcp.single_row_idle_wake_spec {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count) :
    ∃ w, fictionet_layer_tcp.Tcp.single_row_idle_wake mem s = ok w ∧
      (w ≠ 0#u64 → s.owed_len = 0#usize ∧ s.deferred_mask = 0#u8 ∧ count = 1#usize ∧
        s.clock.val < seq.FAR.val / 2 ∧
        ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows 0#usize = ok (some row) ∧
          row.owes = false ∧ w = row.incarnation.timers.wake) := by
  obtain ⟨half, halved, halfVal⟩ := TcpLayerTopTimersWake.far_half
  obtain ⟨read, _, present, _⟩ := rows.1 s.rows 0#usize
  unfold fictionet_layer_tcp.Tcp.single_row_idle_wake
  simp only [lift, bind_ok, counted, halved, present]
  split
  · rename_i none_owed
    split
    · rename_i one
      split
      · rename_i early
        cases read with
        | none => exact ⟨_, rfl, fun nonzero => absurd rfl nonzero⟩
        | some row =>
          dsimp only
          split
          · exact ⟨_, rfl, fun nonzero => absurd rfl nonzero⟩
          · rename_i quiet
            obtain ⟨owed, mask⟩ := owed_or_mask_zero _ _ none_owed
            have some_place : count ≠ 0#usize := by
              intro empty
              have := rows.2.2.1 s.rows count 0#usize counted (by rw [empty])
              rw [present] at this
              cases Library.ok_inj this
            have early' : s.clock.val < half.val := early
            exact ⟨_, rfl, fun _ => ⟨owed, mask, by scalar_tac, by omega, row, rfl, by simpa using quiet, rfl⟩⟩
      · exact ⟨_, rfl, fun nonzero => absurd rfl nonzero⟩
    · exact ⟨_, rfl, fun nonzero => absurd rfl nonzero⟩
  · exact ⟨_, rfl, fun nonzero => absurd rfl nonzero⟩

end TcpEffect
