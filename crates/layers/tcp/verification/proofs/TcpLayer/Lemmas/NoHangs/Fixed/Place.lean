import TcpLayer.Lemmas.NoHangs.Defs
import TcpLayer.Inv.TopInv.OfFrame

/-! # Each place keeps the size of its send buffer

`Fixed mem s₁ s` read at one place: where `s₁` holds a row, `s` holds one with a send buffer of the
same length. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem Fixed.symm {s₁ s : Tcp M Bf Rn Rw Ow} (kept : Fixed mem s₁ s) : Fixed mem s s₁ :=
  ⟨kept.rows.symm, kept.owed.symm, kept.ticks.symm, kept.runs.symm⟩

theorem Fixed.sendBuffer {s₁ s : Tcp M Bf Rn Rw Ow} (kept : Fixed mem s₁ s) {i : Usize}
    {row₁ : conn.Conn Bf Rn} (slot : SlotSome mem s₁ i row₁) :
    ∃ row, SlotSome mem s i row ∧
      bufLen mem row.send_buffer.storage = bufLen mem row₁.send_buffer.storage := by
  obtain ⟨n₁, count₁, inside₁, read₁⟩ := slot
  have counts : rowsCount mem s.rows = n₁.val :=
    kept.rows.trans (rowCount_of_eq mem count₁)
  obtain ⟨n, count⟩ : ∃ n,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n := by
    by_contra none_
    have zero : rowsCount mem s.rows = 0 := by unfold rowsCount; exact dite_eq_right none_
    omega
  have inside : i.val < n.val := by rw [← rowsCount_of_eq mem s.rows n count, counts]; exact inside₁
  have same := congrFun kept.ticks i.val
  unfold placeTicks at same
  rw [counts, rowsCount_of_eq mem s₁.rows n₁ count₁, ite_eq_left inside₁, ite_eq_left inside₁,
    rowVal_of_eq mem s₁.rows (capTicks mem) i row₁ read₁] at same
  obtain ⟨row, read⟩ : ∃ row,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) := by
    by_contra none_
    have zero : rowVal mem s.rows (capTicks mem) i.val = 0 := by
      unfold rowVal
      refine dite_eq_right fun ⟨u, row, at_, read⟩ => none_ ⟨row, ?_⟩
      rwa [← UScalar.eq_of_val_eq at_]
    rw [zero] at same
    unfold capTicks rowTicks at same
    omega
  rw [rowVal_of_eq mem s.rows (capTicks mem) i row read] at same
  unfold capTicks rowTicks at same
  exact ⟨row, ⟨n, count, inside, read⟩, by omega⟩

end TcpLayerNoHangs
