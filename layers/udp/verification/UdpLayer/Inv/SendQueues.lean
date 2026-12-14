import UdpLayer.Inv.Sim

/-! Readback for updates that keep every socket's send queue and wait marker. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

def SameSendQueues (mem : memory.Memory X M P R AD) (before after : R) : Prop :=
  ∀ i, (mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok none ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok none) ∨
    ∃ old new, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok (some old) ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some new) ∧
      new.tx = old.tx ∧ new.wait_v6 = old.wait_v6

theorem SameSendQueues.refl (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (table : R) : SameSendQueues mem table table := by
  intro i
  obtain ⟨slot, _, read⟩ := rows.law.agree table i
  cases slot with
  | none => exact Or.inl ⟨read.row, read.row⟩
  | some sock => exact Or.inr ⟨sock, sock, read.row, read.row, rfl, rfl⟩

theorem SameSendQueues.of_row_eq (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {before after : R}
    (sameRows : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i =
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i) :
    SameSendQueues mem before after := by
  intro i
  rcases SameSendQueues.refl rows before i with ⟨read, _⟩ | ⟨old, _, read, _, _, _⟩
  · exact .inl ⟨read, (sameRows i).trans read⟩
  · exact .inr ⟨old, old, read, (sameRows i).trans read, rfl, rfl⟩

theorem SameSendQueues.write (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {table : R} {hd : Usize} {old new : Socket M P} {put : Option (Socket M P) → R}
    (readOld : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table hd = ok (some old))
    (edit : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut table hd = ok (some old, put))
    (tx : new.tx = old.tx) (wait : new.wait_v6 = old.wait_v6) :
    SameSendQueues mem table (put (some new)) := by
  have read := (rows.law.write table hd old put edit new).2
  intro i
  by_cases selected : i = hd
  · subst i
    exact .inr ⟨old, new, readOld, by rw [read, ite_eq_left rfl], tx, wait⟩
  · rcases SameSendQueues.refl rows table i with ⟨before, after⟩ | ⟨before, after, readBefore, readAfter, tx, wait⟩
    · exact .inl ⟨before, by rw [read, ite_eq_right selected, after]⟩
    · exact .inr ⟨before, after, readBefore, by rw [read, ite_eq_right selected, readAfter], tx, wait⟩

end UdpLayerSim
