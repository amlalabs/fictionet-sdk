import CoreProofs.Lemmas.RowsGrown
import UdpLayer.Inv.Sim

/-! # What the ports are read from, over more unbound rows

There is a socket without memory more for each row, and the same rows are bound. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc Machines.Storage

set_option autoImplicit false

namespace UdpLayerSim

/-- Each row is one that was there, or a new one. -/
theorem _root_.Machines.Storage.RowsGrown.which {R S : Type} {rows : fictionet_core.layer.Rows R S} {t t' : R} {added : List S} {n i : Usize}
    {row : S} (grown : RowsGrown rows t t' added) (count : rows.count t = ok n) (read : rows.row t' i = ok (some row)) :
    i.val < n.val ∧ rows.row t i = ok (some row) ∨ n.val ≤ i.val ∧ row ∈ added := by
  obtain ⟨_, _, _, reads⟩ := grown n count
  rw [reads] at read
  split at read
  · exact .inl ⟨‹_›, read⟩
  · exact .inr ⟨by omega, List.mem_of_getElem? (Library.ok_inj read)⟩

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {t t' : R} {added : List (Socket M P)} {n n' : Usize}

theorem _root_.Machines.Storage.RowsGrown.boundAt (grown : RowsGrown mem.fictionet_corelayerRowsSelf_RowsSocketInst t t' added)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t = ok n)
    (count' : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t' = ok n')
    (off : ∀ row ∈ added, row.port = 0#u16 ∧ row.bootstrap = .Off) {i : Usize} {row : Socket M P} :
    BoundAt mem t' n' i row ↔ BoundAt mem t n i row := by
  refine ⟨fun at_ => ?_, fun at_ => ?_⟩
  · obtain ⟨below, was⟩ := (grown.which count at_.row).resolve_right fun new => at_.bound (off row new.2).1
    exact ⟨below, was, at_.bound⟩
  · obtain ⟨_, now, more, reads⟩ := grown n count
    cases Library.ok_inj (now.symm.trans count')
    have below := at_.lt
    exact ⟨by omega, by rw [reads, ite_eq_left below, at_.row], at_.bound⟩

/-- The rows added all have the entry `added_`. -/
theorem RowsAre.grown {α : Type} {Is : Socket M P → α → Prop} {list : List α} {added_ : α} (are : RowsAre mem Is t list)
    (grown : RowsGrown mem.fictionet_corelayerRowsSelf_RowsSocketInst t t' added)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t = ok n) (length : list.length = n.val)
    (bare : ∀ row ∈ added, Is row added_) : RowsAre mem Is t' (list ++ .replicate added.length added_) := by
  obtain ⟨_, _, _, reads⟩ := grown n count
  refine ⟨fun {i row} read => ?_, fun {i} read => ?_⟩ <;> rw [reads] at read <;> split at read
  · obtain ⟨entry, at_, is⟩ := are.socket read
    exact ⟨entry, by rw [List.getElem?_append_left (by omega), at_], is⟩
  · have there := Library.ok_inj read
    have := (List.getElem?_eq_some_iff.mp there).1
    exact ⟨_, by rw [List.getElem?_append_right (by omega), List.getElem?_replicate_of_lt (by omega)],
      bare row (List.mem_of_getElem? there)⟩
  · have := List.getElem?_eq_none_iff.mp (are.none read)
    omega
  · have := List.getElem?_eq_none_iff.mp (Library.ok_inj read)
    exact List.getElem?_eq_none (by rw [List.length_append, List.length_replicate]; omega)

/-- The same rows may send from 0.0.0.0. -/
theorem BootOk.rows_grown {c : Cfg} {ports : List Udp.Host.ReceivePort} (h : BootOk mem c t ports n)
    (grown : RowsGrown mem.fictionet_corelayerRowsSelf_RowsSocketInst t t' added)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t = ok n)
    (count' : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t' = ok n')
    (off : ∀ row ∈ added, row.port = 0#u16 ∧ row.bootstrap = .Off) : BootOk mem c t' ports n' := by
  have alike : ∀ i row, BootAt mem c t' n' i row ↔ BootAt mem c t n i row := fun i row =>
    ⟨fun at_ => have was := (grown.boundAt count count' off).mp ⟨at_.lt, at_.row, at_.bound⟩
      ⟨was.lt, was.row, was.bound, at_.acquiring, at_.boot⟩,
      fun at_ => have now := (grown.boundAt count count' off).mpr ⟨at_.lt, at_.row, at_.bound⟩
      ⟨now.lt, now.row, now.bound, at_.acquiring, at_.boot⟩⟩
  refine ⟨h.mode, fun p => by simpa only [alike] using h.ports p, fun i row _ read holds => ?_⟩
  rcases grown.which count read with ⟨below, was⟩ | ⟨_, new⟩
  · exact h.acquiring i row below was holds
  · rw [(off row new).2] at holds
    cases holds

end UdpLayerSim
