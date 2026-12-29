import UdpLayer.Inv.Sim
import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Top.RowsGrown

/-! # What the ports are read from, over more unbound rows

There is a place more for each row, and the same rows are bound. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerSim

/-- As many more places as rows were added. -/
theorem udpSlotCount_grown {R S : Type} {rows : fictionet_core.layer.Rows R S} {t t' : R} {added : List S} {n : Usize}
    (count : rows.count t = ok n) (grown : RowsGrown rows t t' added) :
    Udp.Host.udpSlotCount rows t' = Udp.Host.udpSlotCount rows t + added.length := by
  obtain ⟨n', count', more, reads⟩ := grown n count
  have fits : ∀ i, i < n'.val → i < 2 ^ UScalarTy.Usize.numBits := fun i below => below.trans n'.hBounds
  rw [udpSlotCount_eq rows t' n' count', udpSlotCount_eq rows t n count, more, List.range_add, List.filter_append,
    List.length_append]
  congr 1
  · refine congrArg List.length (List.filter_congr fun i below => ?_)
    have below := List.mem_range.mp below
    simp only [decide_eq_decide]
    exact exists_congr fun fit => by rw [reads, ite_eq_left (by simpa using below)]
  · rw [List.filter_eq_self.mpr, List.length_map, List.length_range]
    intro i mem
    obtain ⟨k, below, rfl⟩ := List.mem_map.mp mem
    have below := List.mem_range.mp below
    refine @decide_eq_true _ (Classical.propDecidable _) ⟨fits _ (by omega), added[k], ?_⟩
    rw [reads, ite_eq_right (by simp)]
    simp [below]

/-- Each row is one that was there, or a new one. -/
theorem RowsGrown.which {R S : Type} {rows : fictionet_core.layer.Rows R S} {t t' : R} {added : List S} {n i : Usize}
    {row : S} (grown : RowsGrown rows t t' added) (count : rows.count t = ok n) (read : rows.row t' i = ok (some row)) :
    i.val < n.val ∧ rows.row t i = ok (some row) ∨ n.val ≤ i.val ∧ row ∈ added := by
  obtain ⟨_, _, _, reads⟩ := grown n count
  rw [reads] at read
  split at read
  · exact .inl ⟨‹_›, read⟩
  · exact .inr ⟨by omega, List.mem_of_getElem? (Library.ok_inj read)⟩

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {t t' : R} {added : List (Socket M P)} {n n' : Usize}

theorem RowsGrown.boundAt (grown : RowsGrown mem.fictionet_corelayerRowsSelf_RowsSocketInst t t' added)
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

/-- The same rows may send from 0.0.0.0. -/
theorem BootOk.rows_grown {c : Cfg} {ports : List Udp.Host.ReceivePort} (h : BootOk mem c t ports n) {k : Nat}
    (grown : RowsGrown mem.fictionet_corelayerRowsSelf_RowsSocketInst t t' added)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t = ok n)
    (count' : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t' = ok n')
    (off : ∀ row ∈ added, row.port = 0#u16 ∧ row.bootstrap = .Off) : BootOk mem { c with slotCount := k } t' ports n' := by
  have alike : ∀ i row, BootAt mem { c with slotCount := k } t' n' i row ↔ BootAt mem c t n i row := fun i row =>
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
