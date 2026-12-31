import TcpLayer.Lemmas.Start.RowPlaces

/-! # Which rows have memory for a connection -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopStart
open TcpProtoSpec.HostCalls (RowPlaces rowPlaces)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {at_ : Usize}

/-- `Tcp::has_memory` tells whether the row at the place has memory. -/
theorem has_memory_answers (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) :
    ∃ has, Tcp.has_memory mem s at_ = ok has ∧ (has = true ↔ (rowPlaces mem s.rows at_.val).HasMemory) := by
  obtain ⟨_ | row, _, read, -⟩ := laws.rows.1 s.rows at_
  · rw [rowPlaces_of_none read]
    exact ⟨_, TcpEffect.Tcp.has_memory_none read, by simp [RowPlaces.HasMemory]⟩
  · rw [rowPlaces_of_read laws read]
    exact TcpEffect.Tcp.has_memory_some read (memoryHas_placesOf laws row)

/-- A row whose send buffer has an octet has memory. -/
theorem has_memory_of_send (laws : TcpStorageLaws mem) {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (room : 0 < ((bufLaw laws).view row.send_buffer.storage).length) : Tcp.has_memory mem s at_ = ok true := by
  obtain ⟨_, told, whether⟩ := TcpEffect.Tcp.has_memory_some read (memoryHas_placesOf laws row)
  exact told.trans (congrArg ok (whether.mpr (.inr (.inl (by simpa [placesOf] using room)))))

/-- A place with memory has a row. -/
theorem row_of_has_memory {found : Option (conn.Conn Bf Rn)} (memory : Tcp.has_memory mem s at_ = ok true)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok found) : ∃ row, found = some row :=
  TcpEffect.Tcp.row_of_has_memory memory read

/-- Only the row at the place is asked. -/
theorem has_memory_of_row {t : Tcp M Bf Rn Rw Ow}
    (same : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t.rows at_ =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_) :
    Tcp.has_memory mem t at_ = Tcp.has_memory mem s at_ := by
  simp only [Tcp.has_memory, same]

end TcpTop
