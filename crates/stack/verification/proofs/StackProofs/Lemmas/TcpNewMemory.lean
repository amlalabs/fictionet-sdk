import TcpLayer.Top.Calls.NewCountInstalled
import TcpLayer.Top.Calls.NewRowPlaces
import TcpLayer.Top.Calls.RowMemory

/-! # The memory of the rows of a new TCP host is the one they came with -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopStart
open TcpProtoSpec.HostCalls (RowHas rowPlaces)

set_option autoImplicit false

namespace StackEffect

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- A place that has memory has a row. -/
theorem row_of_places {rows : Rw} {at_ : Nat} (has : (rowPlaces mem rows at_).HasMemory) :
    ∃ (i : Usize) (row : _), i.val = at_ ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some row) := by
  by_cases known : ∃ places, RowHas mem rows at_ places
  · obtain ⟨_, i, row, same, read, -⟩ := known
    exact ⟨i, row, same, read⟩
  · rw [rowPlaces, dite_eq_right known] at has
    simp [TcpProtoSpec.HostCalls.RowPlaces.HasMemory] at has

/-- `Tcp::has_memory` of a new host tells whether the row it was given has memory, with a key for cookies or without. -/
theorem tcp_new_has_memory (laws : TcpStorageLaws mem) {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {made host : Tcp M Bf Rn Rw Ow}
    (new : Tcp.new mem config arenas key = ok (some made)) (installed : InstallsCookieKey mem made host cookieKey) (i : Usize) :
    ∃ has, Tcp.has_memory mem host i = ok has ∧ (has = true ↔ (rowPlaces mem arenas.rows i.val).HasMemory) := by
  obtain ⟨has, answers, tells⟩ := TcpTop.has_memory_answers laws host i
  exact ⟨has, answers, by rw [tells, TcpTop.installed_rows installed, TcpTop.new_row_places laws new]⟩

end StackEffect
