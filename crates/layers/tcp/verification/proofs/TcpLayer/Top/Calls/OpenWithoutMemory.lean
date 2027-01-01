import TcpLayer.Top.Calls.IoAnswersCore
import TcpLayer.Top.Calls.OpenRefused

/-! # A row without memory, after a refused OPEN and on record -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpLayerTopStart
open TcpProtoSpec.HostCalls (TcpHostConfig tcpNameId)
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow} {issued : U64}
  {nm : TcpName} {state : conn.State}

theorem no_memory_iff (laws : TcpStorageLaws mem) {at_ : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem s at_ row) : Tcp.has_memory mem s at_ = ok false ↔ ¬ (placesOf laws row).HasMemory := by
  obtain ⟨filled, told, whether⟩ := TcpEffect.Tcp.has_memory_some slot.choose_spec.2.2 (memoryHas_placesOf laws row)
  rw [told, ← whether]
  cases filled <;> simp

/-- The row of `nm` has no memory. -/
def Bare (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName) : Prop :=
  ∃ row, SlotSome mem s nm.row row ∧ row.generation = nm.generation ∧ row.orphaned = false ∧
    Tcp.has_memory mem s nm.row = ok false

theorem RowStands.bare (stands : RowStands mem s issued nm state)
    (none_ : Tcp.has_memory mem s nm.row = ok false) : Bare mem s nm :=
  have ⟨_, row, slot, named, owned, _⟩ := stands
  ⟨row, slot, named, owned, none_⟩

/-- What a refused OPEN and the pulls after it keep leaves the row without memory. -/
theorem Bare.of_keeps (laws : TcpStorageLaws mem) (bare : Bare mem s nm) (keeps : OpenKeeps mem s s') :
    Bare mem s' nm := by
  obtain ⟨row, slot, named, owned, none_⟩ := bare
  obtain ⟨_, late, _, rfl⟩ := keeps.rows.forth _ row slot
  exact ⟨_, late, named, owned, (no_memory_iff laws late).mpr ((no_memory_iff laws slot).mp none_)⟩

/-- The log says so too: it gives the name no memory. -/
theorem Bare.on_record {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {log : List TcpSettleEv} {events : List LayerEvSettle}
    (bare : Bare mem s nm) (rel : TcpRel mem laws config key cookieKey deviceMtu s log events) :
    ¬ ((config.after log).places (tcpNameId nm)).HasMemory := by
  obtain ⟨row, slot, named, owned, none_⟩ := bare
  have read := slot.choose_spec.2.2
  obtain ⟨place, generation⟩ := nm
  obtain rfl : row.generation = generation := named
  rw [← row_places_of_rel rel read owned,
    rowPlaces_of_read laws read]
  exact (no_memory_iff laws slot).mp none_

end TcpTop
