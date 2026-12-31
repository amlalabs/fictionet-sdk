import TcpLayer.Lemmas.Flight.Grown
import TcpLayer.Lemmas.Flight.MovedRow

/-! # The rows of a host whose tables grew

Each slot holds the row it held, with a moved table (`Grown.back`, `Grown.forth`), and stands for
the same record (`Grown.active_back`, `Grown.owns`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

variable {deviceMtu : U32} {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {s after : Tcp M Bf Rn Rw Ow}

theorem Grown.back (grown : Grown mem (Moved (runsLaw laws)) s after) (tables : TablesWf laws s)
    {i : Usize} {new : conn.Conn Bf Rn} (slot : SlotSome mem after i new) :
    ∃ row flight, SlotSome mem s i row ∧ Moved (runsLaw laws) row.flight flight ∧
      new = { row with flight } := by
  obtain ⟨n, count, lt, read⟩ := slot
  rw [grown.count] at count
  rcases grown.row i with same | ⟨row, flight, moved, old, now⟩
  · rw [same] at read
    exact ⟨new, new.flight, ⟨n, count, lt, read⟩, .refl (tables i new read), rfl⟩
  · exact ⟨row, flight, ⟨n, count, lt, old⟩, moved, Option.some.inj (Library.ok_inj (read.symm.trans now))⟩

theorem Grown.forth {R} (grown : Grown mem R s after) {i : Usize}
    {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) :
    ∃ flight, SlotSome mem after i { row with flight } := by
  obtain ⟨n, count, lt, read⟩ := slot
  rw [← grown.count] at count
  rcases grown.row i with same | ⟨old, flight, _, here, now⟩
  · exact ⟨row.flight, n, count, lt, same.trans read⟩
  · obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans read))
    exact ⟨flight, n, count, lt, now⟩

theorem Grown.active_back (grown : Grown mem (Moved (runsLaw laws)) s after)
    (tables : TablesWf laws s) {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {i : Usize}
    {new : conn.Conn Bf Rn} {inc : Inc Msg}
    (active : ActiveRowInc deviceMtu mem laws after cs l i new inc) :
    ∃ row flight, ActiveRowInc deviceMtu mem laws s cs l i row inc ∧ new = { row with flight } := by
  obtain ⟨slot, live, last, matched⟩ := active
  obtain ⟨row, flight, old, _, rfl⟩ := grown.back tables slot
  exact ⟨row, flight, ⟨old, live, last, (rowMatches_flight flight).mp matched⟩, rfl⟩

theorem Grown.owns (grown : Grown mem (Moved (runsLaw laws)) s after) {l : List (CallsEv Msg)}
    {nm : Nat} {inc : Inc Msg} (owns : ActiveRowOwns deviceMtu mem laws s l nm inc) :
    ActiveRowOwns deviceMtu mem laws after l nm inc := by
  obtain ⟨i, row, slot, live, named, matched⟩ := owns
  obtain ⟨flight, now⟩ := grown.forth slot
  exact ⟨i, _, now, live, named, (rowMatches_flight flight).mpr matched⟩

end TcpLayerFlight
