import TcpLayer.Inv.TopInv.RowDefs.RowMatchesInc

/-! # Active rows: which slot owns a live incarnation -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type}

/-- Whether slot `i` currently owns the live (last) incarnation `inc` of record
`slotRecordId i row`. -/
def ActiveRowInc (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (i : Usize) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  SlotSome mem s i row ∧
  row.state ≠ .Closed ∧
  (cs (slotRecordId i row)).getLast? = some inc ∧
  RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc

theorem ActiveRowInc.in_names {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (active : ActiveRowInc mem laws s cs l i row inc) :
    slotRecordId i row ∈ names (toHostLog l) := by
  obtain ⟨_, _, _, reads⟩ := active
  exact reads.in_names

/-- Whether some active non-Closed slot in `s` owns incarnation `inc` of record `nm`. -/
def ActiveRowOwns (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (l : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg) : Prop :=
  ∃ i row, SlotSome mem s i row ∧ row.state ≠ .Closed ∧
    slotRecordId i row = nm ∧ RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc

end TcpLayerTopInv
