import TcpLayer.Inv.TopInv.RowDefs.RowMatchesInc

/-! # Active rows: which slot owns a live incarnation -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type}

/-- Whether slot `i` currently owns the live (last) incarnation `inc` of record
`slotRecordId i row`. -/
def ActiveRowInc (deviceMtu : Aeneas.Std.U32) (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (i : Usize) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  SlotSome mem s i row ∧
  row.state ≠ .Closed ∧
  (cs (slotRecordId i row)).getLast? = some inc ∧
  RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc

section ActiveRowReads

variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

theorem ActiveRowInc.slot (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) :
    SlotSome mem s i row := active.1

theorem ActiveRowInc.live (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) :
    row.state ≠ .Closed := active.2.1

theorem ActiveRowInc.latest (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) :
    (cs (slotRecordId i row)).getLast? = some inc := active.2.2.1

theorem ActiveRowInc.matched (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc := by
  obtain ⟨_, _, _, matched⟩ := active
  exact matched

theorem ActiveRowInc.in_names (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) :
    slotRecordId i row ∈ names (toHostLog l) := active.matched.in_names

end ActiveRowReads

/-- Whether some active non-Closed slot in `s` owns incarnation `inc` of record `nm`. -/
def ActiveRowOwns (deviceMtu : Aeneas.Std.U32) (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (l : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg) : Prop :=
  ∃ i row, SlotSome mem s i row ∧ row.state ≠ .Closed ∧
    slotRecordId i row = nm ∧ RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc

end TcpLayerTopInv
