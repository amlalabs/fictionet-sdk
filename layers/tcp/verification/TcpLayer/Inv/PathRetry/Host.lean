import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Cookie.Tag

/-! # The flight table of every seated row, read from the host invariant

`RowsInv` carries `PlanningFlightWf` of every seated row (the `flight` clause
of `RowSlotWfWith`), and `RecordsInv` carries `RowRetry` (the `retry` clause
of `LastRecords`). These are the reads. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (RecordsInv deviceMtu RowsInvPlus)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerPathRetry

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The path retry of a live row against its last log. -/
theorem RecordsInv.retry {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (records : RecordsInv deviceMtu laws s cs) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem s i row) (four : HasFourTuple row.state) {inc : Inc Msg}
    (last : (cs (slotRecordId i row)).getLast? = some inc) :
    RowPathRetry (runsLaw laws) row inc.agreed (entries inc.log) :=
  (records i row slot).retry four inc last

/-- The path retry of a live row against its last log, from `RowsInvPlus`. -/
theorem RowsInvPlus.retry {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem s i row) (four : HasFourTuple row.state) {inc : Inc Msg}
    (last : (cs (slotRecordId i row)).getLast? = some inc) :
    RowPathRetry (runsLaw laws) row inc.agreed (entries inc.log) :=
  RecordsInv.retry rows.2 slot four last

end TcpLayerPathRetry
