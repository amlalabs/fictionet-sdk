import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # A sent FIN of a carried row lies past the ISS and before SND.MAX -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlus

theorem RowsInvPlus.finPast {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) :
    TcpLayerTopRowReads.FinPastIss row := fun four =>
  let ⟨_, last, _, _⟩ := ((rows.1.slot_wf i row slot).connected four).matched
  (rows.reads slot last).fin_past_iss four

end TcpLayerTopRowsInvPlus
