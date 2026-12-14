import TcpLayer.Inv.TopInv.RowDefs.RowMatchesInc

/-! # A row's match against two calls logs with one host log

`RowMatchesInc` reads the calls log only through its host log
(`toHostLog`): two calls logs with the same host log match the same rows. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

theorem RowMatchesInc.of_hostLog {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} (h : RowMatchesInc deviceMtu lwB lwE l nm row inc) (same : toHostLog l' = toHostLog l) :
    RowMatchesInc deviceMtu lwB lwE l' nm row inc := by
  cases h; constructor <;> first | assumption | rwa [same]

end TcpLayerSizeRefusal
