import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # `TcpTopInvPlus` does not read `too_big`

As for `TcpTopInv` (`TcpTopInv.with_too_big`): `too_big` only holds the lesson
`Learns::learned` hands IP next. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- Replacing `s.too_big` leaves `TcpTopInvPlus` unchanged. -/
theorem TcpTopInvPlus.with_too_big {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (tb : Option fictionet_interface_datagrams.TooBig) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu { s with too_big := tb } l h := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  exact TcpTopInvPlus.of_step (TcpTopInv.with_too_big H.toRel tb)
    ⟨cs, reads, rows.with_too_big tb, notBefore.with_too_big tb, due.with_too_big tb, fun r => r⟩
    records

end TcpLayerTopRowsInvPlus

#print axioms TcpLayerTopRowsInvPlus.TcpTopInvPlus.with_too_big
