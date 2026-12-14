import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # `TcpTopInvPlus` does not read `prepared`

As for `TcpTopInv` (`Inv.TopInv.WithPrepared`): the `prepared` slot only
names what `emit` sends next. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

theorem TcpTopInvPlus.with_prepared {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (p : Prepared) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu { s with prepared := p } l h := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  exact
    { kept := H.kept
      clock_inv := { H.clock_inv with }
      host_queue := { H.host_queue with }
      witness := ⟨cs, reads, ⟨{ rows.1 with }, rows.2⟩, { notBefore with }, { due with }⟩
      no_wire_close := H.no_wire_close
      no_rtt_cleared := H.no_rtt_cleared
      open_first := H.open_first }

end TcpLayerTopRowsInvPlus
