import TcpLayer.Inv.TopInv.TcpTopRel

/-! # The invariant does not read `prepared`

`TcpTopInv` holds of a host whatever its `prepared` slot says: the slot
only names what `emit` will send next. The cold walk clears it between
the two offers of a row whose abort reset it moved. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopInv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

theorem TcpTopInv.with_prepared {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInv mem laws config key cookieKey deviceMtu s l h) (p : Prepared) :
    TcpTopInv mem laws config key cookieKey deviceMtu { s with prepared := p } l h := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  exact
    { kept := H.kept
      clock_inv := { H.clock_inv with }
      host_queue := { H.host_queue with }
      witness := ⟨cs, reads, { rows with }, { notBefore with }, { due with }⟩
      no_wire_close := H.no_wire_close
      no_rtt_cleared := H.no_rtt_cleared
      open_first := H.open_first }

end TcpLayerTopInv
