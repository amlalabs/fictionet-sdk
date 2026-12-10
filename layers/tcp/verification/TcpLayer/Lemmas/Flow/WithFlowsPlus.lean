import TcpLayer.Lemmas.Flow.WithFlows
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Cookie.Tag

/-! # The relation with records reads no flow table

`TcpTopInvPlus` is `TcpTopRel` with the row records in its witness; the
records read the host through `SlotSome`, which reads no table. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerFlow

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}

/-- `TcpTopInvPlus` moves to the host with another flow table. -/
theorem tcpTopInvPlus_with_flows (rel : TcpTopInvPlus mem laws config key cookieKey s l h) (f : FlowTable)
    [noCookie : NoCookieKey cookieKey] :
    TcpTopInvPlus mem laws config key cookieKey { s with flows := f } l h := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact ({ rel with
    clock_inv := rel.clock_inv.with_flows f
    host_queue := rel.host_queue.with_flows f
    witness := by
      obtain ⟨cs, reads, ⟨rows, records⟩, notBefore, due⟩ := rel.witness
      exact ⟨cs, reads, ⟨rows.with_flows f, records⟩, notBefore.with_flows f, due.with_flows f⟩ })

end TcpLayerFlow
