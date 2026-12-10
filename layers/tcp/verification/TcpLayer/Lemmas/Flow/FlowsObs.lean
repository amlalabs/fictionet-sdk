import TcpLayer.Lemmas.Flow.WithFlows
import TcpLayer.Lemmas.Flow.WithFlowsPlus
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Offer.Reset.TcpTopInvPlusOfObsEq

/-! # The relations move to a host equal up to its flow table and row representation

`take` can answer a host that equals `take_general`'s only up to the flow
table (the fast path files the row) and the row table's representation:
`TcpObsEq mem { a with flows := f } b` (where `f` can only be `b.flows`). Neither `TcpTopRel` nor
`TcpTopInvPlus` reads either, so each holds of `a` when it holds of `b`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerFlow

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {l : List (CallsEv Msg)} {h : List LayerEv}

/-- `TcpTopRel` moves to a host equal up to flows and row representation. -/
theorem tcpTopRel_of_flowsObs {a b : Tcp M Bf Rn Rw Ow} {f : FlowTable}
    (hobs : TcpLayerTopDataGeneralDefs.TcpObsEq mem { a with flows := f } b)
    (hrel : TcpTopRel mem laws config key b l h) :
    TcpTopRel mem laws config key a l h :=
  TcpTopInv.with_flows (TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq hobs hrel) a.flows

/-- `TcpTopInvPlus` moves to a host equal up to flows and row representation. -/
theorem tcpTopInvPlus_of_flowsObs {a b : Tcp M Bf Rn Rw Ow} {f : FlowTable}
    (hobs : TcpLayerTopDataGeneralDefs.TcpObsEq mem { a with flows := f } b)
    (hrel : TcpTopInvPlus mem laws config key b l h) :
    TcpTopInvPlus mem laws config key a l h :=
  tcpTopInvPlus_with_flows (TcpLayerTopRowsInvPlusPrepare.tcpTopInvPlus_of_obsEq hobs hrel) a.flows

end TcpLayerFlow
