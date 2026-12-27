import TcpLayer.Lemmas.Flow.WithFlows
import TcpLayer.Lemmas.Flow.WithFlowsPlus
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Offer.Reset.TcpTopInvPlusOfObsEq
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Arrive.Over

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

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerFlow

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {l : List (CallsEv Msg)} {h : List LayerEv}

/-- `TcpTopRel` moves to a host equal up to flows and row representation. -/
theorem tcpTopRel_of_flowsObs {a b : Tcp M Bf Rn Rw Ow} {f : FlowTable}
    (hobs : TcpLayerTopDataGeneralDefs.TcpObsEq mem { a with flows := f } b)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu b l h) :
    TcpTopRel mem laws config key cookieKey deviceMtu a l h :=
  TcpTopInv.with_flows (TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq hobs hrel) a.flows

/-- `TcpTopInvPlus` moves to a host equal up to flows and row representation. -/
theorem tcpTopInvPlus_of_flowsObs {a b : Tcp M Bf Rn Rw Ow} {f : FlowTable}
    (hobs : TcpLayerTopDataGeneralDefs.TcpObsEq mem { a with flows := f } b)
    (hrel : TcpTopInvPlus mem laws config key cookieKey deviceMtu b l h) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu a l h :=
  tcpTopInvPlus_with_flows (TcpLayerTopRowsInvPlusPrepare.tcpTopInvPlus_of_obsEq hobs hrel) a.flows

/-- The witness invariants move to a host equal up to flows and row representation. -/
theorem rowsWith_of_flowsObs {a b : Tcp M Bf Rn Rw Ow} {f : FlowTable} {cs : Nat → List (Inc Msg)}
    (hobs : TcpLayerTopDataGeneralDefs.TcpObsEq mem { a with flows := f } b)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu b l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu b cs l) (hNB : NotBeforeInv deviceMtu mem laws b cs l)
    (hDue : DueInv deviceMtu mem laws b cs l) :
    RowsInv mem laws config key cookieKey deviceMtu a cs l ∧ NotBeforeInv deviceMtu mem laws a cs l ∧ DueInv deviceMtu mem laws a cs l := by
  obtain ⟨-, rows, nb, due⟩ :=
    TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq_with_records hobs hrel hR hRows hNB hDue
  exact ⟨rows.with_flows a.flows, nb.with_flows a.flows, due.with_flows a.flows⟩

/-- A records step moves to a host equal up to flows and row representation. -/
theorem recordsStep_of_flowsObs {s a b : Tcp M Bf Rn Rw Ow} {f : FlowTable}
    {cs : Nat → List (Inc Msg)}
    (hobs : TcpLayerTopDataGeneralDefs.TcpObsEq mem { a with flows := f } b)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu b l h)
    (step : RecordsStep mem laws config key cookieKey deviceMtu s cs b l) :
    RecordsStep mem laws config key cookieKey deviceMtu s cs a l := by
  obtain ⟨cs', reads, rows, nb, due, recs⟩ := step
  obtain ⟨rowsA, nbA, dueA⟩ := rowsWith_of_flowsObs hobs hrel reads rows nb due
  exact ⟨cs', reads, rowsA, nbA, dueA, fun hold => recordsInv_of_rows (recs hold) hobs.2.1 hobs.2.2⟩

/-- The relation, two facts about the log, and a records step, moved together. -/
theorem relStep_of_flowsObs {s a b : Tcp M Bf Rn Rw Ow} {f : FlowTable}
    {cs : Nat → List (Inc Msg)} {P Q : Prop}
    (hobs : TcpLayerTopDataGeneralDefs.TcpObsEq mem { a with flows := f } b)
    (H : TcpTopRel mem laws config key cookieKey deviceMtu b l h ∧ P ∧ Q ∧ RecordsStep mem laws config key cookieKey deviceMtu s cs b l) :
    TcpTopRel mem laws config key cookieKey deviceMtu a l h ∧ P ∧ Q ∧ RecordsStep mem laws config key cookieKey deviceMtu s cs a l :=
  ⟨tcpTopRel_of_flowsObs hobs H.1, H.2.1, H.2.2.1, recordsStep_of_flowsObs hobs H.1 H.2.2.2⟩

/-- `RowBumpAt` moves to a host equal up to flows and row representation. -/
theorem rowBumpAt_of_flowsObs {s a b : Tcp M Bf Rn Rw Ow} {f : FlowTable}
    {cs : Nat → List (Inc Msg)}
    (hobs : TcpLayerTopDataGeneralDefs.TcpObsEq mem { a with flows := f } b)
    (H : TcpLayerTopArriveOver.RowBumpAt mem laws config key cookieKey deviceMtu s cs b l h) :
    TcpLayerTopArriveOver.RowBumpAt mem laws config key cookieKey deviceMtu s cs a l h := by
  obtain ⟨hrel, hR, hRows, hNB, hDue, hcnt, at_, row, x, hslot, hle, hother, hat⟩ := H
  obtain ⟨rowsA, nbA, dueA⟩ := rowsWith_of_flowsObs hobs hrel hR hRows hNB hDue
  exact ⟨tcpTopRel_of_flowsObs hobs hrel, hR, rowsA, nbA, dueA, hobs.2.1.trans hcnt, at_, row, x,
    hslot, hle, fun j hj => (hobs.2.2 j).trans (hother j hj), (hobs.2.2 at_).trans hat⟩

end TcpLayerFlow
