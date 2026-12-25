import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailed
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwed
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietHeads
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRunFacts
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPullRun

/-! # The native UDP drain with any number of queued cold wildcards

Any finite run of `Udp.pull` from `ColdWildcardManyOwingState`, the state a failed
IPv6 lookup can leave, ends in a state of the many-wildcard table with no wildcard
refusal pending. `ColdWildcardManyRel` is the case of no failed head behind the
owed report. `SocketSet.pull_transports` also leaves the `send_error` slot empty. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- A state of the many-wildcard table is one in which failed heads may wait. -/
theorem ColdWildcardManyTableState.toOwing {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    (st : ColdWildcardManyTableState mem c₀ facts₀ n u l h q tagged tracked refusal wcLog) :
    ColdWildcardManyOwingState mem c₀ facts₀ n u l h q tagged tracked refusal :=
  ⟨st.run, st.kept, st.body, fun _ => st.slotSound⟩

/-- With no SEND error owed, no wildcard refusal is pending. -/
theorem ColdWildcardManyOwingState.refusal_none {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : ColdWildcardManyOwingState mem c₀ facts₀ n u l h q tagged tracked refusal)
    (free : u.send_error = none) : refusal = none := by
  cases refusal with
  | none => rfl
  | some _ => have owed := st.body.report.1; rw [free] at owed; cases owed

/-- With no SEND error owed, the two table states say the same. -/
theorem ColdWildcardManyOwingState.toTableState {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : ColdWildcardManyOwingState mem c₀ facts₀ n u l h q tagged tracked refusal)
    (free : u.send_error = none) (wcLog : List ColdWildcardEvent) :
    ColdWildcardManyTableState mem c₀ facts₀ n u l h q tagged tracked refusal wcLog :=
  ⟨st.run, st.kept, st.body, st.slotSound free⟩

end StackGlue.Poll
