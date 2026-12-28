import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupRun

/-! # The state between a report owed and the entry the same native call takes next

A pull hands up the report owed, and the same call may take one more entry whose lookup had
failed. `PublicSourceDraining` is the state in between: every report is handed up, whatever the
slot holds. A failed lookup starts from it too, when no report is owed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Draining

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

structure PublicSourceDraining (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts)
    (n : Usize) (u : UdpState) (l : List RetainedUdpEvent) (h : List PublicUdpHistoryItem) (q : RunWithConfig)
    (tagged : List (Usize × Udp.Host.PendingSend)) (entries : List PublicSourceEntry) : Prop where
  base : PublicSourceRunKept c₀ facts₀ l h q
  body : PublicSourceBody mem (cfgWithLive c₀ q.live) { u with send_error := none } q.res
    (publicUdpPortHistory h) n tagged entries none
  checks : UdpTableChecksTrue mem (cfgWithLive c₀ q.live) u

/-- The state says nothing of the report slot. -/
theorem PublicSourceDraining.slot {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {u : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry}
    (st : PublicSourceDraining mem c₀ facts₀ n u l h q tagged entries)
    (err : Option fictionet_interface_datagrams.SendRefusal) :
    PublicSourceDraining mem c₀ facts₀ n { u with send_error := err } l h q tagged entries :=
  ⟨st.base, st.body, st.checks⟩

end Draining

end StackGlue.Poll
