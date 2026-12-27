import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManySizeReady
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncLog

/-! # The table over one sync, a SEND error owed or not

`ColdWildcardManyOwingState` may hold failed heads while the `send_error` slot is
taken. A sync writes the settings and checks each queued source; it reads no slot
clause, so those heads stay queued and the error stays owed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManySyncOwingState

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- While a SEND error is owed, no tracked wildcard is prepared. -/
theorem ColdWildcardManyOwingState.phases_of_owed
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : ColdWildcardManyOwingState mem c₀ facts₀ n u l h q tagged tracked refusal)
    (owed : u.send_error ≠ none) :
    ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld := by
  intro t ht
  have old := st.body.queuedPhase t ht
  unfold ColdWildcardTracked.QueuedPhase at old
  cases phase : t.phase with
  | unchecked => exact .inl rfl
  | syncedHeld => exact .inr rfl
  | prepared _ => rw [phase] at old; exact (owed old.2.2.1).elim
  | pendingUnsentRefusal _ => rw [phase] at old; exact old.elim

/-- The state after the settings are written and the sources checked. Every entry
keeps its place, and the report owed stays. The model's run logs the new limits and
then the installed configuration. -/
theorem ColdWildcardManyOwingState.synced
    {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {v4 : U32} {addrs : Addr} {live : UdpLiveCfg}
    (st : ColdWildcardManyOwingState mem c₀ facts₀ n u l h q tagged tracked refusal)
    (reads : UdpEffect.ReadsAs mem.AddressListInst addrs live.addrs)
    (source4 : UdpEffect.source4Of v4 live.addrs = live.s4)
    (targetOk : CfgOk { cfgWithLive c₀ q.live with s4 := live.s4, s6 := live.s6, addrs := live.addrs })
    (table : UdpTableChecked mem live.addrs
      { u with source4 := v4, source6 := live.s6, addresses := addrs
               size4_max := live.z4, size6_max := live.z6 } u') :
    ColdWildcardManyOwingState mem c₀ facts₀ n u'
      (l ++ [.configured (.configure ((UdpLiveCfg.ofCfg (cfgWithLive c₀ q.live)).withSizes live.z4 live.z6)),
        .refresh live]) h { q with live := some live } tagged (coldWildcardSynced live tracked) refusal := by
  have installed : udpCheckedLive ({ u with
      source4 := v4, source6 := live.s6, addresses := addrs
      size4_max := live.z4, size6_max := live.z6 } : UdpState) live.addrs = live := by
    unfold udpCheckedLive; dsimp only; rw [source4]
  obtain ⟨run, kept, body⟩ :=
    (st.body.stored (z4 := live.z4) (z6 := live.z6) st.run st.kept reads (source4 ▸ targetOk)).checked law table
  rw [installed] at run kept body
  rw [List.append_assoc] at run kept
  refine ⟨run, kept, body, fun free => st.slotSound ?_⟩
  rw [table.fields] at free; exact free

end ColdWildcardManySyncOwingState

#print axioms ColdWildcardManyOwingState.phases_of_owed
#print axioms ColdWildcardManyOwingState.synced

end StackGlue.Poll
