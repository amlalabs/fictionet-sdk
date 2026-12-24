import StackProofs.Top.Glue.PollUdpColdWildcardManySizeState
import StackProofs.Top.Glue.PollUdpColdWildcardManyCheck

/-! # The source check after the new sources and limits are written

`Udp.check_sources` runs once the host's sources, addresses and size limits are
stored. The state before it is `ColdWildcardManyPendingSync`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The check takes the state before it to the ordinary run and the table at the
configuration now installed. -/
theorem ColdWildcardManyPendingSync.checked {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {raw4 : U32} {raw6 : U128} {targetAddrs : UdpEffect.AddressLists}
    (ps : ColdWildcardManyPendingSync mem c₀ facts₀ n u l h q tagged tracked refusal raw4 raw6 targetAddrs)
    (table : UdpTableChecked mem targetAddrs u u') :
    let live := udpCheckedLive u targetAddrs
    Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
      (l ++ [.refresh live]) { q with live := some live } ∧
    Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [.refresh live]) h ∧
    ColdWildcardManyBody mem (cfgWithLive c₀ (some live)) u' q.res (ups (projectUdpHistory h)) n tagged
      (tracked.map (·.rechecked live.s4 live.s6)) refusal := by
  obtain ⟨p, _, _, rfl, body⟩ := ps.pending
  refine body.refreshed law ps.run ps.kept (by rw [p.addrsEq]; exact p.readsTarget) ?_ table
  have ok_ := p.targetOk
  unfold udpCheckedLive
  rw [p.src4Eq, p.src6Eq]
  cases hq : q.live <;> rw [hq] at ok_ <;> exact { ok_ with }

#print axioms ColdWildcardManyPendingSync.checked

end StackGlue.Poll
