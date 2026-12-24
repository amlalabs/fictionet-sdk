import StackProofs.Top.Glue.PollUdpColdWildcardManySizeFrame
import StackProofs.Top.Glue.PollUdpRetainedBundleDrain

/-! # Queued cold UDP wildcards between a source change and its check

`sync_sockets_slow` writes the host's sources and the size limits, and only then
checks the sources of queued packets. `ColdWildcardManyPendingSync` is the
many-wildcard state in between, each tracker's phase as it was stored.

Native code has one `send_error` slot. `refusal` names the wildcard whose
refusal by the IP layer is in it, if it is one.

With nothing tracked this is the ordinary retained state
(`coldWildcardManyPendingSync_nil_iff`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManySizeState

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The new sources are written and the queued packets' checks are still the old
ones: `raw4`, `raw6`, and `targetAddrs` are the new values. -/
structure ColdWildcardManyPendingSync (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (u : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend))
    (tracked : List ColdWildcardTracked)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal))
    (raw4 : U32) (raw6 : U128) (targetAddrs : UdpEffect.AddressLists) : Prop where
  run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q
  kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h
  pending : ∃ pend : PendingSourceCheck mem c₀ u q,
    pend.raw4 = raw4 ∧ pend.raw6 = raw6 ∧ pend.targetAddrs = targetAddrs ∧
    ColdWildcardManyBody mem (cfgWithLive c₀ q.live)
      { u with source4 := pend.old4, source6 := pend.old6, addresses := pend.oldAddrs }
      q.res (ups (projectUdpHistory h)) n tagged tracked refusal

/-! ## Nothing tracked -/

/-- With nothing tracked and no wildcard refusal in the slot, this is the
ordinary retained state before its source check. -/
theorem coldWildcardManyPendingSync_nil_iff {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {raw4 : U32} {raw6 : U128} {targetAddrs : UdpEffect.AddressLists} :
    ColdWildcardManyPendingSync mem c₀ facts₀ n u l h q tagged [] none raw4 raw6 targetAddrs ↔
      RetainedUdpSyncRel mem c₀ facts₀ n u l h q tagged ∧
      HasRetainedPendingSources mem c₀ u q (ups (projectUdpHistory h)) n tagged raw4 raw6 targetAddrs := by
  constructor
  · rintro ⟨run, kept, p, h4, h6, ha, body⟩
    have body := coldWildcardManyBody_nil_iff.mp body
    exact ⟨⟨run, kept, .pendingCheck p body⟩, p, h4, h6, ha, body⟩
  · rintro ⟨rel, p, h4, h6, ha, body⟩
    exact ⟨rel.run, rel.kept, p, h4, h6, ha, coldWildcardManyBody_nil_iff.mpr body⟩

/-- The new sources, addresses and limits are written. Nothing queued is touched, at
any phase, and the report owed stays. -/
theorem ColdWildcardManyBody.stored {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {v4 : U32} {v6 : U128} {addrs : Addr} {targetAddrs : UdpEffect.AddressLists} {z4 z6 : Usize}
    (run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h)
    (body : ColdWildcardManyBody mem (cfgWithLive c₀ q.live) u q.res (ups (projectUdpHistory h))
      n tagged tracked refusal)
    (reads : UdpEffect.ReadsAs mem.AddressListInst addrs targetAddrs)
    (targetOk : CfgOk { cfgWithLive c₀ q.live with
      s4 := UdpEffect.source4Of v4 targetAddrs, s6 := v6, addrs := targetAddrs }) :
    let live : UdpLiveCfg := (UdpLiveCfg.ofCfg (cfgWithLive c₀ q.live)).withSizes z4 z6
    ColdWildcardManyPendingSync mem c₀ facts₀ n
      { u with source4 := v4, source6 := v6, addresses := addrs, size4_max := z4, size6_max := z6 }
      (l ++ [.configured (.configure live)]) h { q with live := some live } tagged tracked refusal
      v4 v6 targetAddrs := by
  intro live
  have cfgEq : cfgWithLive c₀ (some live) = { cfgWithLive c₀ q.live with z4 := z4, z6 := z6 } := by
    cases hq : q.live <;> simp only [live, UdpLiveCfg.ofCfg, UdpLiveCfg.withSizes, cfgWithLive, hq]
  have ran : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
      (l ++ [.configured (.configure live)]) { q with live := some live } :=
    Rfc.Runs.snoc run (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.configure live))
      { q with live := some live } from rfl)
  refine ⟨ran, ?_, ⟨v4, v6, addrs, u.source4, u.source6, u.addresses, targetAddrs, rfl, rfl, rfl, reads, ?_⟩,
    rfl, rfl, rfl, ?_⟩
  · simpa only [List.append_nil] using
      kept_append_retained_events (step := []) kept ⟨_, ran⟩ rfl rfl .nil .nil
  · rw [cfgEq]; exact { targetOk with }
  · show ColdWildcardManyBody mem (cfgWithLive c₀ (some live)) { u with size4_max := z4, size6_max := z6 }
      q.res (ups (projectUdpHistory h)) n tagged tracked refusal
    rw [cfgEq]; exact body.with_sizes z4 z6

end ColdWildcardManySizeState

#print axioms coldWildcardManyPendingSync_nil_iff
#print axioms ColdWildcardManyBody.stored

end StackGlue.Poll
