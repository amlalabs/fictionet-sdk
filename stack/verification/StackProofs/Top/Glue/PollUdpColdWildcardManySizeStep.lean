import StackProofs.Top.Glue.PollUdpColdWildcardManySizeDropUnfit

/-! # `Udp.set_sizes` with queued cold UDP wildcards, before their source check

`set_sizes` writes the limits and, when no report is owed, drops at most one
entry. The state after it is the pre-check state at the new limits. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManySizeStep

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The outcome reads no source, so it holds at any. -/
private theorem ColdWildcardManySizeOutcome.at_sources {mem : memory.Memory UM U P Rows Addr}
    {s s' : UdpState} {z4 z6 n : Usize} {tracked tracked' : List ColdWildcardTracked}
    {refusal refusal' : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {drops : List ColdWildcardManyDrop} {o4 : U32} {o6 : U128} {oa : Addr}
    (out : ColdWildcardManySizeOutcome mem
      { s with size4_max := z4, size6_max := z6, source4 := o4, source6 := o6, addresses := oa } s'
      z4 z6 n tracked refusal drops tracked' refusal') :
    ColdWildcardManySizeOutcome mem s
      { s' with source4 := s.source4, source6 := s.source6, addresses := s.addresses }
      z4 z6 n tracked refusal drops tracked' refusal' := by
  let back (u : UdpState) : UdpState :=
    { u with source4 := s.source4, source6 := s.source6, addresses := s.addresses }
  cases out with
  | occupied taken frame => exact .occupied taken (congrArg back frame)
  | allFit free fit frame => exact .allFit free fit (congrArg back frame)
  | dropped d _ lim free inside earlierFit gone report frame =>
    exact .dropped d _ lim free inside earlierFit gone report (congrArg back frame)

/-- An empty slot holds no wildcard's refusal. -/
private theorem cases_none_refusal {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal) (free : s.send_error = none) :
    ColdWildcardManyBody mem c s q ups n tagged tracked none := by
  cases refusal with
  | none => exact b
  | some w => have := b.report.1; rw [free] at this; cases this

private theorem outcome_any_refusal {mem : memory.Memory UM U P Rows Addr}
    {s s' : UdpState} {z4 z6 n : Usize} {tracked tracked' : List ColdWildcardTracked}
    {refusal before refusal' :
      Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {drops : List ColdWildcardManyDrop}
    (out : ColdWildcardManySizeOutcome mem s s' z4 z6 n tracked before drops tracked' refusal')
    (free : s.send_error = none) :
    ColdWildcardManySizeOutcome mem s s' z4 z6 n tracked refusal drops tracked' refusal' := by
  cases out with
  | occupied taken _ => exact (taken free).elim
  | allFit _ fit frame => exact .allFit free fit frame
  | dropped d _ lim _ inside earlierFit gone report frame =>
    exact .dropped d _ lim free inside earlierFit gone report frame

/-- The new sources are written; nothing queued is touched. -/
theorem ColdWildcardManyTableState.set_sources_pending
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    {v4 : U32} {v6 : U128} {addrs : Addr} {targetAddrs : UdpEffect.AddressLists}
    (st : ColdWildcardManyTableState mem c₀ facts₀ n s l h q tagged tracked refusal wcLog)
    (hReads : UdpEffect.ReadsAs mem.AddressListInst addrs targetAddrs)
    (hOk : CfgOk { cfgWithLive c₀ q.live with
      s4 := UdpEffect.source4Of v4 targetAddrs, s6 := v6, addrs := targetAddrs }) :
    ColdWildcardManyPendingSync mem c₀ facts₀ n
      { s with source4 := v4, source6 := v6, addresses := addrs }
      l h q tagged tracked refusal v4 v6 targetAddrs :=
  ⟨st.run, st.kept,
    ⟨v4, v6, addrs, s.source4, s.source6, s.addresses, targetAddrs, rfl, rfl, rfl, hReads, hOk⟩,
    rfl, rfl, rfl, .normal st.notUnfit st.body⟩

/-- One native `set_sizes`: which of its three results it was, and the pre-check
state at the new limits. The slot must not hold an `UNFIT` report; the drain
that comes first in `sync_sockets_slow` leaves it empty. -/
theorem ColdWildcardManyPendingSync.set_sizes_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {raw4 : U32} {raw6 : U128} {targetAddrs : UdpEffect.AddressLists}
    (z4 z6 : Usize) (hRows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (ps : ColdWildcardManyPendingSync mem c₀ facts₀ n s l h q tagged tracked refusal
      raw4 raw6 targetAddrs)
    (slotKnown : s.send_error = none ∨ s.send_error_at ≠ UNFIT)
    (run : Udp.set_sizes mem s z4 z6 = ok s') :
    let live : UdpLiveCfg := (UdpLiveCfg.ofCfg (cfgWithLive c₀ q.live)).withSizes z4 z6
    ∃ drops tracked' refusal',
      ColdWildcardManySizeOutcome mem s s' z4 z6 n tracked refusal drops tracked' refusal' ∧
      ColdWildcardManyPendingSync mem c₀ facts₀ n s' (l ++ [.configured (.configure live)]) h
        { q with live := some live } tagged tracked' refusal' raw4 raw6 targetAddrs := by
  intro live
  obtain ⟨p, h4, h6, ha, mode⟩ := ps.pending
  have rows := udpRowsOkOfLawful hRows
  let old : UdpState := { s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs }
  have body : ColdWildcardManyBody mem (cfgWithLive c₀ q.live) old q.res (ups (projectUdpHistory h)) n
      tagged tracked refusal := by
    cases mode with
    | normal _ b => exact b
    | unfitOrdinary _ err atUnfit _ _ _ _ =>
      exact (slotKnown.elim (fun h0 => by rw [h0] at err; cases err) fun ne => ne atUnfit).elim
    | unfitWildcard _ _ err atUnfit _ =>
      exact (slotKnown.elim (fun h0 => by rw [h0] at err; cases err) fun ne => ne atUnfit).elim
  have cfgEq : cfgWithLive c₀ (some live) = { cfgWithLive c₀ q.live with z4 := z4, z6 := z6 } := by
    cases hq : q.live <;> simp only [live, UdpLiveCfg.ofCfg, UdpLiveCfg.withSizes, cfgWithLive, hq]
  have sized := body.with_sizes z4 z6
  rw [← cfgEq] at sized
  have ran : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
      (l ++ [.configured (.configure live)]) { q with live := some live } :=
    Rfc.Runs.snoc ps.run (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.configure live))
      { q with live := some live } from rfl)
  have kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading
      (l ++ [.configured (.configure live)]) h := by
    simpa only [List.append_nil] using
      kept_append_retained_events (step := []) ps.kept ⟨_, ran⟩ rfl rfl .nil .nil
  have targetOk : CfgOk { cfgWithLive c₀ (some live) with
      s4 := UdpEffect.source4Of p.raw4 p.targetAddrs, s6 := p.raw6, addrs := p.targetAddrs } := by
    rw [cfgEq]; exact { p.targetOk with }
  have sources : s = { s with source4 := p.raw4, source6 := p.raw6, addresses := p.rawAddrs } := by
    rw [← p.src4Eq, ← p.src6Eq, ← p.addrsEq]
  cases hErr : s.send_error with
  | some why =>
    obtain rfl := (set_sizes_exact mem (u := s) body.count run).2 (by rw [hErr]; simp)
    exact ⟨_, _, _, .occupied (by rw [hErr]; simp) rfl, ran, kept,
      ⟨p.raw4, p.raw6, p.rawAddrs, p.old4, p.old6, p.oldAddrs, p.targetAddrs, p.src4Eq, p.src6Eq,
        p.addrsEq, p.readsTarget, targetOk⟩, h4, h6, ha, .normal slotKnown sized⟩
  | none =>
    have drop : Udp.drop_unfit mem { s with size4_max := z4, size6_max := z6 } = ok s' := by
      unfold Udp.set_sizes at run; simpa [hErr] using run
    rw [sources] at drop
    obtain ⟨old', dropOld, next, o4, o6, oa⟩ := udp_drop_unfit_sources_commute mem
      (u := { old with size4_max := z4, size6_max := z6 }) drop
    obtain ⟨drops, tracked', refusal', outcome, mode'⟩ := ColdWildcardManyBody.drop_unfit_step rows
      (s := { old with size4_max := z4, size6_max := z6 }) hErr
      (cases_none_refusal sized hErr) dropOld
    have back : { s' with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs } = old' := by
      rw [next]; exact udp_restore_sources o4 o6 oa
    refine ⟨drops, tracked', refusal', ?_, ran, kept,
      ⟨p.raw4, p.raw6, p.rawAddrs, p.old4, p.old6, p.oldAddrs, p.targetAddrs,
        by rw [next], by rw [next], by rw [next], p.readsTarget, targetOk⟩, h4, h6, ha,
      by rw [back]; exact mode'⟩
    rw [next, ← p.src4Eq, ← p.src6Eq, ← p.addrsEq]
    exact outcome_any_refusal (ColdWildcardManySizeOutcome.at_sources outcome) hErr

end ColdWildcardManySizeStep

#print axioms ColdWildcardManyTableState.set_sources_pending
#print axioms ColdWildcardManyPendingSync.set_sizes_step

end StackGlue.Poll
