import StackProofs.Top.Glue.PollUdpColdWildcardManySizeStep
import StackProofs.Top.Glue.PollUdpColdWildcardManySizeDrain

/-! # `Udp.set_sizes` and its drain, ready for the source check

`Udp.check_sources` starts from `ColdWildcardManyRel` at the sources from before
the new ones were written, with the limits already new. The state after
`set_sizes` and its drain is that relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManySizeReady

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- With the `send_error` slot empty, the pre-check state is the many-wildcard
relation at the old sources and the limits `u` has now. The new addresses read
as `targetAddrs`, and the configuration the check installs is valid. -/
theorem ColdWildcardManyPendingSync.check_ready
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {raw4 : U32} {raw6 : U128} {targetAddrs : UdpEffect.AddressLists}
    (ps : ColdWildcardManyPendingSync mem c₀ facts₀ n u l h q tagged tracked refusal
      raw4 raw6 targetAddrs)
    (free : u.send_error = none) (slotSound : q.res.ReportSlotSound)
    (wcLog : List ColdWildcardEvent) :
    (∃ old4 old6 oldAddrs, ColdWildcardManyRel mem c₀ facts₀ n
      { u with source4 := old4, source6 := old6, addresses := oldAddrs } l h tracked refusal wcLog) ∧
    UdpEffect.ReadsAs mem.AddressListInst u.addresses targetAddrs ∧
    CfgOk (cfgWithLive c₀ (some
      { s4 := UdpEffect.source4Of u.source4 targetAddrs, s6 := u.source6, addrs := targetAddrs
        z4 := u.size4_max, z6 := u.size6_max })) := by
  obtain ⟨p, _, _, rfl, mode⟩ := ps.pending
  refine ⟨⟨p.old4, p.old6, p.oldAddrs, q, tagged, ps.run, ps.kept, Or.inl free, ?_, slotSound⟩,
    by rw [p.addrsEq]; exact p.readsTarget, ?_⟩
  · cases mode with
    | normal _ body => exact body
    | unfitOrdinary _ err _ _ _ _ _ => rw [free] at err; cases err
    | unfitWildcard _ _ err _ _ => rw [free] at err; cases err
  · have ok_ := p.targetOk
    rw [p.src4Eq, p.src6Eq]
    cases hq : q.live <;> rw [hq] at ok_ <;> exact { ok_ with }

/-- `set_sizes` with nothing owed, and the drain after it: from the relation at
the old sources to the relation at the old sources with the new limits. `drops`
are all the entries that went, and the drain reports each of them in order. -/
theorem coldWildcardMany_set_sizes_drain
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s sized final : UdpState} {old4 : U32} {old6 : U128} {oldAddrs : Addr} {z4 z6 : Usize}
    {now : U64} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {a : UdpEffect.AddressLists}
    (hRows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (hPhase : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld)
    (rel : ColdWildcardManyRel mem c₀ facts₀ n
      { s with source4 := old4, source6 := old6, addresses := oldAddrs } l h tracked refusal wcLog)
    (reads : UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (installedOk : CfgOk (cfgWithLive c₀ (some
      { s4 := UdpEffect.source4Of s.source4 a, s6 := s.source6, addrs := a, z4 := z4, z6 := z6 })))
    (free : s.send_error = none)
    (run : Udp.set_sizes mem s z4 z6 = ok sized)
    (drain : UdpSendErrorDrain mem now sized final) :
    ∃ es tracked' drops,
      UdpSendErrorDrainReports mem now sized final (drops.map (·.report)) ∧
      ColdWildcardDrops mem z4 z6 s.rows tracked drops final.rows tracked' ∧
      final = { s with
        size4_max := z4, size6_max := z6, rows := final.rows, send_error_at := final.send_error_at } ∧
      (∃ old4' old6' oldAddrs', ColdWildcardManyRel mem c₀ facts₀ n
        { final with source4 := old4', source6 := old6', addresses := oldAddrs' } (l ++ es)
        (h ++ pullHistoryOfReports
          (coldWildcardOrdinaryReports (drops.map fun d => (d.report, d.occ)))) tracked' none wcLog) ∧
      UdpEffect.ReadsAs mem.AddressListInst final.addresses a ∧
      CfgOk (cfgWithLive c₀ (some
        { s4 := UdpEffect.source4Of final.source4 a, s6 := final.source6, addrs := a
          z4 := final.size4_max, z6 := final.size6_max })) := by
  obtain ⟨q, tagged, st⟩ := rel
  have targetOk : CfgOk { cfgWithLive c₀ q.live with
      s4 := UdpEffect.source4Of s.source4 a, s6 := s.source6, addrs := a } := by
    cases hq : q.live <;> exact { installedOk with }
  have ps := st.set_sources_pending reads targetOk
  obtain ⟨first, tracked₁, refusal₁, outcome, ps₁⟩ :=
    ps.set_sizes_step z4 z6 hRows (Or.inl free) run
  have gone : ColdWildcardDrops mem z4 z6 s.rows tracked first sized.rows tracked₁ ∧
      coldWildcardOwed sized refusal₁ = first.map (fun d => (d.report, d.occ)) ∧
      sized = { s with size4_max := z4, size6_max := z6, rows := sized.rows
                       send_error := sized.send_error, send_error_at := sized.send_error_at } := by
    cases outcome with
    | occupied taken _ => exact (taken free).elim
    | allFit _ _ frame =>
      have same_ : sized = { s with size4_max := z4, size6_max := z6 } := frame
      subst same_
      exact ⟨.nil _ _, by simp [coldWildcardOwed, free], rfl⟩
    | dropped d _ lim _ _ _ one report frame =>
      have hErr : sized.send_error = some (.TooLarge lim) := by rw [frame]
      have hAt : sized.send_error_at = UNFIT := by rw [frame]
      refine ⟨.cons one (.nil _ _), ?_, by rw [hErr, hAt]; exact frame⟩
      simp only [coldWildcardOwed, hErr, hAt, ↓reduceIte, List.map_cons, List.map_nil, report]
      cases d.occ <;> rfl
  obtain ⟨gone₁, owed₁, frame₁⟩ := gone
  have z4Eq : sized.size4_max = z4 := by rw [frame₁]
  have z6Eq : sized.size6_max = z6 := by rw [frame₁]
  obtain ⟨es, q', tagged', tracked', later, reports, gone₂, frame₂, ps₂, sound, _, _⟩ :=
    ps₁.drain_send_errors_ordered hRows hSendFacts (gone₁.phases hPhase) (fun _ => st.slotSound) drain
  have all_ : coldWildcardOwed sized refusal₁ ++ later.map (fun d => (d.report, d.occ)) =
      (first ++ later).map fun d => (d.report, d.occ) := by rw [List.map_append, owed₁]
  rw [all_] at reports ps₂
  rw [z4Eq, z6Eq] at gone₂
  have ready := ps₂.check_ready (by rw [frame₂]) sound wcLog
  rw [List.append_assoc] at ready
  refine ⟨_, tracked', first ++ later, ?_, gone₁.append gone₂, ?_, ready⟩
  · rw [List.map_map] at reports; exact reports
  · rw [frame₁] at frame₂; rw [free]; exact frame₂

/-- With nothing tracked, every drop is an ordinary packet. -/
theorem ColdWildcardDrops.none_tracked {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked' : List ColdWildcardTracked} {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows [] drops rows' tracked') :
    tracked' = [] ∧ ∀ d ∈ drops, d.occ = none := by
  refine ⟨gone.tracked_eq, fun d hd => ?_⟩
  have here : d.occ ∈ (coldWildcardDropsAt drops d.slot).map (·.occ) :=
    List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, by simp⟩, rfl⟩
  rw [gone.occs d.slot] at here
  obtain ⟨_, _, h⟩ := List.mem_map.mp here
  exact h.symm

/-- With nothing tracked, `set_sizes` and its drain take the ordinary retained
relation to itself, and the history gains every report. -/
theorem coldWildcardMany_set_sizes_drain_none
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s sized final : UdpState} {old4 : U32} {old6 : U128} {oldAddrs : Addr} {z4 z6 : Usize}
    {now : U64} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {a : UdpEffect.AddressLists}
    (hRows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (rel : RetainedUdpBundleRel mem c₀ facts₀ n
      { s with source4 := old4, source6 := old6, addresses := oldAddrs } l h)
    (reads : UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (installedOk : CfgOk (cfgWithLive c₀ (some
      { s4 := UdpEffect.source4Of s.source4 a, s6 := s.source6, addrs := a, z4 := z4, z6 := z6 })))
    (free : s.send_error = none)
    (run : Udp.set_sizes mem s z4 z6 = ok sized)
    (drain : UdpSendErrorDrain mem now sized final) :
    ∃ es reports old4' old6' oldAddrs', UdpSendErrorDrainReports mem now sized final reports ∧
      RetainedUdpBundleRel mem c₀ facts₀ n
        { final with source4 := old4', source6 := old6', addresses := oldAddrs' } (l ++ es)
        (h ++ pullHistoryOfReports reports) := by
  obtain ⟨es, tracked', drops, reports, gone, _, ⟨old4', old6', oldAddrs', rel'⟩, _⟩ :=
    coldWildcardMany_set_sizes_drain hRows hSendFacts (by simp)
      (coldWildcardMany_nil_iff (wcLog := []).mpr rel) reads installedOk free run drain
  obtain ⟨rfl, ordinary⟩ := gone.none_tracked
  have all_ : coldWildcardOrdinaryReports (drops.map fun d => (d.report, d.occ)) =
      drops.map (·.report) := by
    unfold coldWildcardOrdinaryReports
    rw [List.filter_eq_self.mpr fun r hr => ?_, List.map_map]
    · rfl
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
      simp [ordinary d hd]
  rw [all_] at rel'
  exact ⟨es, _, old4', old6', oldAddrs', reports, coldWildcardMany_nil_iff.mp rel'⟩

end ColdWildcardManySizeReady

#print axioms ColdWildcardManyPendingSync.check_ready
#print axioms coldWildcardMany_set_sizes_drain
#print axioms ColdWildcardDrops.none_tracked
#print axioms coldWildcardMany_set_sizes_drain_none

end StackGlue.Poll
