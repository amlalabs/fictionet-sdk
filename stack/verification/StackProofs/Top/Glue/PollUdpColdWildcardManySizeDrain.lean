import StackProofs.Top.Glue.PollUdpColdWildcardManySizePull

/-! # Draining the owed send errors with queued cold UDP wildcards

`ColdWildcardManyPendingSync.drain_send_errors_ordered` runs the pulls native
code makes until its `send_error` slot is empty: every report in order and whose
it was, every entry dropped on the way, and the pre-check state at the end. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManySizeDrain

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- One pull of the owed report in the pre-check state. -/
theorem ColdWildcardManyPendingSync.pull_report_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {raw4 : U32} {raw6 : U128} {targetAddrs : UdpEffect.AddressLists}
    {why : Nr} {now : U64} {p : layer.Pulled Ab}
    (hRows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (phases : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld)
    (ps : ColdWildcardManyPendingSync mem c₀ facts₀ n u l h q tagged tracked refusal
      raw4 raw6 targetAddrs)
    (owed : u.send_error = some why)
    (run : (UdpTakes mem).pull u now = ok (p, u')) :
    ∃ report es q' tagged' tracked' refusal' drops,
      p = .Up report ∧ coldWildcardOwed u refusal = [(report, refusal.map Prod.fst)] ∧
      coldWildcardOwed u' refusal' = drops.map (fun d => (d.report, d.occ)) ∧
      ColdWildcardDrops mem u.size4_max u.size6_max u.rows tracked drops u'.rows tracked' ∧
      u' = { u with
        rows := u'.rows, send_error := u'.send_error, send_error_at := u'.send_error_at } ∧
      ColdWildcardManyPendingSync mem c₀ facts₀ n u' (l ++ es)
        (h ++ pullHistoryOfReports (coldWildcardOrdinaryReports (coldWildcardOwed u refusal)))
        q' tagged' tracked' refusal' raw4 raw6 targetAddrs ∧
      (u'.send_error = none → q'.res.ReportSlotSound) ∧ q'.live = q.live ∧
      (refusal.isSome → (∀ d ∈ drops, d.occ.isSome) → es = [] ∧ q' = q ∧ tagged' = tagged) := by
  obtain ⟨src, h4, h6, ha, mode⟩ := ps.pending
  have split := udp_eq_with_sources (o4 := src.old4) (o6 := src.old6) (oa := src.oldAddrs)
    src.src4Eq src.src6Eq src.addrsEq
  have runOld := run
  rw [split] at runOld
  obtain ⟨old', pullOld, next, o4, o6, oa⟩ := udp_pull_error_sources_commute mem
    (u := { u with source4 := src.old4, source6 := src.old6, addresses := src.oldAddrs }) owed runOld
  have back : { u' with source4 := src.old4, source6 := src.old6, addresses := src.oldAddrs } = old' := by
    rw [next]; exact udp_restore_sources o4 o6 oa
  obtain ⟨report, es₁, q₁, tagged₁, hp, hOwed, live₁, stay₁, es₂, q₂, tagged₂, tracked', refusal', drops,
    live₂, ran, kept, gone, frame, owed', mode', sound, stay₂⟩ :=
    mode.pull_report (udpRowsOkOfLawful hRows) hSendFacts phases ps.run ps.kept owed pullOld
  rw [← back] at gone frame owed' mode' sound
  refine ⟨report, es₁ ++ es₂, q₂, tagged₂, tracked', refusal', drops, hp, hOwed, owed', gone, ?_,
    ⟨by rw [← List.append_assoc]; exact ran, by rw [← List.append_assoc]; exact kept,
      ⟨src.raw4, src.raw6, src.rawAddrs, src.old4, src.old6, src.oldAddrs, src.targetAddrs,
        by rw [next], by rw [next], by rw [next], src.readsTarget,
        by rw [live₂, live₁]; exact src.targetOk⟩, h4, h6, ha, mode'⟩,
    sound, live₂.trans live₁, fun hSome all => ?_⟩
  · have s4 : u'.source4 = u.source4 := by rw [next]; exact src.src4Eq.symm
    have s6 : u'.source6 = u.source6 := by rw [next]; exact src.src6Eq.symm
    have sa : u'.addresses = u.addresses := by rw [next]; exact src.addrsEq.symm
    let onto : UdpState → UdpState := fun v =>
      { v with source4 := u.source4, source6 := u.source6, addresses := u.addresses }
    have onto_self : ∀ v : UdpState, v.source4 = u.source4 → v.source6 = u.source6 →
        v.addresses = u.addresses → v = onto v := by
      intro v h₁ h₂ h₃
      dsimp only [onto]
      rw [← h₁, ← h₂, ← h₃]
    exact (onto_self u' s4 s6 sa).trans (congrArg onto frame)
  · obtain ⟨rfl, rfl, rfl⟩ := stay₁ hSome
    obtain ⟨rfl, rfl, rfl⟩ := stay₂ all
    exact ⟨rfl, rfl, rfl⟩

/-- A tracker left by native drops keeps its phase. -/
theorem ColdWildcardDrops.phases {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked')
    (phases : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld) :
    ∀ t ∈ tracked', t.phase = .unchecked ∨ t.phase = .syncedHeld := fun t ht => by
  rw [gone.tracked_eq] at ht
  have old := phases _ (mem_coldWildcardAfterDrops.mp ht)
  exact old

/-- The native drain: `reports` are its answers in order, the first for what the
slot held, then one for each entry dropped on the way. The ordinary history gains
the ordinary reports only, and when every report is a wildcard's the ordinary run
does not move. -/
theorem ColdWildcardManyPendingSync.drain_send_errors_ordered
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u final : UdpState} {now : U64} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {raw4 : U32} {raw6 : U128} {targetAddrs : UdpEffect.AddressLists}
    (hRows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (hPhase : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld)
    (ps : ColdWildcardManyPendingSync mem c₀ facts₀ n u l h q tagged tracked refusal
      raw4 raw6 targetAddrs)
    (hSlot : u.send_error = none → q.res.ReportSlotSound)
    (drain : UdpSendErrorDrain mem now u final) :
    ∃ es q' tagged' tracked' drops,
      let reports := coldWildcardOwed u refusal ++ drops.map fun d => (d.report, d.occ)
      UdpSendErrorDrainReports mem now u final (reports.map Prod.fst) ∧
      ColdWildcardDrops mem u.size4_max u.size6_max u.rows tracked drops final.rows tracked' ∧
      final = { u with rows := final.rows, send_error := none, send_error_at := final.send_error_at } ∧
      ColdWildcardManyPendingSync mem c₀ facts₀ n final (l ++ es)
        (h ++ pullHistoryOfReports (coldWildcardOrdinaryReports reports)) q' tagged' tracked' none
        raw4 raw6 targetAddrs ∧
      q'.res.ReportSlotSound ∧ q'.live = q.live ∧
      ((∀ r ∈ reports, r.2.isSome) → es = [] ∧ q' = q ∧ tagged' = tagged) := by
  induction drain generalizing l h q tagged tracked refusal with
  | @done u free =>
    have none_ : coldWildcardOwed u refusal = [] := by simp [coldWildcardOwed, free]
    obtain rfl : refusal = none := by
      obtain ⟨p, _, _, _, mode⟩ := ps.pending
      cases refusal with
      | none => rfl
      | some w =>
        cases mode with
        | normal _ b => have := b.report.1; rw [free] at this; cases this
        | unfitWildcard _ _ err _ _ => rw [free] at err; cases err
    refine ⟨[], q, tagged, tracked, [], ?_⟩
    rw [none_]
    exact ⟨.done free, .nil _ _, by rw [← free],
      by simpa [coldWildcardOrdinaryReports, pullHistoryOfReports] using ps,
      hSlot free, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | @step u mid final why had owed once rest ih =>
    obtain ⟨p, pull⟩ := pull_once_to_pull mem once
    obtain ⟨report, es₁, q₁, tagged₁, tracked₁, refusal₁, drops₁, rfl, hOwed, owed₁, gone₁, frame₁,
      ps₁, sound₁, live₁, stay₁⟩ := ps.pull_report_step hRows hSendFacts hPhase owed pull
    obtain ⟨es₂, q₂, tagged₂, tracked₂, drops₂, reports₂, gone₂, frame₂, ps₂, sound₂, live₂, stay₂⟩ :=
      ih (gone₁.phases hPhase) ps₁ sound₁
    have z4 : mid.size4_max = u.size4_max := by rw [frame₁]
    have z6 : mid.size6_max = u.size6_max := by rw [frame₁]
    have all_ : coldWildcardOwed u refusal ++ (drops₁ ++ drops₂).map (fun d => (d.report, d.occ)) =
        coldWildcardOwed u refusal ++
          (coldWildcardOwed mid refusal₁ ++ drops₂.map fun d => (d.report, d.occ)) := by
      rw [List.map_append, owed₁]
    refine ⟨es₁ ++ es₂, q₂, tagged₂, tracked₂, drops₁ ++ drops₂, ?_⟩
    dsimp only
    rw [all_]
    refine ⟨?_, gone₁.append (z4 ▸ z6 ▸ gone₂), ?_, ?_, sound₂, live₂.trans live₁, fun all => ?_⟩
    · rw [List.map_append]
      by_cases atUnfit : u.send_error_at = UNFIT
      · have hReport : coldWildcardOwed u refusal = [(.Sent (.Refused .DoesNotFit), refusal.map Prod.fst)] := by
          simp [coldWildcardOwed, owed, atUnfit]
        obtain rfl := (Prod.mk.inj (List.cons.inj (hOwed.symm.trans hReport)).1).1
        rw [hReport]
        exact .unfit owed atUnfit once pull reports₂
      · have hReport : coldWildcardOwed u refusal =
            [(.IpResult (some u.send_error_at) (.Refused why), refusal.map Prod.fst)] := by
          simp [coldWildcardOwed, owed, atUnfit]
        obtain rfl := (Prod.mk.inj (List.cons.inj (hOwed.symm.trans hReport)).1).1
        rw [hReport]
        exact .ipRefusal owed atUnfit once pull reports₂
    · rw [frame₁] at frame₂; exact frame₂
    · simpa only [coldWildcardOrdinaryReports, pullHistoryOfReports, List.filter_append,
        List.map_append, List.flatMap_append, List.append_assoc] using ps₂
    · obtain ⟨rfl, rfl, rfl⟩ := stay₂ fun r hr => all r (List.mem_append_right _ hr)
      have hSome : refusal.isSome := by
        have := all (report, refusal.map Prod.fst) (by rw [hOwed]; simp)
        simpa using this
      obtain ⟨rfl, rfl, rfl⟩ := stay₁ hSome fun d hd =>
        all (d.report, d.occ) (List.mem_append_right _ (List.mem_append_left _ (by
          rw [owed₁]; exact List.mem_map.mpr ⟨d, hd, rfl⟩)))
      exact ⟨rfl, rfl, rfl⟩

end ColdWildcardManySizeDrain

#print axioms ColdWildcardManyPendingSync.pull_report_step
#print axioms ColdWildcardManyPendingSync.drain_send_errors_ordered

end StackGlue.Poll
