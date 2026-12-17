import StackProofs.Top.Glue.PollUdpColdWildcardSizeMode

/-! # Cold UDP wildcard pending-source staging and ordered send-error drain

Lifts `Udp.set_sizes` and ordered `UdpSendErrorDrain` (`UdpSendErrorDrainReports`)
through a single tracked cold wildcard occurrence in `.pendingCheck` mode:
- ordinary unfit and IP-refusal drains advance the ordinary retained history
  (`pullHistoryOfReports`) while preserving the tracked wildcard occurrence
  (shifting `pos` if an ordinary entry ahead on `occ.slot` is popped);
- if `drop_unfit` pops the tracked cold wildcard itself at `(occ.slot, 0)`,
  native `Udp.pull` emits the exact lower report `.Sent (.Refused .DoesNotFit)`
  into `reports` (recorded at its exact native position, distinct from public
  `UdpSockets.send_slice`'s `TooLarge` error and with zero fabricated `Udp.call .Send`
  in the ordinary retained history) and hands the table directly into
  `RetainedUdpSyncRel`, where the remainder of the drain runs via
  `RetainedUdpSyncRel.drain_send_errors_ordered`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardDrainOrdered

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
private abbrev uRowsWcD (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Pending-source wrapper for `ColdWildcardSizeMode` during `sync_sockets_slow`
between `set_sources` and `check_sources`. -/
structure ColdWildcardPendingSync (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (u : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend))
    (occ : ColdWildcardOccurrence) (pos : Nat) (phase : ColdWildcardPhase)
    (raw4 : U32) (raw6 : U128) (targetAddrs : UdpEffect.AddressLists) : Prop where
  run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q
  kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h
  pending : ∃ pend : PendingSourceCheck mem c₀ u q,
    pend.raw4 = raw4 ∧ pend.raw6 = raw6 ∧ pend.targetAddrs = targetAddrs ∧
    ColdWildcardSizeMode mem (cfgWithLive c₀ q.live)
      { u with source4 := pend.old4, source6 := pend.old6, addresses := pend.oldAddrs }
      q.res (ups (projectUdpHistory h)) n tagged occ pos phase

private theorem rewrap_cold_size_mode_sources
    {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {u : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (sm : ColdWildcardSizeMode mem c u q ups n tagged occ pos phase)
    {v4 : U32} {v6 : U128} {ad : Addr}
    (h4 : v4 = c.s4) (h6 : v6 = c.s6) (ha : UdpEffect.ReadsAs mem.AddressListInst ad c.addrs) :
    ColdWildcardSizeMode mem c { u with source4 := v4, source6 := v6, addresses := ad }
      q ups n tagged occ pos phase := by
  have hSwap : ∀ (u0 : UdpState),
      ({ ({ u0 with source4 := v4, source6 := v6, addresses := ad } : UdpState) with send_error := none } : UdpState) =
      { ({ u0 with send_error := none } : UdpState) with source4 := v4, source6 := v6, addresses := ad } := by
    intro u0; cases u0; rfl
  cases sm with
  | normal hN b => exact .normal hN (b.with_sources hPhase h4 h6 ha)
  | unfitOrdinary st hE hA hI hAg hQm b =>
    exact .unfitOrdinary st hE hA hI hAg hQm (by rw [hSwap]; exact b.with_sources hPhase h4 h6 ha)
  | unfitWildcard lim hP hE hA hI b =>
    exact .unfitWildcard lim hP hE hA hI (by
      rw [hSwap]
      exact { b with config := ⟨h4, h6, b.config.size4_max, b.config.size6_max, ha, b.config.send_error, b.config.cfg_ok⟩ })

/-- Stage raw `(v4, v6, addrs)` onto a `ColdWildcardTableState` (in `.unchecked`
or `.syncedHeld`) entering `ColdWildcardPendingSync`. -/
theorem ColdWildcardTableState.set_sources_pending
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {wcLog : List ColdWildcardEvent}
    {v4 : U32} {v6 : U128} {addrs : Addr} {targetAddrs : UdpEffect.AddressLists}
    (st : ColdWildcardTableState mem c₀ facts₀ n s l h q tagged occ pos phase wcLog)
    (hReads : UdpEffect.ReadsAs mem.AddressListInst addrs targetAddrs)
    (hOk : CfgOk { cfgWithLive c₀ q.live with s4 := UdpEffect.source4Of v4 targetAddrs, s6 := v6, addrs := targetAddrs }) :
    ColdWildcardPendingSync mem c₀ facts₀ n
      { s with source4 := v4, source6 := v6, addresses := addrs }
      l h q tagged occ pos phase v4 v6 targetAddrs := by
  let p : PendingSourceCheck mem c₀ { s with source4 := v4, source6 := v6, addresses := addrs } q :=
    ⟨v4, v6, addrs, s.source4, s.source6, s.addresses, targetAddrs, rfl, rfl, rfl, hReads, hOk⟩
  have hRest : ({ ({ s with source4 := v4, source6 := v6, addresses := addrs } : UdpState) with
      source4 := s.source4, source6 := s.source6, addresses := s.addresses } : UdpState) = s := by
    cases s; rfl
  exact ⟨st.run, st.kept, p, rfl, rfl, rfl, by rw [hRest]; exact .normal st.notUnfit st.body⟩

/-- Exact `Udp.set_sizes` step on `ColdWildcardPendingSync` (with `s.send_error = none`),
updating `z4/z6` and running `ColdWildcardBody.drop_unfit_mode`. -/
theorem ColdWildcardPendingSync.set_sizes_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {raw4 : U32} {raw6 : U128} {targetAddrs : UdpEffect.AddressLists}
    (z4 z6 : Usize) (rows : RowsOk (uRowsWcD mem))
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (ps : ColdWildcardPendingSync mem c₀ facts₀ n s l h q tagged occ pos phase raw4 raw6 targetAddrs)
    (hNoErr : s.send_error = none)
    (run : Udp.set_sizes mem s z4 z6 = ok s') :
    let lvNew : UdpLiveCfg := (UdpLiveCfg.ofCfg (cfgWithLive c₀ q.live)).withSizes z4 z6
    let ev : RetainedUdpEvent := .configured (.configure lvNew)
    ∃ pos', pos' ≤ pos ∧
      ColdWildcardPendingSync mem c₀ facts₀ n s' (l ++ [ev]) h { q with live := some lvNew }
        tagged occ pos' phase raw4 raw6 targetAddrs := by
  intro lvNew ev
  obtain ⟨p, raw4Eq, raw6Eq, targetEq, pendingMode⟩ := ps.pending
  have hBodyOld : ColdWildcardBody mem (cfgWithLive c₀ q.live)
      { s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs }
      q.res (ups (projectUdpHistory h)) n tagged occ pos phase := by
    cases pendingMode with
    | normal _ b => exact b
    | unfitOrdinary _ err _ _ _ _ _ => rw [hNoErr] at err; cases err
    | unfitWildcard _ _ err _ _ _ => rw [hNoErr] at err; cases err
  have hDrop : Udp.drop_unfit mem { s with size4_max := z4, size6_max := z6 } = ok s' := by
    unfold Udp.set_sizes at run
    simpa [hNoErr] using run
  have hSrcEq := udp_eq_with_sources (o4 := p.old4) (o6 := p.old6) (oa := p.oldAddrs)
    p.src4Eq p.src6Eq p.addrsEq
  have hDropWithOld : Udp.drop_unfit mem
      { ({ s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs } : UdpState) with
        size4_max := z4, size6_max := z6, source4 := p.raw4, source6 := p.raw6, addresses := p.rawAddrs } =
      ok s' := by
    have hEq :
        ({ ({ s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs } : UdpState) with
          size4_max := z4, size6_max := z6, source4 := p.raw4, source6 := p.raw6, addresses := p.rawAddrs } : UdpState) =
        { s with size4_max := z4, size6_max := z6 } := by
      cases s; simp only [← p.src4Eq, ← p.src6Eq, ← p.addrsEq]
    rw [hEq]; exact hDrop
  obtain ⟨uOld', hDropOld, hs'Eq, h4o, h6o, hao⟩ :=
    udp_drop_unfit_sources_commute mem
      (u := { ({ s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs } : UdpState) with
        size4_max := z4, size6_max := z6 }) hDropWithOld
  have hCfgEq : cfgWithLive c₀ (some lvNew) = { cfgWithLive c₀ q.live with z4 := z4, z6 := z6 } := by
    cases hql : q.live <;> simp only [lvNew, UdpLiveCfg.ofCfg, UdpLiveCfg.withSizes, cfgWithLive, hql]
  have hBodySized : ColdWildcardBody mem (cfgWithLive c₀ (some lvNew))
      { ({ s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs } : UdpState) with
        size4_max := z4, size6_max := z6 }
      q.res (ups (projectUdpHistory h)) n tagged occ pos phase := by
    rw [hCfgEq]; exact hBodyOld.with_sizes hPhase z4 z6
  let sized : UdpState := { ({ s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs } : UdpState) with
    size4_max := z4, size6_max := z6 }
  have noErrorSized : sized.send_error = none := hNoErr
  obtain ⟨pos', hPosLe, modeOld', _⟩ := hBodySized.drop_unfit_mode rows hPhase noErrorSized hDropOld
  have hRest' : { s' with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs } = uOld' := by
    rw [hs'Eq]; exact udp_restore_sources h4o h6o hao
  have hRun' : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ [ev])
      { q with live := some lvNew } :=
    Rfc.Runs.snoc ps.run
      (show RetainedUdpEvent.step facts₀ c₀ q ev { q with live := some lvNew } from rfl)
  have hKept' : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [ev]) h := by
    simpa only [List.append_nil] using
      kept_append_retained_events (step := []) ps.kept ⟨_, hRun'⟩ rfl rfl .nil .nil
  have hOk' : CfgOk { cfgWithLive c₀ (some lvNew) with
      s4 := UdpEffect.source4Of p.raw4 p.targetAddrs, s6 := p.raw6, addrs := p.targetAddrs } := by
    rw [hCfgEq]
    exact { p.targetOk with }
  let p' : PendingSourceCheck mem c₀ s' { q with live := some lvNew } :=
    ⟨p.raw4, p.raw6, p.rawAddrs, p.old4, p.old6, p.oldAddrs, p.targetAddrs,
      by rw [hs'Eq], by rw [hs'Eq], by rw [hs'Eq], p.readsTarget, hOk'⟩
  exact ⟨pos', hPosLe, ⟨hRun', hKept', p', raw4Eq, raw6Eq, targetEq, by rw [hRest']; exact modeOld'⟩⟩

/-- Outcome of draining pending UDP send errors (`UdpSendErrorDrain`) starting
from `ColdWildcardPendingSync`: either the tracked wildcard survives at some
`pos' ≤ pos`, or `drop_unfit` dropped the tracked wildcard and native `Udp.pull`
emitted `.Sent (.Refused .DoesNotFit)` at its exact position in `reports`,
handing the table directly into `RetainedUdpSyncRel`! -/
inductive ColdWildcardDrainOutcome (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (final : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem) (live0 : Option UdpLiveCfg)
    (occ : ColdWildcardOccurrence) (pos : Nat) (phase : ColdWildcardPhase)
    (raw4 : U32) (raw6 : U128) (targetAddrs : UdpEffect.AddressLists)
    (reports : List Ab) : Prop where
  | survived (es : List RetainedUdpEvent) (q' : RunWithConfig)
      (tagged' : List (Usize × Udp.Host.PendingSend)) (pos' : Nat)
      (posLe : pos' ≤ pos)
      (ps' : ColdWildcardPendingSync mem c₀ facts₀ n final (l ++ es)
        (h ++ pullHistoryOfReports reports) q' tagged' occ pos' phase raw4 raw6 targetAddrs)
      (noError : final.send_error = none)
      (slotSound : q'.res.ReportSlotSound)
      (liveEq : q'.live = live0)
  | droppedWildcard (es : List RetainedUdpEvent) (q' : RunWithConfig)
      (tagged' : List (Usize × Udp.Host.PendingSend))
      (repBefore repAfter : List Ab)
      (reportsSplit : reports = repBefore ++ .Sent (.Refused .DoesNotFit) :: repAfter)
      (rel' : RetainedUdpSyncRel mem c₀ facts₀ n final (l ++ es)
        (h ++ pullHistoryOfReports (repBefore ++ repAfter)) q' tagged')
      (pend' : HasRetainedPendingSources mem c₀ final q'
        (ups (projectUdpHistory (h ++ pullHistoryOfReports (repBefore ++ repAfter)))) n tagged'
        raw4 raw6 targetAddrs)
      (noError : final.send_error = none)
      (slotSound : q'.res.ReportSlotSound)

/-- One `Udp.pull` step on `ColdWildcardPendingSync` when `s.send_error = some why`
and `s.send_error_at = UNFIT`: either pops an ordinary staged `TooLarge` error
(preserving `ColdWildcardPendingSync`), or pops the staged wildcard `TooLarge`
error (emitting `.Sent (.Refused .DoesNotFit)` and entering `RetainedUdpSyncRel`!). -/
private theorem ColdWildcardPendingSync.pull_unfit_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {raw4 : U32} {raw6 : U128} {targetAddrs : UdpEffect.AddressLists}
    {now : U64} {p : layer.Pulled Ab} {why : Nr}
    (rows : RowsOk (uRowsWcD mem)) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (ps : ColdWildcardPendingSync mem c₀ facts₀ n s l h q tagged occ pos phase raw4 raw6 targetAddrs)
    (hErr : s.send_error = some why) (hUnfit : s.send_error_at = UNFIT)
    (run : (UdpTakes mem).pull s now = ok (p, s')) :
    p = .Up (.Sent (.Refused .DoesNotFit)) ∧
    ((∃ es q' tagged' pos',
        pos' ≤ pos ∧ q'.live = q.live ∧
        ColdWildcardPendingSync mem c₀ facts₀ n s' (l ++ es)
          (h ++ [.above (.call (.inr ())), .up (.answer (.inr p))]) q' tagged' occ pos' phase
          raw4 raw6 targetAddrs ∧
        (s'.send_error = none → q'.res.ReportSlotSound)) ∨
     (∃ es q' tagged',
        q'.live = q.live ∧
        RetainedUdpSyncRel mem c₀ facts₀ n s' (l ++ es) h q' tagged' ∧
        HasRetainedPendingSources mem c₀ s' q' (ups (projectUdpHistory h)) n tagged'
          raw4 raw6 targetAddrs ∧
        (s'.send_error = none → q'.res.ReportSlotSound))) := by
  obtain ⟨pSrc, raw4Eq, raw6Eq, targetEq, pendingMode⟩ := ps.pending
  let old : UdpState := { s with source4 := pSrc.old4, source6 := pSrc.old6, addresses := pSrc.oldAddrs }
  have oldError : old.send_error = some _ := hErr
  have hsEq := udp_eq_with_sources (o4 := pSrc.old4) (o6 := pSrc.old6) (oa := pSrc.oldAddrs)
    pSrc.src4Eq pSrc.src6Eq pSrc.addrsEq
  have hrun' := run; rw [hsEq] at hrun'
  obtain ⟨sOld', hpullOld, hs'Eq, h4o, h6o, hao⟩ :=
    udp_pull_error_sources_commute mem
      (u := { s with source4 := pSrc.old4, source6 := pSrc.old6, addresses := pSrc.oldAddrs }) hErr hrun'
  have hRest' : { s' with source4 := pSrc.old4, source6 := pSrc.old6, addresses := pSrc.oldAddrs } = sOld' := by
    rw [hs'Eq]; exact udp_restore_sources h4o h6o hao
  cases pendingMode with
  | normal hNotUnfit _ =>
    cases hNotUnfit with
    | inl h0 => rw [hErr] at h0; cases h0
    | inr hne => exact (hne hUnfit).elim
  | unfitOrdinary st _ _ _ hAgrees hQMap bodyPopped =>
    obtain ⟨hp, uMid, hdropRun, _, hqf, hqfNoop⟩ :=
      pull_unfit_exact mem (u := old) oldError hUnfit bodyPopped.count hpullOld
    subst hp
    let c := cfgWithLive c₀ q.live
    let qMid : RunWithConfig := { res := st.poppedRun, live := q.live }
    let f := sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap st.packet.request
    let refusal := RetainedUdpEvent.retainedRefuse f st.packet.request st.packet.taken.source
      st.packet.taken.ended .doesNotFit
    let evs1 : List RetainedUdpEvent := [.configured (.pull (.reportPull none)), refusal]
    let h' : List UdpPullHistoryItem :=
      h ++ [.above (.call (.inr ())), .up (.answer (.inr (.Up (.Sent (.Refused .DoesNotFit)))))]
    obtain ⟨hRun1, hKept1Raw, _, _⟩ :=
      retained_history_of_staged_size_report hSendFacts st hQMap.symm hAgrees ps.run ps.kept
    have hKept1 : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ evs1) h' := by
      simpa only [pullHistoryOfReports, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hKept1Raw
    have hUpsEq : ups (projectUdpHistory h') = ups (projectUdpHistory h) ++ [.record (.Sent (.Refused .DoesNotFit))] := by
      simp only [h', projectUdpHistory_append, projectUdpHistory_pull_call, ups_append]; rfl
    have bodyMid := bodyPopped.with_ups (ups' := ups (projectUdpHistory h')) (fun hd => by rw [hUpsEq, handlePort_append])
    obtain ⟨posMid, hPosMidLe, modeMid, _⟩ := bodyMid.drop_unfit_mode rows hPhase rfl hdropRun
    cases hMidErr : uMid.send_error with
    | none =>
      have bodyUmid : ColdWildcardBody mem c uMid st.poppedRun (ups (projectUdpHistory h')) n
          (st.pre ++ st.post) occ posMid phase := by
        cases modeMid with
        | normal _ b => exact b
        | unfitOrdinary _ err _ _ _ _ _ => rw [hMidErr] at err; cases err
        | unfitWildcard _ _ err _ _ _ => rw [hMidErr] at err; cases err
      obtain ⟨es2, qFinal, taggedFinal, posF, hPosFLe, hLvEq, hRunF, hKeptF, modeF, hSlotF⟩ :=
        bodyUmid.queue_failed_v6_step rows hPhase hRun1 hKept1 hMidErr hqf
      let pSrc' : PendingSourceCheck mem c₀ s' qFinal :=
        ⟨pSrc.raw4, pSrc.raw6, pSrc.rawAddrs, pSrc.old4, pSrc.old6, pSrc.oldAddrs, pSrc.targetAddrs,
          by rw [hs'Eq], by rw [hs'Eq], by rw [hs'Eq], pSrc.readsTarget, by rw [hLvEq]; exact pSrc.targetOk⟩
      exact ⟨rfl, Or.inl ⟨evs1 ++ es2, qFinal, taggedFinal, posF, le_trans hPosFLe hPosMidLe, hLvEq,
        ⟨by simpa only [List.append_assoc] using hRunF,
         by simpa only [List.append_assoc] using hKeptF,
         pSrc', raw4Eq, raw6Eq, targetEq, by rw [hRest']; exact modeF⟩,
        fun h0 => hSlotF (by rw [hs'Eq] at h0; exact h0)⟩⟩
    | some _ =>
      have hu'Eq : sOld' = uMid := hqfNoop (by rw [hMidErr]; simp); subst hu'Eq
      let pSrc' : PendingSourceCheck mem c₀ s' qMid :=
        ⟨pSrc.raw4, pSrc.raw6, pSrc.rawAddrs, pSrc.old4, pSrc.old6, pSrc.oldAddrs, pSrc.targetAddrs,
          by rw [hs'Eq], by rw [hs'Eq], by rw [hs'Eq], pSrc.readsTarget, pSrc.targetOk⟩
      exact ⟨rfl, Or.inl ⟨evs1, qMid, st.pre ++ st.post, posMid, hPosMidLe, rfl,
        ⟨hRun1, hKept1, pSrc', raw4Eq, raw6Eq, targetEq, by rw [hRest']; exact modeMid⟩,
        fun h0 => by rw [hs'Eq, hMidErr] at h0; cases h0⟩⟩
  | unfitWildcard lim _ _ _ _ bodyPopped =>
    obtain ⟨hp, uMid, hdropRun, _, hqf, hqfNoop⟩ :=
      pull_unfit_exact mem (u := old) oldError hUnfit bodyPopped.count hpullOld
    subst hp
    obtain ⟨modeMid, _⟩ := bodyPopped.drop_unfit_mode rows rfl hdropRun
    cases hMidErr : uMid.send_error with
    | none =>
      have bodyUmid : RetainedUdpNormalBody mem (cfgWithLive c₀ q.live) uMid q.res
          (ups (projectUdpHistory h)) n tagged := by
        cases modeMid with
        | normal _ b => exact b
        | unfit _ err _ _ _ _ _ => rw [hMidErr] at err; cases err
      obtain ⟨es2, qFinal, taggedFinal, hLvEq, _, hRunF, hKeptF, modeF, hSlotF⟩ :=
        bodyUmid.queue_failed_v6_step rows ps.run ps.kept hMidErr hqf
      let pSrc' : PendingSourceCheck mem c₀ s' qFinal :=
        ⟨pSrc.raw4, pSrc.raw6, pSrc.rawAddrs, pSrc.old4, pSrc.old6, pSrc.oldAddrs, pSrc.targetAddrs,
          by rw [hs'Eq], by rw [hs'Eq], by rw [hs'Eq], pSrc.readsTarget, by rw [hLvEq]; exact pSrc.targetOk⟩
      exact ⟨rfl, Or.inr ⟨es2, qFinal, taggedFinal, hLvEq,
        ⟨hRunF, hKeptF, .pendingCheck pSrc' (by rw [hRest']; exact modeF)⟩,
        ⟨pSrc', raw4Eq, raw6Eq, targetEq, by rw [hRest']; exact modeF⟩,
        fun h0 => hSlotF (by rw [hs'Eq] at h0; exact h0)⟩⟩
    | some _ =>
      have hu'Eq : sOld' = uMid := hqfNoop (by rw [hMidErr]; simp); subst hu'Eq
      let pSrc' : PendingSourceCheck mem c₀ s' q :=
        ⟨pSrc.raw4, pSrc.raw6, pSrc.rawAddrs, pSrc.old4, pSrc.old6, pSrc.oldAddrs, pSrc.targetAddrs,
          by rw [hs'Eq], by rw [hs'Eq], by rw [hs'Eq], pSrc.readsTarget, pSrc.targetOk⟩
      exact ⟨rfl, Or.inr ⟨[], q, tagged, rfl,
        ⟨by simpa using ps.run, by simpa using ps.kept, .pendingCheck pSrc' (by rw [hRest']; exact modeMid)⟩,
        ⟨pSrc', raw4Eq, raw6Eq, targetEq, by rw [hRest']; exact modeMid⟩,
        fun h0 => by rw [hs'Eq, hMidErr] at h0; cases h0⟩⟩

/-- One `Udp.pull` step on `ColdWildcardPendingSync` when `s.send_error = some reason`
and `s.send_error_at ≠ UNFIT` (ordinary IP send refusal). -/
private theorem ColdWildcardPendingSync.pull_ip_refusal_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {raw4 : U32} {raw6 : U128} {targetAddrs : UdpEffect.AddressLists}
    {now : U64} {p : layer.Pulled Ab} {reason : Nr}
    (rows : RowsOk (uRowsWcD mem))
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (ps : ColdWildcardPendingSync mem c₀ facts₀ n s l h q tagged occ pos phase raw4 raw6 targetAddrs)
    (hErr : s.send_error = some reason) (hNotUnfit : s.send_error_at ≠ UNFIT)
    (run : (UdpTakes mem).pull s now = ok (p, s')) :
    p = .Up (.IpResult (some s.send_error_at) (.Refused reason)) ∧
    ∃ es q' tagged' pos',
      pos' ≤ pos ∧ q'.live = q.live ∧
      ColdWildcardPendingSync mem c₀ facts₀ n s' (l ++ es)
        (h ++ [.above (.call (.inr ())), .up (.answer (.inr p))]) q' tagged' occ pos' phase
        raw4 raw6 targetAddrs ∧
      (s'.send_error = none → q'.res.ReportSlotSound) := by
  obtain ⟨pSrc, raw4Eq, raw6Eq, targetEq, pendingMode⟩ := ps.pending
  let old : UdpState := { s with source4 := pSrc.old4, source6 := pSrc.old6, addresses := pSrc.oldAddrs }
  have oldError : old.send_error = some _ := hErr
  have hsEq := udp_eq_with_sources (o4 := pSrc.old4) (o6 := pSrc.old6) (oa := pSrc.oldAddrs)
    pSrc.src4Eq pSrc.src6Eq pSrc.addrsEq
  have hrun' := run; rw [hsEq] at hrun'
  obtain ⟨sOld', hpullOld, hs'Eq, h4o, h6o, hao⟩ :=
    udp_pull_error_sources_commute mem
      (u := { s with source4 := pSrc.old4, source6 := pSrc.old6, addresses := pSrc.oldAddrs }) hErr hrun'
  have hRest' : { s' with source4 := pSrc.old4, source6 := pSrc.old6, addresses := pSrc.oldAddrs } = sOld' := by
    rw [hs'Eq]; exact udp_restore_sources h4o h6o hao
  cases pendingMode with
  | unfitOrdinary _ _ atU _ _ _ _ => exact (hNotUnfit atU).elim
  | unfitWildcard _ _ _ atU _ _ => exact (hNotUnfit atU).elim
  | normal _ body =>
    let report : Ab := .IpResult (some s.send_error_at) (.Refused reason)
    rw [pull_ip_refusal_effect mem old now oldError hNotUnfit] at hpullOld
    obtain ⟨uPost, hqf, hok⟩ := Library.bind_ok_inv hpullOld; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
    have hErrors : q.res.udp.errors = [ipSendRefusalOf reason] := by
      have he := body.errs; rcases hPhase with rfl | rfl <;> (rw [hErr] at he; exact he)
    have hSentPos : 0 < q.res.udp.host.sent := by
      have hb := body.sentBound; rw [hErrors, List.length_singleton] at hb; omega
    let c := cfgWithLive c₀ q.live
    let cleared : Udp.Host.RunWithResolution :=
      { q.res with udp := { q.res.udp with host := { q.res.udp.host with sent := q.res.udp.host.sent - 1 }, errors := [] } }
    have delivered : Udp.Host.RunStep (Message := Msg) q.res.udp
        (.deliverError (ipSendRefusalOf reason)) cleared.udp :=
      Udp.Host.runStep_deliverError_iff.mpr
        { held := ⟨[], [], hErrors, rfl⟩, step := ⟨hSentPos, rfl, rfl⟩, sending := rfl, ephemeral_binds := rfl }
    let qMid : RunWithConfig := { res := cleared, live := q.live }
    let evDel : Udp.Host.ResolutionEvent Msg := .ordinary (.deliverError (ipSendRefusalOf reason))
    let evs1 : List RetainedUdpEvent := [.configured (.pull (.reportPull none)), .configured (.pull (.base evDel))]
    let h' : List UdpPullHistoryItem := h ++ [.above (.call (.inr ())), .up (.answer (.inr (.Up report)))]
    have hRun1 : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ evs1) qMid := by
      simpa only [evs1, List.append_assoc, List.singleton_append] using
        Rfc.Runs.snoc (Rfc.Runs.snoc ps.run (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.reportPull none))) q from rfl))
          (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base evDel))) qMid from ⟨rfl, body.agrees, body.agrees, trivial, delivered, rfl⟩)
    have hRead : udpPullReading.up (.answer (.inr (.Up report))) (.inl (.result (.sendError (.passedUp (ipSendRefusalOf reason))))) := by
      cases reason <;> rfl
    have hKept1 : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ evs1) h' :=
      kept_append_retained_events ps.kept ⟨_, hRun1⟩ rfl rfl (.cons hRead .nil) .nil
    have hUpsEq : ups (projectUdpHistory h') = ups (projectUdpHistory h) ++ [.record report] := by
      simp only [h', projectUdpHistory_append, projectUdpHistory_pull_call, ups_append]; rfl
    have bodyCleared0 : ColdWildcardBody mem c
        { ({ s with source4 := pSrc.old4, source6 := pSrc.old6, addresses := pSrc.oldAddrs } : UdpState) with
          send_error := none } cleared (ups (projectUdpHistory h)) n tagged occ pos phase :=
      { body with
        config := { body.config with send_error := Or.inl rfl },
        errs := by rcases hPhase with rfl | rfl <;> rfl,
        sentBound := Nat.zero_le _,
        headAtSlot := fun sock hRow => by
          rcases hPhase with rfl | rfl <;> exact body.headAtSlot sock hRow,
        fifoOther := fun i sock within other hRow =>
          let row := body.fifoOther i sock within other hRow
          ⟨row.handle, row.rx, row.tx⟩,
        fifoAtSlot := by
          obtain ⟨sock, hRow, atSlot⟩ := body.fifoAtSlot
          refine ⟨sock, hRow, ?_⟩
          rcases hPhase with rfl | rfl
          · exact ⟨atSlot.handle, atSlot.rx, atSlot.tx⟩
          · exact ⟨atSlot.1, atSlot.2.handle, atSlot.2.rx, atSlot.2.tx⟩ }
    have bodyCleared := bodyCleared0.with_ups (ups' := ups (projectUdpHistory h')) (fun hd => by rw [hUpsEq, handlePort_append])
    obtain ⟨es2, qFinal, taggedFinal, posF, hPosFLe, hLvEq, hRunF, hKeptF, modeF, hSlotF⟩ :=
      bodyCleared.queue_failed_v6_step rows hPhase hRun1 hKept1 rfl hqf
    let pSrc' : PendingSourceCheck mem c₀ s' qFinal :=
      ⟨pSrc.raw4, pSrc.raw6, pSrc.rawAddrs, pSrc.old4, pSrc.old6, pSrc.oldAddrs, pSrc.targetAddrs,
        by rw [hs'Eq], by rw [hs'Eq], by rw [hs'Eq], pSrc.readsTarget, by rw [hLvEq]; exact pSrc.targetOk⟩
    exact ⟨rfl, evs1 ++ es2, qFinal, taggedFinal, posF, hPosFLe, hLvEq,
      ⟨by simpa only [List.append_assoc] using hRunF,
       by simpa only [List.append_assoc] using hKeptF,
       pSrc', raw4Eq, raw6Eq, targetEq, by rw [hRest']; exact modeF⟩,
      fun h0 => hSlotF (by rw [hs'Eq] at h0; exact h0)⟩

/-- Ordered send-error drain (`UdpSendErrorDrain` → `UdpSendErrorDrainReports`)
across `ColdWildcardPendingSync`: produces the exact native report trace and
either keeps the tracked wildcard at `pos' ≤ pos` or drops it via
`.Sent (.Refused .DoesNotFit)` and continues seamlessly on `RetainedUdpSyncRel`. -/
theorem ColdWildcardPendingSync.drain_send_errors_ordered
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u final : UdpState} {now : U64} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {raw4 : U32} {raw6 : U128} {targetAddrs : UdpEffect.AddressLists}
    (hRows : RowsLawful (uRowsWcD mem)) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (ps : ColdWildcardPendingSync mem c₀ facts₀ n u l h q tagged occ pos phase raw4 raw6 targetAddrs)
    (hSlot0 : u.send_error = none → q.res.ReportSlotSound)
    (drain : UdpSendErrorDrain mem now u final) :
    ∃ reports,
      UdpSendErrorDrainReports mem now u final reports ∧
      ColdWildcardDrainOutcome mem c₀ facts₀ n final l h q.live occ pos phase raw4 raw6 targetAddrs reports := by
  have rows := udpRowsOkOfLawful hRows
  induction drain generalizing l h q tagged pos with
  | @done u noErr =>
    exact ⟨[], .done noErr, .survived [] q tagged pos le_rfl
      (by simpa [pullHistoryOfReports] using ps) noErr (hSlot0 noErr) rfl⟩
  | @step u mid out why had someErr hpull rest ih =>
    obtain ⟨p, hPull⟩ := pull_once_to_pull mem hpull
    by_cases hUnfit : u.send_error_at = UNFIT
    · obtain ⟨hp, hCase⟩ := ps.pull_unfit_step rows hSendFacts hPhase someErr hUnfit hPull
      subst hp
      rcases hCase with ⟨es1, q1, tagged1, pos1, hPos1Le, hLv1, ps1, hSlot1⟩ |
        ⟨es1, q1, tagged1, _, rel1, pend1, hSlot1⟩
      · obtain ⟨reports, hRepRest, hOutRest⟩ := ih ps1 hSlot1
        refine ⟨.Sent (.Refused .DoesNotFit) :: reports,
          .unfit someErr hUnfit hpull hPull hRepRest, ?_⟩
        cases hOutRest with
        | survived es2 q2 tagged2 pos2 hPos2Le ps2 hNoErr2 hSl2 hLv2 =>
          exact .survived (es1 ++ es2) q2 tagged2 pos2 (le_trans hPos2Le hPos1Le)
            (by simpa only [pullHistoryOfReports, List.flatMap_cons, List.flatMap_append, List.append_assoc] using ps2)
            hNoErr2 hSl2 (hLv2.trans hLv1)
        | droppedWildcard es2 q2 tagged2 repB repA hSplit rel2 pend2 hNoErr2 hSl2 =>
          exact .droppedWildcard (es1 ++ es2) q2 tagged2
            (.Sent (.Refused .DoesNotFit) :: repB) repA (by simp [hSplit])
            (by simpa only [pullHistoryOfReports, List.flatMap_cons, List.flatMap_append, List.append_assoc] using rel2)
            (by simpa only [pullHistoryOfReports, List.flatMap_cons, List.flatMap_append, List.append_assoc] using pend2)
            hNoErr2 hSl2
      · obtain ⟨es2, q2, tagged2, repAfter, hRepAfter, rel2, hPend2Fn, hNoErr2, _, hIdle2, hSlot2Fn⟩ :=
          rel1.drain_send_errors_ordered hRows hSendFacts rest
        have hPend2 := hPend2Fn raw4 raw6 targetAddrs pend1
        have hSlot2 : q2.res.ReportSlotSound := by
          cases hMidErr : mid.send_error with
          | none => obtain ⟨_, _, hQEq, _, _⟩ := hIdle2 hMidErr; rw [hQEq]; exact hSlot1 hMidErr
          | some _ => exact hSlot2Fn (by rw [hMidErr]; simp)
        refine ⟨.Sent (.Refused .DoesNotFit) :: repAfter,
          .unfit someErr hUnfit hpull hPull hRepAfter,
          .droppedWildcard (es1 ++ es2) q2 tagged2 [] repAfter rfl
            (by simpa only [List.nil_append, List.append_assoc] using rel2)
            (by simpa only [List.nil_append] using hPend2)
            hNoErr2 hSlot2⟩
    · obtain ⟨hp, es1, q1, tagged1, pos1, hPos1Le, hLv1, ps1, hSlot1⟩ :=
        ps.pull_ip_refusal_step rows hPhase someErr hUnfit hPull
      subst hp
      obtain ⟨reports, hRepRest, hOutRest⟩ := ih ps1 hSlot1
      refine ⟨.IpResult (some u.send_error_at) (.Refused why) :: reports,
        .ipRefusal someErr hUnfit hpull hPull hRepRest, ?_⟩
      cases hOutRest with
      | survived es2 q2 tagged2 pos2 hPos2Le ps2 hNoErr2 hSl2 hLv2 =>
        exact .survived (es1 ++ es2) q2 tagged2 pos2 (le_trans hPos2Le hPos1Le)
          (by simpa only [pullHistoryOfReports, List.flatMap_cons, List.flatMap_append, List.append_assoc] using ps2)
          hNoErr2 hSl2 (hLv2.trans hLv1)
      | droppedWildcard es2 q2 tagged2 repB repA hSplit rel2 pend2 hNoErr2 hSl2 =>
        exact .droppedWildcard (es1 ++ es2) q2 tagged2
          (.IpResult (some u.send_error_at) (.Refused why) :: repB) repA (by simp [hSplit])
          (by simpa only [pullHistoryOfReports, List.flatMap_cons, List.flatMap_append, List.append_assoc] using rel2)
          (by simpa only [pullHistoryOfReports, List.flatMap_cons, List.flatMap_append, List.append_assoc] using pend2)
          hNoErr2 hSl2

end ColdWildcardDrainOrdered

#print axioms ColdWildcardTableState.set_sources_pending
#print axioms ColdWildcardPendingSync.set_sizes_step
#print axioms ColdWildcardPendingSync.drain_send_errors_ordered

end StackGlue.Poll
