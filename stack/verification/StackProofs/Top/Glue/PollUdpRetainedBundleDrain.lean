import StackProofs.Top.Glue.PollUdpRetainedBundleState

/-! Two-mode size staging, error draining, and `Udp.set_sizes` /
`UdpSendErrorDrain` replay on the snapshot-free live `RetainedUdpSyncRel`
without any global `AllFrontsFitBelow` or source-exclusion premise. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedLiveBundleDrain

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

private abbrev uRowsDr (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `Udp.drop_unfit` transitions `RetainedUdpNormalBody` either cleanly to
`.normal` (when all fronts fit) or to `.unfit` carrying an exact `StagedUnfit`
derived from `RetainedSendOf.fits_family_iff` — ZERO `AllFrontsFitBelow` premise. -/
theorem RetainedUdpNormalBody.drop_unfit_mode {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s s' : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} (rows : RowsOk (uRowsDr mem))
    (hNoErr : s.send_error = none) (b : RetainedUdpNormalBody mem c s q ups n tagged)
    (run : Udp.drop_unfit mem s = ok s') :
    RetainedUdpSizeMode mem c s' q ups n tagged ∧
    (s'.send_error = none → AllFrontsFitBelow mem s'.rows s'.size4_max s'.size6_max n ∧ s' = s) := by
  cases drop_unfit_exact mem b.count run with
  | none allFit heq => subst heq; exact ⟨.normal (Or.inl hNoErr) b, fun _ => ⟨allFit, rfl⟩⟩
  | dropped at_ sock m uRef lim lenLim within _ hunfit href _ _ hnextEq =>
    have hne : sock.tx.len ≠ 0#usize := by
      intro h0; have hf := hunfit.front; unfold Queue.front at hf; simp only [h0, ↓reduceIte] at hf; cases Library.ok_inj hf
    have hErrsNil : q.udp.errors = [] := by rw [b.errs, hNoErr]
    obtain ⟨earlier, packet, later, m', pay, split, noEarlier, status, hfr', hSend, hbuf, body', _⟩ :=
      b.pop_at_row rows within hunfit.row hne href none UNFIT q.udp.host.sent [] rfl (Nat.zero_le _) (Or.inl rfl)
    obtain rfl := Option.some.inj (Library.ok_inj (hfr'.symm.trans hunfit.front))
    have hnotFailed : packet.resolution.isFailed = false := by
      generalize hre : packet.resolution = r at status ⊢
      cases hw : sock.wait_v6 with
      | Failed => exact (hunfit.notFailed hw).elim
      | None | Resolving _ => rw [hw] at status; cases status; rfl
    have hUnfitRfc : ¬ Udp.Host.SendFits (sendFactsOf c q.udp.host.ports q.udp.host.bootstrap packet.request) packet.request := by
      intro hFit
      have hTrue := (hSend.fits_family_iff hbuf).mpr hFit
      rw [← b.config.size4_max, ← b.config.size6_max] at hTrue
      rw [hunfit.unfit] at hTrue; cases Library.ok_inj hTrue
    let st : StagedUnfit c q tagged := ⟨at_, packet, earlier, later, split, noEarlier, hnotFailed, hUnfitRfc, .TooLarge lenLim⟩
    refine ⟨?_, fun h0 => by rw [hnextEq] at h0; cases h0⟩
    rw [hnextEq]
    have hPopEq : st.poppedRun =
        { udp := { q.udp with
            host := { q.udp.host with sent := q.udp.host.sent }
            sending := ((earlier ++ later).map Prod.snd).map Udp.Host.PendingSend.taken
            errors := [] }
          pending := (earlier ++ later).map Prod.snd } := by
      rcases q with ⟨⟨⟨_, _, _, _⟩, _, errs, _⟩, _⟩; dsimp only at hErrsNil; subst hErrsNil; rfl
    exact .unfit st rfl rfl hErrsNil b.agrees b.queueMap (by rw [hPopEq]; exact body')

/-- `Udp.queue_failed_v6` step on `RetainedUdpNormalBody` inside `retainedUdpForm`,
preserving `ReportSlotSound` whenever `s'.send_error = none`. -/
theorem RetainedUdpNormalBody.queue_failed_v6_step {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s s' : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} (rows : RowsOk (uRowsDr mem))
    (hRun : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (hKept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h) (hNoErr : s.send_error = none)
    (b : RetainedUdpNormalBody mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged)
    (run : Udp.queue_failed_v6 mem s = ok s') :
    ∃ es q' tagged',
      q'.live = q.live ∧
      ((s' = s ∧ q'.res.pending.length = q.res.pending.length ∧ q'.res.udp.errors = []) ∨
        (q'.res.pending.length + 1 = q.res.pending.length ∧ q'.res.udp.errors = [.addressUnreachable6])) ∧
      Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ es) q' ∧
      Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ es) h ∧
      RetainedUdpSizeMode mem (cfgWithLive c₀ q'.live) s' q'.res (ups (projectUdpHistory h)) n tagged' ∧
      (s'.send_error = none → q'.res.ReportSlotSound) := by
  have hrb := queue_failed_resolution_readback mem s s' n b.count run
  have hErrsNil : q.res.udp.errors = [] := by rw [b.errs, hNoErr]
  cases hrb.1 with
  | unchanged =>
    exact ⟨[], q, tagged, rfl, Or.inl ⟨rfl, rfl, hErrsNil⟩, by simpa using hRun,
      by simpa using hKept, .normal (Or.inl hNoErr) b,
      fun h0 _ packet hMem => Bool.eq_false_iff.mpr (List.filter_eq_nil_iff.mp
        (b.no_debt fun i sock hi hR hF => Classical.byContradiction fun hne => hrb.2 h0 i sock hi hR hne hF)
        packet hMem)⟩
  | @queued i sock popped inside hrow hfail hne href =>
    obtain ⟨earlier, packet, later, _, _, split, noEarlier, status, _, _, _, body', _⟩ :=
      b.pop_at_row rows inside hrow hne href (some .AddressUnreachable6) i
        (q.res.udp.host.sent + 1) [.addressUnreachable6] rfl (by simp) (Or.inr (ne_unfit inside))
    rw [hfail] at status; obtain ⟨token, hdebt⟩ := status.failed_token
    let tagged' := earlier ++ later
    let qRes' : Udp.Host.RunWithResolution :=
      { udp := { q.res.udp with
          host := { q.res.udp.host with sent := q.res.udp.host.sent + 1 }
          sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken
          errors := [.addressUnreachable6] }
        pending := tagged'.map Prod.snd }
    let q' : RunWithConfig := { res := qRes', live := q.live }
    have hpend : q.res.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
      rw [← b.queueMap, split, List.map_append, List.map_cons]
    have hstep : Udp.Host.ResolutionEvent.step (Message := Msg) (effectiveConfigFacts facts₀ c₀ q.live) q.res .refill qRes' := by
      refine ⟨b.agrees, rfl, ?_⟩
      change Udp.Host.QueueResolutionError q.res.udp q.res.pending qRes'.udp qRes'.pending; rw [hpend]
      have hsends : q.res.udp.sending = (earlier.map Prod.snd ++ packet :: later.map Prod.snd).map Udp.Host.PendingSend.taken := by
        rw [← b.agrees, hpend]
      simpa only [qRes', tagged', List.map_append] using
        Udp.Host.QueueResolutionError.queue q.res.udp packet (earlier.map Prod.snd) (later.map Prod.snd) token hdebt hErrsNil hsends
    let ev : RetainedUdpEvent := .configured (.pull (.base .refill))
    have hRun' := Rfc.Runs.snoc hRun (show RetainedUdpEvent.step facts₀ c₀ q ev q' from ⟨rfl, hstep⟩)
    have hKept' : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [ev]) h := by
      simpa only [List.append_nil] using kept_append_retained_events (step := []) hKept ⟨_, hRun'⟩ rfl rfl .nil .nil
    exact ⟨[ev], q', tagged', rfl,
      Or.inr ⟨by rw [hpend]; simp [q', qRes', tagged']; omega, rfl⟩,
      hRun', hKept', .normal (Or.inr (ne_unfit inside)) body', fun h0 => by cases h0⟩

/-- Predicate witnessing staged pending source check on `RetainedUdpSizeMode`. -/
def HasRetainedPendingSources (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (s : UdpState)
    (q : RunWithConfig) (ups : List Up') (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend))
    (raw4 : U32) (raw6 : U128) (targetAddrs : UdpEffect.AddressLists) : Prop :=
  ∃ p : PendingSourceCheck mem c₀ s q,
    p.raw4 = raw4 ∧ p.raw6 = raw6 ∧ p.targetAddrs = targetAddrs ∧
    RetainedUdpSizeMode mem (cfgWithLive c₀ q.live)
      { s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs } q.res ups n tagged

private theorem rewrap_retained_size_mode_sources
    {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {u : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {v4 : U32} {v6 : U128} {ad : Addr}
    (sm : RetainedUdpSizeMode mem c u q ups n tagged)
    (h4 : v4 = c.s4) (h6 : v6 = c.s6) (ha : UdpEffect.ReadsAs mem.AddressListInst ad c.addrs) :
    RetainedUdpSizeMode mem c { u with source4 := v4, source6 := v6, addresses := ad } q ups n tagged := by
  have rewrapBody : ∀ {u' : UdpState} {q' : Udp.Host.RunWithResolution}
      {tagged' : List (Usize × Udp.Host.PendingSend)},
      RetainedUdpNormalBody mem c u' q' ups n tagged' →
      RetainedUdpNormalBody mem c { u' with source4 := v4, source6 := v6, addresses := ad } q' ups n tagged' :=
    fun b =>
      { b with config :=
          ⟨h4, h6, b.config.size4_max, b.config.size6_max, ha, b.config.send_error, b.config.cfg_ok⟩ }
  cases sm with
  | normal hN b => exact .normal hN (rewrapBody b)
  | unfit st hE hA hI hAg hQm b =>
    have hSwap :
        ({ ({ u with source4 := v4, source6 := v6, addresses := ad } : UdpState) with send_error := none } : UdpState) =
        { ({ u with send_error := none } : UdpState) with source4 := v4, source6 := v6, addresses := ad } := by
      cases u; rfl
    exact .unfit st hE hA hI hAg hQm (by rw [hSwap]; exact rewrapBody b)

/-- Stage raw `(v4, v6, addrs)` onto a `.synced` `RetainedUdpSyncRel`, entering
`.pendingCheck` without touching any queued datagram. -/
theorem RetainedUdpSyncRel.set_sources_pending {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {v4 : U32} {v6 : U128} {addrs : Addr} {targetAddrs : UdpEffect.AddressLists}
    (rel : RetainedUdpSyncRel mem c₀ facts₀ n s l h q tagged)
    (hSynced : RetainedUdpSizeMode mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged)
    (hReads : UdpEffect.ReadsAs mem.AddressListInst addrs targetAddrs)
    (hOk : CfgOk { cfgWithLive c₀ q.live with s4 := UdpEffect.source4Of v4 targetAddrs, s6 := v6, addrs := targetAddrs }) :
    RetainedUdpSyncRel mem c₀ facts₀ n { s with source4 := v4, source6 := v6, addresses := addrs } l h q tagged ∧
    HasRetainedPendingSources mem c₀ { s with source4 := v4, source6 := v6, addresses := addrs } q
      (ups (projectUdpHistory h)) n tagged v4 v6 targetAddrs := by
  let p : PendingSourceCheck mem c₀ { s with source4 := v4, source6 := v6, addresses := addrs } q :=
    ⟨v4, v6, addrs, s.source4, s.source6, s.addresses, targetAddrs, rfl, rfl, rfl, hReads, hOk⟩
  have hRest : ({ ({ s with source4 := v4, source6 := v6, addresses := addrs } : UdpState) with
      source4 := s.source4, source6 := s.source6, addresses := s.addresses } : UdpState) = s := by
    cases s; rfl
  have sm' : RetainedUdpSizeMode mem (cfgWithLive c₀ q.live)
      { ({ s with source4 := v4, source6 := v6, addresses := addrs } : UdpState) with
        source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs }
      q.res (ups (projectUdpHistory h)) n tagged := by rw [hRest]; exact hSynced
  exact ⟨⟨rel.run, rel.kept, .pendingCheck p sm'⟩, ⟨p, rfl, rfl, rfl, sm'⟩⟩

private theorem rewrap_retained_pending_sources
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {n : Usize}
    {s s' sOld' : UdpState} {q q' : RunWithConfig} {h h' : List UdpPullHistoryItem}
    {tagged tagged' : List (Usize × Udp.Host.PendingSend)}
    (hLv : q'.live = q.live)
    (hSrcSame : s'.source4 = s.source4 ∧ s'.source6 = s.source6 ∧ s'.addresses = s.addresses)
    (hEqOld : ∀ (v4 : U32) (v6 : U128) (ad : Addr),
      ({ s' with source4 := v4, source6 := v6, addresses := ad } : UdpState) =
      { sOld' with source4 := v4, source6 := v6, addresses := ad })
    (mode' : RetainedUdpSizeMode mem (cfgWithLive c₀ q'.live) sOld' q'.res (ups (projectUdpHistory h')) n tagged') :
    ∀ raw4 raw6 ta, HasRetainedPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 ta →
      HasRetainedPendingSources mem c₀ s' q' (ups (projectUdpHistory h')) n tagged' raw4 raw6 ta := by
  rintro raw4 raw6 ta ⟨p2, rfl, rfl, rfl, sm2⟩
  have hSameOld : p2.old4 = (cfgWithLive c₀ q.live).s4 ∧ p2.old6 = (cfgWithLive c₀ q.live).s6 ∧
      UdpEffect.ReadsAs mem.AddressListInst p2.oldAddrs (cfgWithLive c₀ q.live).addrs := by
    cases sm2 with
    | normal _ b => exact ⟨b.config.source4, b.config.source6, b.config.addresses⟩
    | unfit _ _ _ _ _ _ b => exact ⟨b.config.source4, b.config.source6, b.config.addresses⟩
  refine ⟨⟨p2.raw4, p2.raw6, p2.rawAddrs, p2.old4, p2.old6, p2.oldAddrs, p2.targetAddrs,
    hSrcSame.1.trans p2.src4Eq, hSrcSame.2.1.trans p2.src6Eq, hSrcSame.2.2.trans p2.addrsEq, p2.readsTarget,
    by rw [hLv]; exact p2.targetOk⟩, rfl, rfl, rfl, ?_⟩
  rw [hEqOld p2.old4 p2.old6 p2.oldAddrs]
  exact rewrap_retained_size_mode_sources mode' (by rw [hLv]; exact hSameOld.1)
    (by rw [hLv]; exact hSameOld.2.1) (by rw [hLv]; exact hSameOld.2.2)

/-- Exact `Udp.pull` step from a staged `.unfit` slot in BOTH `.synced` and
`.pendingCheck` modes, using `retained_history_of_staged_size_report`. -/
theorem RetainedUdpSyncRel.pull_unfit_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {now : U64} {p : layer.Pulled Ab} {why : Nr}
    (rows : RowsOk (uRowsDr mem)) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (rel : RetainedUdpSyncRel mem c₀ facts₀ n s l h q tagged)
    (hErr : s.send_error = some why) (hUnfit : s.send_error_at = UNFIT)
    (run : (UdpTakes mem).pull s now = ok (p, s')) :
    p = .Up (.Sent (.Refused .DoesNotFit)) ∧
    ∃ es q' tagged',
      let h' := h ++ [.above (.call (.inr ())), .up (.answer (.inr p))]
      RetainedUdpSyncRel mem c₀ facts₀ n s' (l ++ es) h' q' tagged' ∧
      (∀ raw4 raw6 ta, HasRetainedPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 ta →
        HasRetainedPendingSources mem c₀ s' q' (ups (projectUdpHistory h')) n tagged' raw4 raw6 ta) ∧
      q'.live = q.live ∧
      (s'.send_error = none → q'.res.ReportSlotSound) := by
  have stepUnfit : ∀ {u u' : UdpState}, u.send_error = some why → u.send_error_at = UNFIT →
      RetainedUdpSizeMode mem (cfgWithLive c₀ q.live) u q.res (ups (projectUdpHistory h)) n tagged →
      (UdpTakes mem).pull u now = ok (p, u') →
      p = .Up (.Sent (.Refused .DoesNotFit)) ∧
      ∃ es q' tagged',
        let h' := h ++ [.above (.call (.inr ())), .up (.answer (.inr p))]
        q'.live = q.live ∧
        Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ es) q' ∧
        Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ es) h' ∧
        RetainedUdpSizeMode mem (cfgWithLive c₀ q'.live) u' q'.res (ups (projectUdpHistory h')) n tagged' ∧
        (u'.send_error = none → q'.res.ReportSlotSound) := by
    intro u u' huErr huUnfit sm hpull
    cases sm with
    | normal notUnfit _ => cases notUnfit with | inl h0 => rw [huErr] at h0; cases h0 | inr hne => exact (hne huUnfit).elim
    | unfit st _ _ _ hAgrees hQMap bodyPopped =>
      obtain ⟨hp, uMid, hdropRun, _, hqf, hqfNoop⟩ := pull_unfit_exact mem huErr huUnfit bodyPopped.count hpull
      subst hp
      let c := cfgWithLive c₀ q.live
      let qMid : RunWithConfig := { res := st.poppedRun, live := q.live }
      let f := sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap st.packet.request
      let refusal := RetainedUdpEvent.retainedRefuse f st.packet.request st.packet.taken.source
        st.packet.taken.ended .doesNotFit
      let evs1 : List RetainedUdpEvent := [.configured (.pull (.reportPull none)), refusal]
      let h' : List UdpPullHistoryItem := h ++ [.above (.call (.inr ())), .up (.answer (.inr (.Up (.Sent (.Refused .DoesNotFit)))))]
      obtain ⟨hRun1, hKept1Raw, _, _⟩ :=
        retained_history_of_staged_size_report hSendFacts st hQMap.symm hAgrees rel.run rel.kept
      have hKept1 : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ evs1) h' := by
        simpa only [pullHistoryOfReports, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hKept1Raw
      have hUpsEq : ups (projectUdpHistory h') = ups (projectUdpHistory h) ++ [.record (.Sent (.Refused .DoesNotFit))] := by
        simp only [h', projectUdpHistory_append, projectUdpHistory_pull_call, ups_append]; rfl
      have bodyMid : RetainedUdpNormalBody mem c { u with send_error := none } st.poppedRun (ups (projectUdpHistory h')) n (st.pre ++ st.post) :=
        bodyPopped.with_ups (fun hd => by rw [hUpsEq, handlePort_append])
      obtain ⟨modeMid, _⟩ := bodyMid.drop_unfit_mode rows rfl hdropRun
      cases hMidErr : uMid.send_error with
      | none =>
        have bodyUmid : RetainedUdpNormalBody mem c uMid st.poppedRun (ups (projectUdpHistory h')) n (st.pre ++ st.post) := by
          cases modeMid with | normal _ b => exact b | unfit _ err _ _ _ _ _ => rw [hMidErr] at err; cases err
        obtain ⟨es2, qFinal, taggedFinal, hLvEq, _, hRunF, hKeptF, modeF, hSlotF⟩ :=
          bodyUmid.queue_failed_v6_step rows hRun1 hKept1 hMidErr hqf
        exact ⟨rfl, evs1 ++ es2, qFinal, taggedFinal, hLvEq,
          by simpa only [List.append_assoc] using hRunF,
          by simpa only [List.append_assoc] using hKeptF, modeF, hSlotF⟩
      | some _ =>
        have hu'Eq : u' = uMid := hqfNoop (by rw [hMidErr]; simp); subst hu'Eq
        exact ⟨rfl, evs1, qMid, st.pre ++ st.post, rfl, hRun1, hKept1, modeMid,
          fun h0 => by rw [hMidErr] at h0; cases h0⟩
  cases rel.mode with
  | synced sm =>
    obtain ⟨hp, es, q', tagged', hLv, hRun', hKept', mode', hPost⟩ := stepUnfit hErr hUnfit sm run
    have hSrcSame : s'.source4 = s.source4 ∧ s'.source6 = s.source6 ∧ s'.addresses = s.addresses := by
      have hsId : s = { s with source4 := s.source4, source6 := s.source6, addresses := s.addresses } := by cases s; rfl
      have hrun' := run; rw [hsId] at hrun'
      obtain ⟨uOld, _, huEq, _, _, _⟩ := udp_pull_error_sources_commute mem hErr hrun'
      rw [huEq]; exact ⟨rfl, rfl, rfl⟩
    exact ⟨hp, es, q', tagged', ⟨hRun', hKept', .synced mode'⟩,
      rewrap_retained_pending_sources hLv hSrcSame (fun _ _ _ => rfl) mode', hLv, hPost⟩
  | pendingCheck pSrc sm =>
    have hsEq := udp_eq_with_sources (o4 := pSrc.old4) (o6 := pSrc.old6) (oa := pSrc.oldAddrs)
      pSrc.src4Eq pSrc.src6Eq pSrc.addrsEq
    have hrun' := run; rw [hsEq] at hrun'
    obtain ⟨sOld', hpullOld, hs'Eq, h4o, h6o, hao⟩ :=
      udp_pull_error_sources_commute mem (u := { s with source4 := pSrc.old4, source6 := pSrc.old6, addresses := pSrc.oldAddrs }) hErr hrun'
    obtain ⟨hp, es, q', tagged', hLv, hRun', hKept', mode', hPost⟩ :=
      stepUnfit (u := { s with source4 := pSrc.old4, source6 := pSrc.old6, addresses := pSrc.oldAddrs }) hErr hUnfit sm hpullOld
    have hRest' : { s' with source4 := pSrc.old4, source6 := pSrc.old6, addresses := pSrc.oldAddrs } = sOld' := by
      rw [hs'Eq]; exact udp_restore_sources h4o h6o hao
    have hSrcSame : s'.source4 = s.source4 ∧ s'.source6 = s.source6 ∧ s'.addresses = s.addresses := by
      rw [hs'Eq]; exact ⟨pSrc.src4Eq.symm, pSrc.src6Eq.symm, pSrc.addrsEq.symm⟩
    let pSrc' : PendingSourceCheck mem c₀ s' q' :=
      ⟨pSrc.raw4, pSrc.raw6, pSrc.rawAddrs, pSrc.old4, pSrc.old6, pSrc.oldAddrs, pSrc.targetAddrs,
        by rw [hs'Eq], by rw [hs'Eq], by rw [hs'Eq], pSrc.readsTarget, by rw [hLv]; exact pSrc.targetOk⟩
    exact ⟨hp, es, q', tagged', ⟨hRun', hKept', .pendingCheck pSrc' (by rw [hRest']; exact mode')⟩,
      rewrap_retained_pending_sources hLv hSrcSame (fun _ _ _ => by rw [hs'Eq]) mode', hLv, fun h0 => hPost (by rw [hs'Eq] at h0; exact h0)⟩

/-- Exact `Udp.pull` step from a `.normal` pending IP send refusal
(`send_error_at ≠ UNFIT`) in BOTH `.synced` and `.pendingCheck` modes. -/
theorem RetainedUdpSyncRel.pull_ip_refusal_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {now : U64} {p : layer.Pulled Ab} {reason : Nr}
    (rows : RowsOk (uRowsDr mem)) (rel : RetainedUdpSyncRel mem c₀ facts₀ n s l h q tagged)
    (hErr : s.send_error = some reason) (hNotUnfit : s.send_error_at ≠ UNFIT)
    (run : (UdpTakes mem).pull s now = ok (p, s')) :
    p = .Up (.IpResult (some s.send_error_at) (.Refused reason)) ∧
    ∃ es q' tagged',
      let h' := h ++ [.above (.call (.inr ())), .up (.answer (.inr p))]
      RetainedUdpSyncRel mem c₀ facts₀ n s' (l ++ es) h' q' tagged' ∧
      (∀ raw4 raw6 ta, HasRetainedPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 ta →
        HasRetainedPendingSources mem c₀ s' q' (ups (projectUdpHistory h')) n tagged' raw4 raw6 ta) ∧
      q'.live = q.live ∧
      (s'.send_error = none → q'.res.ReportSlotSound) := by
  have stepIp : ∀ {u u' : UdpState}, u.send_error = some reason → u.send_error_at ≠ UNFIT →
      RetainedUdpSizeMode mem (cfgWithLive c₀ q.live) u q.res (ups (projectUdpHistory h)) n tagged →
      (UdpTakes mem).pull u now = ok (p, u') →
      p = .Up (.IpResult (some u.send_error_at) (.Refused reason)) ∧
      ∃ es q' tagged',
        let h' := h ++ [.above (.call (.inr ())), .up (.answer (.inr p))]
        q'.live = q.live ∧
        Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ es) q' ∧
        Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ es) h' ∧
        RetainedUdpSizeMode mem (cfgWithLive c₀ q'.live) u' q'.res (ups (projectUdpHistory h')) n tagged' ∧
        (u'.send_error = none → q'.res.ReportSlotSound) := by
    intro u u' huErr huNotUnfit sm hpull
    cases sm with
    | unfit _ _ atU _ _ _ _ => exact (huNotUnfit atU).elim
    | normal _ body =>
      let report : Ab := .IpResult (some u.send_error_at) (.Refused reason)
      rw [pull_ip_refusal_effect mem u now huErr huNotUnfit] at hpull
      obtain ⟨uPost, hqf, hok⟩ := Library.bind_ok_inv hpull; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
      have hErrors : q.res.udp.errors = [ipSendRefusalOf reason] := by rw [body.errs, huErr]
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
          Rfc.Runs.snoc (Rfc.Runs.snoc rel.run (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.reportPull none))) q from rfl))
            (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base evDel))) qMid from ⟨rfl, body.agrees, body.agrees, trivial, delivered, rfl⟩)
      have hRead : udpPullReading.up (.answer (.inr (.Up report))) (.inl (.result (.sendError (.passedUp (ipSendRefusalOf reason))))) := by
        cases reason <;> rfl
      have hKept1 : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ evs1) h' :=
        kept_append_retained_events rel.kept ⟨_, hRun1⟩ rfl rfl (.cons hRead .nil) .nil
      have hUpsEq : ups (projectUdpHistory h') = ups (projectUdpHistory h) ++ [.record report] := by
        simp only [h', projectUdpHistory_append, projectUdpHistory_pull_call, ups_append]; rfl
      have bodyCleared0 : RetainedUdpNormalBody mem c { u with send_error := none } cleared (ups (projectUdpHistory h)) n tagged :=
        { config := { body.config with send_error := Or.inl rfl },
          bootstrapMode := body.bootstrapMode, ephemeral := body.ephemeral, count := body.count,
          slots := body.slots, ports := body.ports, nodup := body.nodup, apart := body.apart,
          heldPorts := body.heldPorts, errs := rfl, sentBound := Nat.zero_le _, perm := body.perm,
          far := body.far, boot := body.boot, agrees := body.agrees, queueMap := body.queueMap,
          heads := body.heads, emptyRow := body.emptyRow,
          fifo := fun i sock hi hR => let r := body.fifo i sock hi hR; ⟨r.handle, r.rx, r.tx⟩,
          tailsReady := body.tailsReady, tagPresent := body.tagPresent, emptyReady := body.emptyReady }
      have bodyCleared : RetainedUdpNormalBody mem c { u with send_error := none } cleared (ups (projectUdpHistory h')) n tagged :=
        bodyCleared0.with_ups (fun hd => by rw [hUpsEq, handlePort_append])
      obtain ⟨es2, qFinal, taggedFinal, hLvEq, _, hRunF, hKeptF, modeF, hSlotF⟩ :=
        bodyCleared.queue_failed_v6_step rows hRun1 hKept1 rfl hqf
      exact ⟨rfl, evs1 ++ es2, qFinal, taggedFinal, hLvEq,
        by simpa only [List.append_assoc] using hRunF,
        by simpa only [List.append_assoc] using hKeptF, modeF, hSlotF⟩
  cases rel.mode with
  | synced sm =>
    obtain ⟨hp, es, q', tagged', hLv, hRun', hKept', mode', hSl⟩ := stepIp hErr hNotUnfit sm run
    have hSrcSame : s'.source4 = s.source4 ∧ s'.source6 = s.source6 ∧ s'.addresses = s.addresses := by
      have hEff := pull_ip_refusal_effect mem s now hErr hNotUnfit; rw [hEff] at run
      obtain ⟨_, hqf, hok⟩ := Library.bind_ok_inv run; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
      obtain ⟨uOld, _, huEq, _⟩ := udp_queue_failed_v6_sources_commute mem (u := { s with send_error := none })
        (v4 := s.source4) (v6 := s.source6) (addrs := s.addresses) rfl (by simpa using hqf)
      rw [huEq]; exact ⟨rfl, rfl, rfl⟩
    exact ⟨hp, es, q', tagged', ⟨hRun', hKept', .synced mode'⟩,
      rewrap_retained_pending_sources hLv hSrcSame (fun _ _ _ => rfl) mode', hLv, hSl⟩
  | pendingCheck pSrc sm =>
    have hsEq := udp_eq_with_sources (o4 := pSrc.old4) (o6 := pSrc.old6) (oa := pSrc.oldAddrs)
      pSrc.src4Eq pSrc.src6Eq pSrc.addrsEq
    have hrun' := run; rw [hsEq] at hrun'
    obtain ⟨sOld', hpullOld, hs'Eq, h4o, h6o, hao⟩ :=
      udp_pull_error_sources_commute mem (u := { s with source4 := pSrc.old4, source6 := pSrc.old6, addresses := pSrc.oldAddrs }) hErr hrun'
    obtain ⟨hp, es, q', tagged', hLv, hRun', hKept', mode', hSl⟩ :=
      stepIp (u := { s with source4 := pSrc.old4, source6 := pSrc.old6, addresses := pSrc.oldAddrs }) hErr hNotUnfit sm hpullOld
    have hRest' : { s' with source4 := pSrc.old4, source6 := pSrc.old6, addresses := pSrc.oldAddrs } = sOld' := by
      rw [hs'Eq]; exact udp_restore_sources h4o h6o hao
    have hSrcSame : s'.source4 = s.source4 ∧ s'.source6 = s.source6 ∧ s'.addresses = s.addresses := by
      rw [hs'Eq]; exact ⟨pSrc.src4Eq.symm, pSrc.src6Eq.symm, pSrc.addrsEq.symm⟩
    exact ⟨hp, es, q', tagged', ⟨hRun', hKept', .pendingCheck
      ⟨pSrc.raw4, pSrc.raw6, pSrc.rawAddrs, pSrc.old4, pSrc.old6, pSrc.oldAddrs, pSrc.targetAddrs,
        by rw [hs'Eq], by rw [hs'Eq], by rw [hs'Eq], pSrc.readsTarget, by rw [hLv]; exact pSrc.targetOk⟩
      (by rw [hRest']; exact mode')⟩,
      rewrap_retained_pending_sources hLv hSrcSame (fun _ _ _ => by rw [hs'Eq]) mode',
      hLv, fun h0 => hSl (by rw [hs'Eq] at h0; exact h0)⟩

/-- A report list in native drain order. Each entry comes from UDP's
own pull on the reached before/after states. -/
inductive UdpSendErrorDrainReports (mem : memory.Memory UM U P Rows Addr) (now : U64) :
    UdpState → UdpState → List Ab → Prop where
  | done {u : UdpState}
      (noError : u.send_error = none) :
      UdpSendErrorDrainReports mem now u u []
  | unfit {u mid out : UdpState} {why : Nr} {reports : List Ab}
      (pending : u.send_error = some why)
      (atUnfit : u.send_error_at = UNFIT)
      (pulled : (UdpTakes mem).pull u now = ok (.Up (.Sent (.Refused .DoesNotFit)), mid))
      (rest : UdpSendErrorDrainReports mem now mid out reports) :
      UdpSendErrorDrainReports mem now u out (.Sent (.Refused .DoesNotFit) :: reports)
  | ipRefusal {u mid out : UdpState} {why : Nr} {reports : List Ab}
      (pending : u.send_error = some why)
      (atRow : u.send_error_at ≠ UNFIT)
      (pulled : (UdpTakes mem).pull u now =
        ok (.Up (.IpResult (some u.send_error_at) (.Refused why)), mid))
      (rest : UdpSendErrorDrainReports mem now mid out reports) :
      UdpSendErrorDrainReports mem now u out (.IpResult (some u.send_error_at) (.Refused why) :: reports)

/-- Forget the reports while retaining the same native drain endpoints and pulls. -/
theorem UdpSendErrorDrainReports.toDrain {mem : memory.Memory UM U P Rows Addr} {now : U64}
    {u out : UdpState} {reports : List Ab}
    (recorded : UdpSendErrorDrainReports mem now u out reports) :
    UdpSendErrorDrain mem now u out := by
  induction recorded with
  | done noError => exact .done noError
  | unfit pending _ pull _ ih => exact .step pending pull ih
  | ipRefusal pending _ pull _ ih => exact .step pending pull ih

/-- The same drain, as the socket layer reads it. -/
theorem UdpSendErrorDrainReports.toPulls {mem : memory.Memory UM U P Rows Addr} {now : U64}
    {u out : UdpState} {reports : List Ab}
    (recorded : UdpSendErrorDrainReports mem now u out reports) :
    UdpRefusalPulls mem now u reports out := by
  induction recorded with
  | done noError => exact .done noError
  | unfit pending _ pull _ ih => exact .step pending pull ih
  | ipRefusal pending _ pull _ ih => exact .step pending pull ih

/-- Lift any `UdpSendErrorDrain` (`set_sizes_loop0` or `set_sizes_loop1`) across
`RetainedUdpSyncRel` in BOTH `.synced` and `.pendingCheck` modes, yielding
`final.send_error = none`, `ReportSlotSound`, ordered native pull receipts, and
`HasRetainedPendingSources` preservation — ZERO `AllFrontsFitBelow` premise. -/
theorem RetainedUdpSyncRel.drain_send_errors_ordered
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u final : UdpState} {now : U64} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (hRows : RowsLawful (uRowsDr mem)) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (rel : RetainedUdpSyncRel mem c₀ facts₀ n u l h q tagged) (drain : UdpSendErrorDrain mem now u final) :
    ∃ es q' tagged' reports,
      UdpSendErrorDrainReports mem now u final reports ∧
      let h' := h ++ pullHistoryOfReports reports
      RetainedUdpSyncRel mem c₀ facts₀ n final (l ++ es) h' q' tagged' ∧
      (∀ raw4 raw6 ta, HasRetainedPendingSources mem c₀ u q (ups (projectUdpHistory h)) n tagged raw4 raw6 ta →
        HasRetainedPendingSources mem c₀ final q' (ups (projectUdpHistory h')) n tagged' raw4 raw6 ta) ∧
      final.send_error = none ∧ q'.live = q.live ∧
      (u.send_error = none → final = u ∧ es = [] ∧ q' = q ∧ tagged' = tagged ∧ reports = []) ∧
      (u.send_error ≠ none → q'.res.ReportSlotSound) := by
  have rows := udpRowsOkOfLawful hRows
  induction drain generalizing l h q tagged with
  | @done u noErr =>
    exact ⟨[], q, tagged, [], .done noErr, by simpa [pullHistoryOfReports] using rel,
      (fun _ _ _ hp => by simpa [pullHistoryOfReports] using hp), noErr, rfl,
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩), (fun hne => (hne noErr).elim)⟩
  | @step u mid out why p someErr hPull rest ih =>
    by_cases hUnfit : u.send_error_at = UNFIT
    · obtain ⟨hp, es1, q1, tagged1, rel1, hPend1, hLv1, hSlot1⟩ := rel.pull_unfit_step rows hSendFacts someErr hUnfit hPull
      subst hp
      obtain ⟨es2, q2, tagged2, reports, orderedRest, rel2, hPend2, hOutNone, hLv2, hIdle2, hSlot2⟩ := ih rel1
      refine ⟨es1 ++ es2, q2, tagged2, .Sent (.Refused .DoesNotFit) :: reports,
        .unfit someErr hUnfit hPull orderedRest,
        by simpa only [pullHistoryOfReports, List.flatMap_cons, List.append_assoc] using rel2,
        (fun r4 r6 ta hp => by simpa only [pullHistoryOfReports, List.flatMap_cons, List.append_assoc] using hPend2 r4 r6 ta (hPend1 r4 r6 ta hp)),
        hOutNone, hLv2.trans hLv1, (fun h0 => by rw [someErr] at h0; cases h0), ?_⟩
      intro _; cases hMidErr : mid.send_error with
      | none => obtain ⟨_, _, hQEq, _, _⟩ := hIdle2 hMidErr; rw [hQEq]; exact hSlot1 hMidErr
      | some _ => exact hSlot2 (by rw [hMidErr]; simp)
    · obtain ⟨hp, es1, q1, tagged1, rel1, hPend1, hLv1, hSlot1⟩ := rel.pull_ip_refusal_step rows someErr hUnfit hPull
      subst hp
      obtain ⟨es2, q2, tagged2, reports, orderedRest, rel2, hPend2, hOutNone, hLv2, hIdle2, hSlot2⟩ := ih rel1
      refine ⟨es1 ++ es2, q2, tagged2, .IpResult (some u.send_error_at) (.Refused why) :: reports,
        .ipRefusal someErr hUnfit hPull orderedRest,
        by simpa only [pullHistoryOfReports, List.flatMap_cons, List.append_assoc] using rel2,
        (fun r4 r6 ta hp => by simpa only [pullHistoryOfReports, List.flatMap_cons, List.append_assoc] using hPend2 r4 r6 ta (hPend1 r4 r6 ta hp)),
        hOutNone, hLv2.trans hLv1, (fun h0 => by rw [someErr] at h0; cases h0), ?_⟩
      intro _; cases hMidErr : mid.send_error with
      | none => obtain ⟨_, _, hQEq, _, _⟩ := hIdle2 hMidErr; rw [hQEq]; exact hSlot1 hMidErr
      | some _ => exact hSlot2 (by rw [hMidErr]; simp)

/-- Lift any `UdpSendErrorDrain` (`set_sizes_loop0` or `set_sizes_loop1`) across
`RetainedUdpSyncRel` in BOTH `.synced` and `.pendingCheck` modes, yielding
`final.send_error = none`, `ReportSlotSound`, exact report history, and
`HasRetainedPendingSources` preservation — ZERO `AllFrontsFitBelow` premise. -/
theorem RetainedUdpSyncRel.drain_send_errors
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u final : UdpState} {now : U64} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (hRows : RowsLawful (uRowsDr mem)) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (rel : RetainedUdpSyncRel mem c₀ facts₀ n u l h q tagged) (drain : UdpSendErrorDrain mem now u final) :
    ∃ es q' tagged' reports,
      let h' := h ++ pullHistoryOfReports reports
      RetainedUdpSyncRel mem c₀ facts₀ n final (l ++ es) h' q' tagged' ∧
      (∀ raw4 raw6 ta, HasRetainedPendingSources mem c₀ u q (ups (projectUdpHistory h)) n tagged raw4 raw6 ta →
        HasRetainedPendingSources mem c₀ final q' (ups (projectUdpHistory h')) n tagged' raw4 raw6 ta) ∧
      final.send_error = none ∧ q'.live = q.live ∧
      (u.send_error = none → final = u ∧ es = [] ∧ q' = q ∧ tagged' = tagged ∧ reports = []) ∧
      (u.send_error ≠ none → q'.res.ReportSlotSound) := by
  obtain ⟨es, q', tagged', reports, _, retained⟩ :=
    rel.drain_send_errors_ordered hRows hSendFacts drain
  exact ⟨es, q', tagged', reports, retained⟩

/-- Exact `Udp.set_sizes` step on `RetainedUdpSyncRel` in BOTH `.synced` and
`.pendingCheck` modes (from `notUnfit`). Records `.configured (.configure lv')`
with updated `(z4, z6)` on unchanged boundary history `h` — ZERO `AllFrontsFitBelow` premise. -/
theorem RetainedUdpSyncRel.set_sizes_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)} (z4 z6 : Usize)
    (rows : RowsOk (uRowsDr mem)) (rel : RetainedUdpSyncRel mem c₀ facts₀ n s l h q tagged)
    (notUnfit : s.send_error = none ∨ s.send_error_at ≠ UNFIT)
    (run : Udp.set_sizes mem s z4 z6 = ok s') :
    let lv' := (UdpLiveCfg.ofCfg (cfgWithLive c₀ q.live)).withSizes z4 z6
    RetainedUdpSyncRel mem c₀ facts₀ n s' (l ++ [.configured (.configure lv')]) h { q with live := some lv' } tagged ∧
    (∀ raw4 raw6 ta, HasRetainedPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 ta →
      HasRetainedPendingSources mem c₀ s' { q with live := some lv' } (ups (projectUdpHistory h)) n tagged raw4 raw6 ta) := by
  intro lv'
  have hRun' := Rfc.Runs.snoc rel.run
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.configure lv')) { q with live := some lv' } from rfl)
  have hKept' : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [.configured (.configure lv')]) h := by
    simpa only [List.append_nil] using kept_append_retained_events (step := []) rel.kept ⟨_, hRun'⟩ rfl rfl .nil .nil
  have hCfgEq : cfgWithLive c₀ (some lv') = { cfgWithLive c₀ q.live with z4 := z4, z6 := z6 } := by
    cases hql : q.live <;> simp only [lv', hql, cfgWithLive, UdpLiveCfg.ofCfg, UdpLiveCfg.withSizes]
  have stepSizeMode : ∀ {u u' : UdpState}, (u.send_error = none ∨ u.send_error_at ≠ UNFIT) →
      RetainedUdpSizeMode mem (cfgWithLive c₀ q.live) u q.res (ups (projectUdpHistory h)) n tagged →
      Udp.set_sizes mem u z4 z6 = ok u' →
      RetainedUdpSizeMode mem (cfgWithLive c₀ (some lv')) u' q.res (ups (projectUdpHistory h)) n tagged := by
    intro u u' hNU sm hset
    have body : RetainedUdpNormalBody mem (cfgWithLive c₀ q.live) u q.res (ups (projectUdpHistory h)) n tagged := by
      cases sm with
      | normal _ b => exact b
      | unfit _ err atU _ _ _ _ => cases hNU with | inl h0 => rw [err] at h0; cases h0 | inr hne => exact (hne atU).elim
    have body' : RetainedUdpNormalBody mem (cfgWithLive c₀ (some lv')) { u with size4_max := z4, size6_max := z6 }
        q.res (ups (projectUdpHistory h)) n tagged := by rw [hCfgEq]; exact body.with_sizes
    unfold Udp.set_sizes at hset
    cases hse : u.send_error with
    | none =>
      simp only [hse, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at hset
      have huEq : ({ u with size4_max := z4, size6_max := z6, send_error := none } : UdpState) =
          { u with size4_max := z4, size6_max := z6 } := by cases u; cases hse; rfl
      rw [huEq] at hset
      exact (body'.drop_unfit_mode rows (show ({ u with size4_max := z4, size6_max := z6 } : UdpState).send_error = none from hse) hset).1
    | some why =>
      simp only [hse, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hset
      have huEq : ({ u with size4_max := z4, size6_max := z6, send_error := some why } : UdpState) =
          { u with size4_max := z4, size6_max := z6 } := by cases u; cases hse; rfl
      rw [huEq] at hset
      obtain rfl := (Library.ok_inj hset).symm
      exact .normal hNU body'
  have keepPending : ∀ raw4 raw6 ta, HasRetainedPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 ta →
      HasRetainedPendingSources mem c₀ s' { q with live := some lv' } (ups (projectUdpHistory h)) n tagged raw4 raw6 ta := by
    rintro raw4 raw6 ta ⟨p, rfl, rfl, rfl, sm⟩
    have hsEq := udp_eq_with_sources (o4 := p.old4) (o6 := p.old6) (oa := p.oldAddrs) p.src4Eq p.src6Eq p.addrsEq
    have hrun' := run; rw [hsEq] at hrun'
    obtain ⟨sOld', hsetOld, hs'Eq, h4o, h6o, hao⟩ := udp_set_sizes_sources_commute mem hrun'
    have mode' := stepSizeMode (u := { s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs })
      notUnfit sm hsetOld
    have hRest' : { s' with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs } = sOld' := by
      rw [hs'Eq]; exact udp_restore_sources h4o h6o hao
    exact ⟨⟨p.raw4, p.raw6, p.rawAddrs, p.old4, p.old6, p.oldAddrs, p.targetAddrs,
      by rw [hs'Eq], by rw [hs'Eq], by rw [hs'Eq], p.readsTarget,
      by rw [hCfgEq]; exact cfgWithSizes_ok (some (z4, z6)) p.targetOk⟩,
      rfl, rfl, rfl, by rw [hRest']; exact mode'⟩
  cases rel.mode with
  | synced sm => exact ⟨⟨hRun', hKept', .synced (stepSizeMode notUnfit sm run)⟩, keepPending⟩
  | pendingCheck p sm =>
    obtain ⟨p', _, _, _, sm'⟩ := keepPending p.raw4 p.raw6 p.targetAddrs ⟨p, rfl, rfl, rfl, sm⟩
    exact ⟨⟨hRun', hKept', .pendingCheck p' sm'⟩, keepPending⟩

end RetainedLiveBundleDrain

#print axioms RetainedUdpNormalBody.drop_unfit_mode
#print axioms RetainedUdpNormalBody.queue_failed_v6_step
#print axioms RetainedUdpSyncRel.set_sources_pending
#print axioms RetainedUdpSyncRel.pull_unfit_step
#print axioms RetainedUdpSyncRel.pull_ip_refusal_step
#print axioms UdpSendErrorDrainReports.toDrain
#print axioms RetainedUdpSyncRel.drain_send_errors_ordered
#print axioms RetainedUdpSyncRel.drain_send_errors
#print axioms RetainedUdpSyncRel.set_sizes_step

end StackGlue.Poll
