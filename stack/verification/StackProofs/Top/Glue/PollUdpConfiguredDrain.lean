import StackProofs.Top.Glue.PollUdpConfiguredSizeStep

/-! `UdpConfiguredRel` step laws for `pull_unfit`, `pull_ip_refusal`,
`UdpSendErrorDrain`, `clear_too_big`, and `unblocked` across both `.synced`
and `.pendingCheck` modes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredDrain

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

private abbrev uRows (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem rewrap_udp_size_mode_sources
    {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {u : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {v4 : U32} {v6 : U128} {ad : Addr}
    (sm : UdpSizeMode mem c u q ups n tagged)
    (h4 : v4 = c.s4) (h6 : v6 = c.s6) (ha : UdpEffect.ReadsAs mem.AddressListInst ad c.addrs) :
    UdpSizeMode mem c { u with source4 := v4, source6 := v6, addresses := ad } q ups n tagged := by
  have rewrapBody : ∀ {u' : UdpState} {q' : Udp.Host.RunWithResolution}
      {tagged' : List (Usize × Udp.Host.PendingSend)},
      UdpSizeNormalBody mem c u' q' ups n tagged' →
      UdpSizeNormalBody mem c { u' with source4 := v4, source6 := v6, addresses := ad } q' ups n tagged' :=
    fun b =>
      { sim := { b.sim with config :=
          ⟨h4, h6, b.sim.config.size4_max, b.sim.config.size6_max, ha, b.sim.config.send_error, b.sim.config.cfg_ok⟩ }
        agrees := b.agrees, queueMap := b.queueMap, fifo := b.fifo, heads := b.heads,
        tailsReady := b.tailsReady, tagPresent := b.tagPresent, emptyReady := b.emptyReady }
  cases sm with
  | normal hN b => exact .normal hN (rewrapBody b)
  | unfit st hE hA hI hAg hQm b =>
    have hSwap :
        ({ ({ u with source4 := v4, source6 := v6, addresses := ad } : UdpState) with send_error := none } : UdpState) =
        { ({ u with send_error := none } : UdpState) with source4 := v4, source6 := v6, addresses := ad } := by
      cases u; rfl
    exact .unfit st hE hA hI hAg hQm (by rw [hSwap]; exact rewrapBody b)

/-- Exact `Udp.pull` step from a staged `.unfit` slot in BOTH `.synced` and `.pendingCheck` modes. -/
theorem UdpConfiguredRel.pull_unfit_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {now : U64} {p : layer.Pulled Ab} {why : Nr}
    (rows : RowsOk (uRows mem)) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged)
    (hErr : s.send_error = some why) (hUnfit : s.send_error_at = UNFIT)
    (run : (UdpTakes mem).pull s now = ok (p, s')) :
    p = .Up (.Sent (.Refused .DoesNotFit)) ∧
    ∃ es q' tagged',
      let h' := h ++ [.above (.call (.inr ())), .up (.answer (.inr p))]
      UdpConfiguredRel mem c₀ facts₀ n s' (l ++ es) h' q' tagged' ∧
      (∀ raw4 raw6 ta, HasPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 ta →
        HasPendingSources mem c₀ s' q' (ups (projectUdpHistory h')) n tagged' raw4 raw6 ta) ∧
      q'.live = q.live ∧ q'.res.pending.length < q.res.pending.length ∧
      (s'.send_error = none → q'.res.ReportSlotSound ∧ AllFrontsFitBelow mem s'.rows s'.size4_max s'.size6_max n) := by
  have stepUnfit : ∀ {u u' : UdpState}, u.send_error = some why → u.send_error_at = UNFIT →
      UdpSizeMode mem (cfgWithLive c₀ q.live) u q.res (ups (projectUdpHistory h)) n tagged →
      (UdpTakes mem).pull u now = ok (p, u') →
      p = .Up (.Sent (.Refused .DoesNotFit)) ∧
      ∃ es q' tagged',
        let h' := h ++ [.above (.call (.inr ())), .up (.answer (.inr p))]
        q'.live = q.live ∧ (∀ x, x ∈ q'.res.udp.sending → x ∈ q.res.udp.sending) ∧
        q'.res.pending.length < q.res.pending.length ∧
        Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) (l ++ es) q' ∧
        Kept (udpConfiguredForm facts₀ c₀) udpPullReading (l ++ es) h' ∧
        UdpSizeMode mem (cfgWithLive c₀ q'.live) u' q'.res (ups (projectUdpHistory h')) n tagged' ∧
        (u'.send_error = none → q'.res.ReportSlotSound ∧ AllFrontsFitBelow mem u'.rows u'.size4_max u'.size6_max n) := by
    intro u u' huErr huUnfit sm hpull
    cases sm with
    | normal notUnfit _ => cases notUnfit with | inl h0 => rw [huErr] at h0; cases h0 | inr hne => exact (hne huUnfit).elim
    | unfit st _ _ _ hAgrees hQMap bodyPopped =>
      obtain ⟨hp, uMid, hdropRun, _, hqf, hqfNoop⟩ := pull_unfit_exact mem huErr huUnfit bodyPopped.sim.count hpull
      subst hp
      let c := cfgWithLive c₀ q.live
      let facts := effectiveConfigFacts facts₀ c₀ q.live
      let f := sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap st.packet.request
      let refusal := refuseEv f st.packet.request st.packet.reportedSource st.packet.ended .doesNotFit
      let evFail : Udp.Host.ResolutionEvent Msg := .ordinary refusal
      let qMid : RunWithConfig := { res := st.poppedRun, live := q.live }
      have hpend : q.res.pending = st.pre.map Prod.snd ++ st.packet :: st.post.map Prod.snd := by
        rw [← hQMap]; simpa only [List.map_append, List.map_cons] using congrArg (List.map Prod.snd) st.tagged_eq
      have hsendEq : q.res.udp.sending = (st.pre.map Prod.snd).map Udp.Host.PendingSend.taken ++
          st.packet.taken :: (st.post.map Prod.snd).map Udp.Host.PendingSend.taken := by
        rw [← hAgrees, hpend, List.map_append, List.map_cons]
      have hSubMid : ∀ x, x ∈ qMid.res.udp.sending → x ∈ q.res.udp.sending := by
        intro x hx; rw [hsendEq]; simp only [qMid, StagedUnfit.poppedRun, List.map_append, List.mem_append] at hx ⊢
        rcases hx with h1 | h2; exact Or.inl h1; exact Or.inr (List.mem_cons_of_mem _ h2)
      have allowed : Udp.Host.RefusalAllowed (heldFacts f st.packet.ended) st.packet.request .doesNotFit := by
        cases st.packet.ended <;> exact st.unfit
      have hRunFail : Udp.Host.RunStep (Message := Msg) q.res.udp refusal st.poppedRun.udp := by
        simpa only [StagedUnfit.poppedRun, List.map_append] using refuseEv_step hsendEq allowed
      have hPendStep : Udp.Host.pendingSendsStep q.res.udp.host refusal q.res.pending st.poppedRun.pending := by
        rw [hpend]; simpa only [StagedUnfit.poppedRun, List.map_append] using
          refuseEv_pending (earlier := st.pre.map Prod.snd) (later := st.post.map Prod.snd) (packet := st.packet) rfl rfl st.not_failed
      have hFactual : refusal.Factual facts q.res.udp := by
        apply refuseEv_factual; rw [effectiveConfigFacts_sendFacts q.live hSendFacts]
      let evs1 : List UdpConfiguredEvent := [.pull (.reportPull none), .pull (.base evFail)]
      let h' : List UdpPullHistoryItem := h ++ [.above (.call (.inr ())), .up (.answer (.inr (.Up (.Sent (.Refused .DoesNotFit)))))]
      have hRun1 : Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) (l ++ evs1) qMid := by
        simpa only [evs1, List.append_assoc, List.singleton_append] using
          Rfc.Runs.snoc (Rfc.Runs.snoc rel.run (show UdpConfiguredEvent.step facts₀ c₀ q (.pull (.reportPull none)) q from rfl))
            (show UdpConfiguredEvent.step facts₀ c₀ q (.pull (.base evFail)) qMid from ⟨rfl, hAgrees, bodyPopped.agrees, hFactual, hRunFail, hPendStep⟩)
      have hKept1 : Kept (udpConfiguredForm facts₀ c₀) udpPullReading (l ++ evs1) h' := by
        cases ended : st.packet.ended <;> simp [evs1, evFail, refusal, refuseEv, ended] at hRun1 ⊢ <;>
          exact kept_append_cfg_events rel.kept ⟨_, hRun1⟩ rfl rfl (.cons rfl .nil) .nil
      have hUpsEq : ups (projectUdpHistory h') = ups (projectUdpHistory h) ++ [.record (.Sent (.Refused .DoesNotFit))] := by
        simp only [h', projectUdpHistory_append, projectUdpHistory_pull_call, ups_append]; rfl
      have bodyMid : UdpSizeNormalBody mem c { u with send_error := none } st.poppedRun (ups (projectUdpHistory h')) n (st.pre ++ st.post) :=
        bodyPopped.with_ups (fun hd => by rw [hUpsEq, handlePort_append])
      have hLenLt : st.poppedRun.pending.length < q.res.pending.length := by rw [hpend]; simp [StagedUnfit.poppedRun]
      obtain ⟨modeMid, hMidFit⟩ := cfg_drop_unfit_mode rows rfl bodyMid hdropRun
      cases hMidErr : uMid.send_error with
      | none =>
        have bodyUmid : UdpSizeNormalBody mem c uMid st.poppedRun (ups (projectUdpHistory h')) n (st.pre ++ st.post) := by
          cases modeMid with | normal _ b => exact b | unfit _ err _ _ _ _ _ => rw [hMidErr] at err; cases err
        obtain ⟨es2, qFinal, taggedFinal, hLvEq, hSub2, hDelta, hRunF, hKeptF, modeF, hSlotF⟩ :=
          cfg_queue_failed_v6_step rows hRun1 hKept1 hMidErr bodyUmid hqf
        have hFinalLen : qFinal.res.pending.length < q.res.pending.length := by
          dsimp only [qMid] at hDelta; rcases hDelta with ⟨_, hEq, _⟩ | ⟨hSucc, _⟩ <;> omega
        refine ⟨rfl, evs1 ++ es2, qFinal, taggedFinal, hLvEq, fun x hx => hSubMid x (hSub2 x hx), hFinalLen,
          by simpa only [List.append_assoc] using hRunF, by simpa only [List.append_assoc] using hKeptF, modeF,
          fun h0 => ⟨hSlotF h0, ?_⟩⟩
        rcases hDelta with ⟨hSameS, _, _⟩ | ⟨_, hErrSome⟩
        · rw [hSameS]; exact (hMidFit hMidErr).1
        · cases modeF with
          | unfit _ err _ _ _ _ _ => rw [h0] at err; cases err
          | normal _ bodyF =>
            have hNil : qFinal.res.udp.errors = [] := by rw [bodyF.sim.errs, h0]
            rw [hErrSome] at hNil; cases hNil
      | some _ =>
        have hu'Eq : u' = uMid := hqfNoop (by rw [hMidErr]; simp); subst hu'Eq
        exact ⟨rfl, evs1, qMid, st.pre ++ st.post, rfl, hSubMid, hLenLt, hRun1, hKept1, modeMid,
          fun h0 => by rw [hMidErr] at h0; cases h0⟩
  have rewrapPending : ∀ {sOld' : UdpState} {q' : RunWithConfig} {tagged' : List (Usize × Udp.Host.PendingSend)}
      {h' : List UdpPullHistoryItem} (hLv : q'.live = q.live)
      (hSub : ∀ x, x ∈ q'.res.udp.sending → x ∈ q.res.udp.sending)
      (hSrcSame : s'.source4 = s.source4 ∧ s'.source6 = s.source6 ∧ s'.addresses = s.addresses)
      (hEqOld : ∀ (v4 : U32) (v6 : U128) (ad : Addr),
        ({ s' with source4 := v4, source6 := v6, addresses := ad } : UdpState) =
        { sOld' with source4 := v4, source6 := v6, addresses := ad })
      (mode' : UdpSizeMode mem (cfgWithLive c₀ q'.live) sOld' q'.res (ups (projectUdpHistory h')) n tagged'),
      ∀ raw4 raw6 ta, HasPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 ta →
        HasPendingSources mem c₀ s' q' (ups (projectUdpHistory h')) n tagged' raw4 raw6 ta := by
    rintro sOld' q' tagged' h' hLv hSub ⟨hS4, hS6, hSA⟩ hEqOld mode' raw4 raw6 ta ⟨p2, rfl, rfl, rfl, sm2⟩
    have hSameOld : p2.old4 = (cfgWithLive c₀ q.live).s4 ∧ p2.old6 = (cfgWithLive c₀ q.live).s6 ∧
        UdpEffect.ReadsAs mem.AddressListInst p2.oldAddrs (cfgWithLive c₀ q.live).addrs := by
      cases sm2 with
      | normal _ b => exact ⟨b.sim.config.source4, b.sim.config.source6, b.sim.config.addresses⟩
      | unfit _ _ _ _ _ _ b => exact ⟨b.sim.config.source4, b.sim.config.source6, b.sim.config.addresses⟩
    refine ⟨⟨p2.raw4, p2.raw6, p2.rawAddrs, p2.old4, p2.old6, p2.oldAddrs, p2.targetAddrs,
      hS4.trans p2.src4Eq, hS6.trans p2.src6Eq, hSA.trans p2.addrsEq, p2.readsTarget,
      by rw [hLv]; exact p2.targetOk, by rw [hLv]; exact queueSourcesCompatible_of_subset hSub p2.queueCompat⟩,
      rfl, rfl, rfl, ?_⟩
    rw [hEqOld p2.old4 p2.old6 p2.oldAddrs]
    exact rewrap_udp_size_mode_sources mode' (by rw [hLv]; exact hSameOld.1)
      (by rw [hLv]; exact hSameOld.2.1) (by rw [hLv]; exact hSameOld.2.2)
  cases rel.mode with
  | synced sm =>
    obtain ⟨hp, es, q', tagged', hLv, hSub, hLt, hRun', hKept', mode', hPost⟩ := stepUnfit hErr hUnfit sm run
    have hSrcSame : s'.source4 = s.source4 ∧ s'.source6 = s.source6 ∧ s'.addresses = s.addresses := by
      have hsId : s = { s with source4 := s.source4, source6 := s.source6, addresses := s.addresses } := by cases s; rfl
      have hrun' := run; rw [hsId] at hrun'
      obtain ⟨uOld, _, huEq, _, _, _⟩ := udp_pull_error_sources_commute mem hErr hrun'
      rw [huEq]; exact ⟨rfl, rfl, rfl⟩
    exact ⟨hp, es, q', tagged', ⟨hRun', hKept', .synced mode'⟩,
      rewrapPending hLv hSub hSrcSame (fun _ _ _ => rfl) mode', hLv, hLt, hPost⟩
  | pendingCheck pSrc sm =>
    have hsEq := udp_eq_with_sources (o4 := pSrc.old4) (o6 := pSrc.old6) (oa := pSrc.oldAddrs)
      pSrc.src4Eq pSrc.src6Eq pSrc.addrsEq
    have hrun' := run; rw [hsEq] at hrun'
    obtain ⟨sOld', hpullOld, hs'Eq, h4o, h6o, hao⟩ :=
      udp_pull_error_sources_commute mem (u := { s with source4 := pSrc.old4, source6 := pSrc.old6, addresses := pSrc.oldAddrs }) hErr hrun'
    obtain ⟨hp, es, q', tagged', hLv, hSub, hLt, hRun', hKept', mode', hPost⟩ :=
      stepUnfit (u := { s with source4 := pSrc.old4, source6 := pSrc.old6, addresses := pSrc.oldAddrs }) hErr hUnfit sm hpullOld
    have hRest' : { s' with source4 := pSrc.old4, source6 := pSrc.old6, addresses := pSrc.oldAddrs } = sOld' := by
      rw [hs'Eq]; exact udp_restore_sources h4o h6o hao
    have hSrcSame : s'.source4 = s.source4 ∧ s'.source6 = s.source6 ∧ s'.addresses = s.addresses := by
      rw [hs'Eq]; exact ⟨pSrc.src4Eq.symm, pSrc.src6Eq.symm, pSrc.addrsEq.symm⟩
    let pSrc' : PendingSourceCheck mem c₀ s' q' :=
      ⟨pSrc.raw4, pSrc.raw6, pSrc.rawAddrs, pSrc.old4, pSrc.old6, pSrc.oldAddrs, pSrc.targetAddrs,
        by rw [hs'Eq], by rw [hs'Eq], by rw [hs'Eq], pSrc.readsTarget, by rw [hLv]; exact pSrc.targetOk,
        by rw [hLv]; exact queueSourcesCompatible_of_subset hSub pSrc.queueCompat⟩
    refine ⟨hp, es, q', tagged', ⟨hRun', hKept', .pendingCheck pSrc' (by rw [hRest']; exact mode')⟩,
      rewrapPending hLv hSub hSrcSame (fun _ _ _ => by rw [hs'Eq]) mode', hLv, hLt, fun h0 => ?_⟩
    obtain ⟨hSl, hFit⟩ := hPost (by rw [hs'Eq] at h0; exact h0); exact ⟨hSl, by rw [hs'Eq]; exact hFit⟩

/-- Exact `Udp.pull` step from a `.normal` pending IP SEND refusal (`send_error_at ≠ UNFIT`)
in BOTH `.synced` and `.pendingCheck` modes. -/
theorem UdpConfiguredRel.pull_ip_refusal_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {now : U64} {p : layer.Pulled Ab} {reason : Nr}
    (rows : RowsOk (uRows mem)) (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged)
    (hErr : s.send_error = some reason) (hNotUnfit : s.send_error_at ≠ UNFIT)
    (run : (UdpTakes mem).pull s now = ok (p, s')) :
    p = .Up (.IpResult (some s.send_error_at) (.Refused reason)) ∧
    ∃ es q' tagged',
      let h' := h ++ [.above (.call (.inr ())), .up (.answer (.inr p))]
      UdpConfiguredRel mem c₀ facts₀ n s' (l ++ es) h' q' tagged' ∧
      (∀ raw4 raw6 ta, HasPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 ta →
        HasPendingSources mem c₀ s' q' (ups (projectUdpHistory h')) n tagged' raw4 raw6 ta) ∧
      q'.live = q.live ∧
      2 * q'.res.pending.length + q'.res.udp.errors.length < 2 * q.res.pending.length + q.res.udp.errors.length ∧
      (s'.send_error = none → q'.res.ReportSlotSound) := by
  have stepIp : ∀ {u u' : UdpState}, u.send_error = some reason → u.send_error_at ≠ UNFIT →
      UdpSizeMode mem (cfgWithLive c₀ q.live) u q.res (ups (projectUdpHistory h)) n tagged →
      (UdpTakes mem).pull u now = ok (p, u') →
      p = .Up (.IpResult (some u.send_error_at) (.Refused reason)) ∧
      ∃ es q' tagged',
        let h' := h ++ [.above (.call (.inr ())), .up (.answer (.inr p))]
        q'.live = q.live ∧ (∀ x, x ∈ q'.res.udp.sending → x ∈ q.res.udp.sending) ∧
        2 * q'.res.pending.length + q'.res.udp.errors.length < 2 * q.res.pending.length + q.res.udp.errors.length ∧
        Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) (l ++ es) q' ∧
        Kept (udpConfiguredForm facts₀ c₀) udpPullReading (l ++ es) h' ∧
        UdpSizeMode mem (cfgWithLive c₀ q'.live) u' q'.res (ups (projectUdpHistory h')) n tagged' ∧
        (u'.send_error = none → q'.res.ReportSlotSound) := by
    intro u u' huErr huNotUnfit sm hpull
    cases sm with
    | unfit _ _ atU _ _ _ _ => exact (huNotUnfit atU).elim
    | normal _ body =>
      let report : Ab := .IpResult (some u.send_error_at) (.Refused reason)
      rw [pull_ip_refusal_effect mem u now huErr huNotUnfit] at hpull
      obtain ⟨uPost, hqf, hok⟩ := Library.bind_ok_inv hpull; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
      obtain ⟨delivered, simCleared, _⟩ := deliver_pending_ip_refusal_sim mem body.sim huErr
      let c := cfgWithLive c₀ q.live
      let cleared : Udp.Host.RunWithResolution :=
        { q.res with udp := { q.res.udp with host := { q.res.udp.host with sent := q.res.udp.host.sent - 1 }, errors := [] } }
      let qMid : RunWithConfig := { res := cleared, live := q.live }
      let evDel : Udp.Host.ResolutionEvent Msg := .ordinary (.deliverError (ipSendRefusalOf reason))
      let evs1 : List UdpConfiguredEvent := [.pull (.reportPull none), .pull (.base evDel)]
      let h' : List UdpPullHistoryItem := h ++ [.above (.call (.inr ())), .up (.answer (.inr (.Up report)))]
      have hRun1 : Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) (l ++ evs1) qMid := by
        simpa only [evs1, List.append_assoc, List.singleton_append] using
          Rfc.Runs.snoc (Rfc.Runs.snoc rel.run (show UdpConfiguredEvent.step facts₀ c₀ q (.pull (.reportPull none)) q from rfl))
            (show UdpConfiguredEvent.step facts₀ c₀ q (.pull (.base evDel)) qMid from ⟨rfl, body.agrees, body.agrees, trivial, delivered, rfl⟩)
      have hRead : udpPullReading.up (.answer (.inr (.Up report))) (.inl (.result (.sendError (.passedUp (ipSendRefusalOf reason))))) := by
        cases reason <;> rfl
      have hKept1 : Kept (udpConfiguredForm facts₀ c₀) udpPullReading (l ++ evs1) h' :=
        kept_append_cfg_events rel.kept ⟨_, hRun1⟩ rfl rfl (.cons hRead .nil) .nil
      have hUpsEq : ups (projectUdpHistory h') = ups (projectUdpHistory h) ++ [.record report] := by
        simp only [h', projectUdpHistory_append, projectUdpHistory_pull_call, ups_append]; rfl
      have bodyCleared : UdpSizeNormalBody mem c { u with send_error := none } cleared (ups (projectUdpHistory h')) n tagged :=
        ⟨by rw [hUpsEq]; exact simCleared, body.agrees, body.queueMap, body.heads,
          fun i sock hi hr => row_congr (body.fifo i sock hi hr) rfl (by rw [hUpsEq, handlePort_append]),
          body.tailsReady, body.tagPresent, body.emptyReady⟩
      obtain ⟨es2, qFinal, taggedFinal, hLvEq, hSub2, hDelta, hRunF, hKeptF, modeF, hSlotF⟩ :=
        cfg_queue_failed_v6_step rows hRun1 hKept1 rfl bodyCleared hqf
      have hErrsOld : q.res.udp.errors = [ipSendRefusalOf reason] := by rw [body.sim.errs, huErr]
      have hRank : 2 * qFinal.res.pending.length + qFinal.res.udp.errors.length <
          2 * q.res.pending.length + q.res.udp.errors.length := by
        rcases hDelta with ⟨_, hLenEq, hErr0⟩ | ⟨hLenSucc, hErr1⟩
        · rw [hErr0, hErrsOld, hLenEq]; change 2 * q.res.pending.length + 0 < 2 * q.res.pending.length + 1; omega
        · rw [hErr1, hErrsOld]; change 2 * qFinal.res.pending.length + 1 < 2 * q.res.pending.length + 1
          change qFinal.res.pending.length + 1 = q.res.pending.length at hLenSucc; omega
      exact ⟨rfl, evs1 ++ es2, qFinal, taggedFinal, hLvEq, hSub2, hRank,
        by simpa only [List.append_assoc] using hRunF, by simpa only [List.append_assoc] using hKeptF, modeF, hSlotF⟩
  have rewrapPending : ∀ {sOld' : UdpState} {q' : RunWithConfig} {tagged' : List (Usize × Udp.Host.PendingSend)}
      {h' : List UdpPullHistoryItem} (hLv : q'.live = q.live)
      (hSub : ∀ x, x ∈ q'.res.udp.sending → x ∈ q.res.udp.sending)
      (hSrcSame : s'.source4 = s.source4 ∧ s'.source6 = s.source6 ∧ s'.addresses = s.addresses)
      (hEqOld : ∀ (v4 : U32) (v6 : U128) (ad : Addr),
        ({ s' with source4 := v4, source6 := v6, addresses := ad } : UdpState) =
        { sOld' with source4 := v4, source6 := v6, addresses := ad })
      (mode' : UdpSizeMode mem (cfgWithLive c₀ q'.live) sOld' q'.res (ups (projectUdpHistory h')) n tagged'),
      ∀ raw4 raw6 ta, HasPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 ta →
        HasPendingSources mem c₀ s' q' (ups (projectUdpHistory h')) n tagged' raw4 raw6 ta := by
    rintro sOld' q' tagged' h' hLv hSub ⟨hS4, hS6, hSA⟩ hEqOld mode' raw4 raw6 ta ⟨p2, rfl, rfl, rfl, sm2⟩
    have hSameOld : p2.old4 = (cfgWithLive c₀ q.live).s4 ∧ p2.old6 = (cfgWithLive c₀ q.live).s6 ∧
        UdpEffect.ReadsAs mem.AddressListInst p2.oldAddrs (cfgWithLive c₀ q.live).addrs := by
      cases sm2 with
      | normal _ b => exact ⟨b.sim.config.source4, b.sim.config.source6, b.sim.config.addresses⟩
      | unfit _ _ _ _ _ _ b => exact ⟨b.sim.config.source4, b.sim.config.source6, b.sim.config.addresses⟩
    refine ⟨⟨p2.raw4, p2.raw6, p2.rawAddrs, p2.old4, p2.old6, p2.oldAddrs, p2.targetAddrs,
      hS4.trans p2.src4Eq, hS6.trans p2.src6Eq, hSA.trans p2.addrsEq, p2.readsTarget,
      by rw [hLv]; exact p2.targetOk, by rw [hLv]; exact queueSourcesCompatible_of_subset hSub p2.queueCompat⟩,
      rfl, rfl, rfl, ?_⟩
    rw [hEqOld p2.old4 p2.old6 p2.oldAddrs]
    exact rewrap_udp_size_mode_sources mode' (by rw [hLv]; exact hSameOld.1)
      (by rw [hLv]; exact hSameOld.2.1) (by rw [hLv]; exact hSameOld.2.2)
  cases rel.mode with
  | synced sm =>
    obtain ⟨hp, es, q', tagged', hLv, hSub, hRk, hRun', hKept', mode', hSl⟩ := stepIp hErr hNotUnfit sm run
    have hSrcSame : s'.source4 = s.source4 ∧ s'.source6 = s.source6 ∧ s'.addresses = s.addresses := by
      have hEff := pull_ip_refusal_effect mem s now hErr hNotUnfit; rw [hEff] at run
      obtain ⟨_, hqf, hok⟩ := Library.bind_ok_inv run; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
      obtain ⟨uOld, _, huEq, _⟩ := udp_queue_failed_v6_sources_commute mem (u := { s with send_error := none })
        (v4 := s.source4) (v6 := s.source6) (addrs := s.addresses) rfl (by simpa using hqf)
      rw [huEq]; exact ⟨rfl, rfl, rfl⟩
    exact ⟨hp, es, q', tagged', ⟨hRun', hKept', .synced mode'⟩,
      rewrapPending hLv hSub hSrcSame (fun _ _ _ => rfl) mode', hLv, hRk, hSl⟩
  | pendingCheck pSrc sm =>
    have hsEq := udp_eq_with_sources (o4 := pSrc.old4) (o6 := pSrc.old6) (oa := pSrc.oldAddrs)
      pSrc.src4Eq pSrc.src6Eq pSrc.addrsEq
    have hrun' := run; rw [hsEq] at hrun'
    obtain ⟨sOld', hpullOld, hs'Eq, h4o, h6o, hao⟩ :=
      udp_pull_error_sources_commute mem (u := { s with source4 := pSrc.old4, source6 := pSrc.old6, addresses := pSrc.oldAddrs }) hErr hrun'
    obtain ⟨hp, es, q', tagged', hLv, hSub, hRk, hRun', hKept', mode', hSl⟩ :=
      stepIp (u := { s with source4 := pSrc.old4, source6 := pSrc.old6, addresses := pSrc.oldAddrs }) hErr hNotUnfit sm hpullOld
    have hRest' : { s' with source4 := pSrc.old4, source6 := pSrc.old6, addresses := pSrc.oldAddrs } = sOld' := by
      rw [hs'Eq]; exact udp_restore_sources h4o h6o hao
    have hSrcSame : s'.source4 = s.source4 ∧ s'.source6 = s.source6 ∧ s'.addresses = s.addresses := by
      rw [hs'Eq]; exact ⟨pSrc.src4Eq.symm, pSrc.src6Eq.symm, pSrc.addrsEq.symm⟩
    exact ⟨hp, es, q', tagged', ⟨hRun', hKept', .pendingCheck
      ⟨pSrc.raw4, pSrc.raw6, pSrc.rawAddrs, pSrc.old4, pSrc.old6, pSrc.oldAddrs, pSrc.targetAddrs,
        by rw [hs'Eq], by rw [hs'Eq], by rw [hs'Eq], pSrc.readsTarget, by rw [hLv]; exact pSrc.targetOk,
        by rw [hLv]; exact queueSourcesCompatible_of_subset hSub pSrc.queueCompat⟩
      (by rw [hRest']; exact mode')⟩,
      rewrapPending hLv hSub hSrcSame (fun _ _ _ => by rw [hs'Eq]) mode',
      hLv, hRk, fun h0 => hSl (by rw [hs'Eq] at h0; exact h0)⟩

/-- Lift any `UdpSendErrorDrain` (`set_sizes_loop0` or `set_sizes_loop1`) across `UdpConfiguredRel`
in BOTH `.synced` and `.pendingCheck` modes, establishing `final.send_error = none`,
`ReportSlotSound`, exact two-phase report history, and `HasPendingSources` preservation. -/
theorem udp_send_error_drain_preserves_configured_rel
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u final : UdpState} {now : U64} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (hRows : RowsLawful (uRows mem)) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (rel : UdpConfiguredRel mem c₀ facts₀ n u l h q tagged) (drain : UdpSendErrorDrain mem now u final) :
    ∃ es q' tagged' reports,
      let h' := h ++ pullHistoryOfReports reports
      UdpConfiguredRel mem c₀ facts₀ n final (l ++ es) h' q' tagged' ∧
      (∀ raw4 raw6 ta, HasPendingSources mem c₀ u q (ups (projectUdpHistory h)) n tagged raw4 raw6 ta →
        HasPendingSources mem c₀ final q' (ups (projectUdpHistory h')) n tagged' raw4 raw6 ta) ∧
      final.send_error = none ∧ q'.live = q.live ∧
      (u.send_error = none → final = u ∧ es = [] ∧ q' = q ∧ tagged' = tagged ∧ reports = []) ∧
      (u.send_error ≠ none → q'.res.ReportSlotSound) ∧
      ∃ k ipReports,
        reports = List.replicate k (.Sent (.Refused .DoesNotFit)) ++ ipReports ∧
        (∀ r ∈ ipReports, ∃ hd why, r = .IpResult (some hd) (.Refused why)) ∧
        ((u.send_error = none ∨ u.send_error_at ≠ UNFIT) → k = 0) := by
  have rows := udpRowsOkOfLawful hRows
  induction drain generalizing l h q tagged with
  | @done u noErr =>
    exact ⟨[], q, tagged, [], by simpa [pullHistoryOfReports] using rel,
      (fun _ _ _ hp => by simpa [pullHistoryOfReports] using hp), noErr, rfl,
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩), (fun hne => (hne noErr).elim), 0, [], rfl,
      (fun _ hm => by cases hm), (fun _ => rfl)⟩
  | @step u mid out why had someErr hpull rest ih =>
    obtain ⟨p, hPull⟩ := pull_once_to_pull mem hpull
    by_cases hUnfit : u.send_error_at = UNFIT
    · obtain ⟨hp, es1, q1, tagged1, rel1, hPend1, hLv1, _, hSlot1⟩ := rel.pull_unfit_step rows hSendFacts someErr hUnfit hPull
      subst hp
      obtain ⟨es2, q2, tagged2, reports, rel2, hPend2, hOutNone, hLv2, hIdle2, hSlot2, k, ipR, hRepEq, hIpAll, _⟩ := ih rel1
      refine ⟨es1 ++ es2, q2, tagged2, .Sent (.Refused .DoesNotFit) :: reports,
        by simpa only [pullHistoryOfReports, List.flatMap_cons, List.append_assoc] using rel2,
        (fun r4 r6 ta hp => by simpa only [pullHistoryOfReports, List.flatMap_cons, List.append_assoc] using hPend2 r4 r6 ta (hPend1 r4 r6 ta hp)),
        hOutNone, hLv2.trans hLv1, (fun h0 => by rw [someErr] at h0; cases h0), ?_,
        k + 1, ipR, by rw [hRepEq, List.replicate_succ, List.cons_append], hIpAll,
        (fun hNot => by cases hNot with | inl h0 => rw [someErr] at h0; cases h0 | inr hne => exact (hne hUnfit).elim)⟩
      intro _; cases hMidErr : mid.send_error with
      | none => obtain ⟨_, _, hQEq, _, _⟩ := hIdle2 hMidErr; rw [hQEq]; exact (hSlot1 hMidErr).1
      | some _ => exact hSlot2 (by rw [hMidErr]; simp)
    · obtain ⟨hp, es1, q1, tagged1, rel1, hPend1, hLv1, _, hSlot1⟩ := rel.pull_ip_refusal_step rows someErr hUnfit hPull
      subst hp
      obtain ⟨es2, q2, tagged2, reports, rel2, hPend2, hOutNone, hLv2, hIdle2, hSlot2, k, ipR, hRepEq, hIpAll, hKZero⟩ := ih rel1
      have hNotUnf1 : mid.send_error = none ∨ mid.send_error_at ≠ UNFIT := by
        have hEff := pull_ip_refusal_effect mem u now someErr hUnfit; rw [hEff] at hPull
        obtain ⟨uPost, hQf, hok⟩ := Library.bind_ok_inv hPull
        obtain ⟨_, hmidEq⟩ := Library.ok_pair_inj hok
        have hSwap :
            ({ ({ u with send_error := none } : UdpState) with
              source4 := u.source4, source6 := u.source6, addresses := u.addresses } : UdpState) =
            { u with send_error := none } := by cases u; rfl
        rw [← hSwap] at hQf
        obtain ⟨uOld, _, huEq, hKeep⟩ := udp_queue_failed_v6_sources_commute mem
          (u := { u with send_error := none }) rfl hQf
        rw [← hmidEq, huEq]; exact hKeep
      have hk0 : k = 0 := hKZero hNotUnf1; subst hk0; simp only [List.replicate_zero, List.nil_append] at hRepEq
      refine ⟨es1 ++ es2, q2, tagged2, .IpResult (some u.send_error_at) (.Refused why) :: reports,
        by simpa only [pullHistoryOfReports, List.flatMap_cons, List.append_assoc] using rel2,
        (fun r4 r6 ta hp => by simpa only [pullHistoryOfReports, List.flatMap_cons, List.append_assoc] using hPend2 r4 r6 ta (hPend1 r4 r6 ta hp)),
        hOutNone, hLv2.trans hLv1, (fun h0 => by rw [someErr] at h0; cases h0), ?_,
        0, .IpResult (some u.send_error_at) (.Refused why) :: ipR, by rw [hRepEq]; rfl,
        (fun r hr => by rcases List.mem_cons.mp hr with rfl | hm; exact ⟨u.send_error_at, why, rfl⟩; exact hIpAll r hm),
        (fun _ => rfl)⟩
      intro _; cases hMidErr : mid.send_error with
      | none => obtain ⟨_, _, hQEq, _, _⟩ := hIdle2 hMidErr; rw [hQEq]; exact hSlot1 hMidErr
      | some _ => exact hSlot2 (by rw [hMidErr]; simp)

/-- Local ordinary-call preservation: clearing `too_big` preserves `UdpConfiguredRel` verbatim. -/
theorem UdpConfiguredRel.clear_too_big
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged) :
    UdpConfiguredRel mem c₀ facts₀ n { s with too_big := none } l h q tagged := by
  have bodyTooBig : ∀ {c : Cfg} {u : UdpState} {qr : Udp.Host.RunWithResolution} {ups : List Up'}
      {tg : List (Usize × Udp.Host.PendingSend)},
      UdpSizeNormalBody mem c u qr ups n tg → UdpSizeNormalBody mem c { u with too_big := none } qr ups n tg := by
    intro c u qr ups tg b
    exact ⟨by cases b.sim; constructor <;> assumption, b.agrees, b.queueMap, b.heads, b.fifo, b.tailsReady, b.tagPresent, b.emptyReady⟩
  have modeTooBig : ∀ {c : Cfg} {u : UdpState} {ups : List Up'},
      UdpSizeMode mem c u q.res ups n tagged → UdpSizeMode mem c { u with too_big := none } q.res ups n tagged := by
    intro c u ups sm; cases sm with
    | normal hN b => exact .normal hN (bodyTooBig b)
    | unfit st hE hA hI hAg hQm b => exact .unfit st hE hA hI hAg hQm (bodyTooBig b)
  refine ⟨rel.run, rel.kept, ?_⟩
  cases rel.mode with
  | synced sm => exact .synced (modeTooBig sm)
  | pendingCheck p sm => exact .pendingCheck ⟨p.raw4, p.raw6, p.rawAddrs, p.old4, p.old6, p.oldAddrs, p.targetAddrs,
      p.src4Eq, p.src6Eq, p.addrsEq, p.readsTarget, p.targetOk, p.queueCompat⟩ (modeTooBig sm)

/-- Native unblocking preserves the normal configured UDP state and its pending error. -/
theorem UdpConfiguredRel.unblocked_normal_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (hRows : RowsLawful (uRows mem)) (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged)
    (hSynced : UdpSizeMode mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged)
    (hNotUnfit : s.send_error = none ∨ s.send_error_at ≠ UNFIT) :
    ∃ s', Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok s' ∧
      UdpConfiguredRel mem c₀ facts₀ n s' l h q tagged ∧
      UdpSizeMode mem (cfgWithLive c₀ q.live) s' q.res (ups (projectUdpHistory h)) n tagged ∧
      s'.send_error = s.send_error := by
  have rows := udpRowsOkOfLawful hRows
  have body : UdpSizeNormalBody mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged := by
    cases hSynced with
    | normal _ b => exact b
    | unfit _ err atU _ _ _ _ => cases hNotUnfit with | inl h0 => rw [err] at h0; cases h0 | inr hne => exact (hne atU).elim
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
  by_cases quiet : s.deferred_at = core.num.U64.MAX
  · exact ⟨s, by simp [quiet], rel, .normal hNotUnfit body, rfl⟩
  · obtain ⟨next, cleared⟩ := clear_deferred_spec mem rows body.sim
    have original : ∀ {i nextSock}, i.val < n.val → (uRows mem).row next.rows i = ok (some nextSock) →
        ∃ sock, (uRows mem).row s.rows i = ok (some sock) ∧ nextSock = { sock with deferred := false } := by
      intro i nextSock inside slot; obtain ⟨old, _, access⟩ := rows.law.agree s.rows i
      cases old with
      | none => rw [(cleared.rows i inside).1 access.row] at slot; cases Library.ok_inj slot
      | some sock => rw [(cleared.rows i inside).2 sock access.row] at slot
                     exact ⟨sock, access.row, (Option.some.inj (Library.ok_inj slot)).symm⟩
    have mode : UdpSizeMode mem (cfgWithLive c₀ q.live) next q.res (ups (projectUdpHistory h)) n tagged := by
      refine .normal cleared.sim.config.send_error
        ⟨cleared.sim, body.agrees, body.queueMap, ?_, ?_, body.tailsReady, ?_, ?_⟩
      · intro i sock inside slot hne; obtain ⟨before, read, rfl⟩ := original inside slot; exact body.heads i before inside read hne
      · intro i sock inside slot; obtain ⟨before, read, rfl⟩ := original inside slot; exact row_deferred_congr (body.fifo i before inside read) false
      · intro entry present; obtain ⟨inside, sock, read⟩ := body.tagPresent entry present
        exact ⟨inside, { sock with deferred := false }, (cleared.rows entry.1 inside).2 sock read⟩
      · intro i sock inside slot hempty; obtain ⟨before, read, rfl⟩ := original inside slot; exact body.emptyReady i before inside read hempty
    exact ⟨next, by simp [quiet, cleared.clear], ⟨rel.run, rel.kept, .synced mode⟩, mode, cleared.send_error⟩

/-- Local ordinary-call preservation: `Layer.unblocked` preserves `.synced` + `.normal` `UdpConfiguredRel`. -/
theorem UdpConfiguredRel.unblocked_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (hRows : RowsLawful (uRows mem)) (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged)
    (hSynced : UdpSizeMode mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged)
    (hNotUnfit : s.send_error = none ∨ s.send_error_at ≠ UNFIT) :
    ∃ s', Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok s' ∧
      UdpConfiguredRel mem c₀ facts₀ n s' l h q tagged := by
  obtain ⟨s', returned, live, _, _⟩ := rel.unblocked_normal_step hRows hSynced hNotUnfit
  exact ⟨s', returned, live⟩

end ConfiguredDrain

#print axioms UdpConfiguredRel.pull_unfit_step
#print axioms UdpConfiguredRel.pull_ip_refusal_step
#print axioms udp_send_error_drain_preserves_configured_rel
#print axioms UdpConfiguredRel.clear_too_big
#print axioms UdpConfiguredRel.unblocked_normal_step
#print axioms UdpConfiguredRel.unblocked_step

end StackGlue.Poll
