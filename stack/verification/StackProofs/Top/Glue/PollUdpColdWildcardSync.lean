import StackProofs.Top.Glue.PollUdpColdWildcardCheck

/-! # Cold UDP wildcard `InterfaceOf.sync_sockets_slow` continuation and drop elimination

Lifts whole-call `InterfaceOf.sync_sockets_slow` through a single tracked cold
wildcard occurrence (`ColdWildcardAdmissionRel` in `.unchecked` or `.syncedHeld`),
building `RetainedUdpSyncReportReceipt` directly from `sync_sockets_slow_factor`
and both native send-error drain runs (`preDrain` and `postDrain`):
- **Elimination (`droppedBeforePrepare`):** if `drop_unfit` pops the tracked
  wildcard before `prepare`, lower `Udp.pull` emits the exact report
  `.Sent (.Refused .DoesNotFit)` inside `preReports ++ postReports` (distinct
  from public `send_slice`'s `TooLarge`), and `ss'.udp.udp` enters
  `RetainedUdpBundleRel` directly;
- **Survived outcomes (`promotedHeld`, `stayedUnchecked`, `lostFallbackToUnchecked`):**
  every surviving ordinary row `j ≠ occ.slot` and ordinary entry on `occ.slot`
  rechecks via `RetainedSendOf.recheck`, while the tracked wildcard rechecks
  under the exact same-family check (nonzero & non-group fallback → `.Held`,
  otherwise `.Unchecked`, including loss of a previously held fallback, never
  classified as named `Withdrawn`) with unchanged family-zero `local`, `remote`,
  `port`, `offset`, `len`, and payload bytes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardSync

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsWcSy (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Native `Layer.unblocked` preserves `ColdWildcardTableState` (in `.unchecked`
or `.syncedHeld`) directly via `clear_deferred_loop_spec`. -/
theorem ColdWildcardTableState.unblocked_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {wcLog : List ColdWildcardEvent}
    (hRows : RowsLawful (uRowsWcSy mem))
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (st : ColdWildcardTableState mem c₀ facts₀ n s l h q tagged occ pos phase wcLog) :
    ∃ s', Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok s' ∧
      ColdWildcardTableState mem c₀ facts₀ n s' l h q tagged occ pos phase wcLog ∧
      s'.send_error = s.send_error := by
  have rows := udpRowsOkOfLawful hRows
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
  by_cases quiet : s.deferred_at = core.num.U64.MAX
  · exact ⟨s, by simp [quiet], st, rfl⟩
  · obtain ⟨rows', cl⟩ := clear_deferred_loop_spec mem rows n n.val 0#usize s.rows (by simp) (by scalar_tac) st.body.count
    let next : UdpState := { s with rows := rows', deferred_at := core.num.U64.MAX }
    have hClear : Udp.clear_deferred mem s = ok next := by unfold Udp.clear_deferred; simp [st.body.count, cl.loop, next]
    have hRowSome : ∀ {i sk}, i.val < n.val → (uRowsWcSy mem).row rows' i = ok (some sk) →
        ∃ sock, (uRowsWcSy mem).row s.rows i = ok (some sock) ∧ sk = { sock with deferred := false } := by
      intro i sk hi hR
      obtain ⟨old, _, acc⟩ := rows.law.agree s.rows i
      cases old with
      | none => rw [(cl.after i (by scalar_tac) hi).1 acc.row] at hR; cases Library.ok_inj hR
      | some sock =>
        rw [(cl.after i (by scalar_tac) hi).2 sock acc.row] at hR
        exact ⟨sock, acc.row, (Option.some.inj (Library.ok_inj hR)).symm⟩
    have hRowNone : ∀ {i}, i.val < n.val → (uRowsWcSy mem).row rows' i = ok none →
        (uRowsWcSy mem).row s.rows i = ok none := by
      intro i hi hR
      obtain ⟨old, _, acc⟩ := rows.law.agree s.rows i
      cases old with
      | none => exact acc.row
      | some sock => rw [(cl.after i (by scalar_tac) hi).2 sock acc.row] at hR; cases Library.ok_inj hR
    have body' : ColdWildcardBody mem (cfgWithLive c₀ q.live) next q.res (ups (projectUdpHistory h)) n tagged occ pos phase :=
      { slotLt := st.body.slotLt, config := st.body.config, bootstrapMode := st.body.bootstrapMode,
        ephemeral := st.body.ephemeral, count := cl.row_count, slots := cl.slots.trans st.body.slots,
        ports := fun p => by
          rw [st.body.ports p]; constructor
          · rintro ⟨i, sk, hb, rfl⟩
            exact ⟨i, { sk with deferred := false }, ⟨hb.lt, (cl.after i (by scalar_tac) hb.lt).2 sk hb.row, hb.bound⟩, rfl⟩
          · rintro ⟨i, sk, hb, rfl⟩
            obtain ⟨orig, hOrig, rfl⟩ := hRowSome hb.lt hb.row
            exact ⟨i, orig, ⟨hb.lt, hOrig, hb.bound⟩, rfl⟩,
        nodup := st.body.nodup,
        apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => by
          obtain ⟨oi, hOi, rfl⟩ := hRowSome hi hRi; obtain ⟨oj, hOj, rfl⟩ := hRowSome hj hRj
          exact st.body.apart i j oi oj hi hj hOi hOj hPi hPj hNe,
        heldPorts := st.body.heldPorts,
        errs := by rcases hPhase with rfl | rfl <;> exact st.body.errs,
        sentBound := st.body.sentBound, perm := st.body.perm, far := st.body.far,
        boot := ⟨st.body.boot.mode, fun p => by
            rw [st.body.boot.ports p]; constructor
            · rintro ⟨i, sk, hb, rfl⟩
              exact ⟨i, { sk with deferred := false },
                ⟨hb.lt, (cl.after i (by scalar_tac) hb.lt).2 sk hb.row, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
            · rintro ⟨i, sk, hb, rfl⟩
              obtain ⟨orig, hOrig, rfl⟩ := hRowSome hb.lt hb.row
              exact ⟨i, orig, ⟨hb.lt, hOrig, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩,
          fun i sk hi hR hAcq => by
            obtain ⟨orig, hOrig, rfl⟩ := hRowSome hi hR
            have hb := st.body.boot.acquiring i orig hi hOrig hAcq
            exact ⟨hb.port_ne, hb.address, hb.remote⟩⟩,
        agrees := st.body.agrees, queueMap := st.body.queueMap,
        headsOther := fun i sk hi hne hR hTxNe => by
          obtain ⟨orig, hOrig, rfl⟩ := hRowSome hi hR; exact st.body.headsOther i orig hi hne hOrig hTxNe,
        headAtSlot := fun sk hR => by
          obtain ⟨orig, hOrig, rfl⟩ := hRowSome st.body.slotLt hR
          rcases hPhase with rfl | rfl <;> exact st.body.headAtSlot orig hOrig,
        emptyRow := fun i hi hN => st.body.emptyRow i hi (hRowNone hi hN),
        fifoOther := fun i sk hi hne hR => by
          obtain ⟨orig, hOrig, rfl⟩ := hRowSome hi hR
          have r0 := st.body.fifoOther i orig hi hne hOrig
          obtain ⟨esR, metR, payR, hrq⟩ := r0.rx
          exact ⟨r0.handle, ⟨esR, metR, payR, ⟨hrq.view, hrq.cap, hrq.datagrams, hrq.unbound, hrq.held⟩⟩, r0.tx⟩,
        fifoAtSlot := by
          obtain ⟨orig, hOrig, hAt⟩ := st.body.fifoAtSlot
          refine ⟨{ orig with deferred := false }, (cl.after occ.slot (by scalar_tac) st.body.slotLt).2 orig hOrig, ?_⟩
          have liftRx : ∀ {sc}, ColdWildcardRow mem (cfgWithLive c₀ q.live) q.res.udp (ups (projectUdpHistory h))
              occ pos sc orig (pendingAtRow occ.slot tagged) →
              ColdWildcardRow mem (cfgWithLive c₀ q.live) q.res.udp (ups (projectUdpHistory h))
              occ pos sc { orig with deferred := false } (pendingAtRow occ.slot tagged) := fun r0 => by
            obtain ⟨esR, metR, payR, hrq⟩ := r0.rx
            exact ⟨r0.handle, ⟨esR, metR, payR, ⟨hrq.view, hrq.cap, hrq.datagrams, hrq.unbound, hrq.held⟩⟩, r0.tx⟩
          rcases hPhase with rfl | rfl
          · exact liftRx hAt
          · exact ⟨hAt.1, liftRx hAt.2⟩,
        tailsReady := st.body.tailsReady,
        tagPresent := fun e he => by
          obtain ⟨hi, orig, hOrig⟩ := st.body.tagPresent e he
          exact ⟨hi, { orig with deferred := false }, (cl.after e.1 (by scalar_tac) hi).2 orig hOrig⟩,
        emptyReady := fun i sk hi hR h0 => by
          obtain ⟨orig, hOrig, rfl⟩ := hRowSome hi hR; exact st.body.emptyReady i orig hi hOrig h0 }
    exact ⟨next, by simp [quiet, hClear], ⟨st.run, st.kept, st.notUnfit, body', st.slotSound⟩, rfl⟩

/-- Exhaustive native outcome of `InterfaceOf.sync_sockets_slow` on a single
tracked cold wildcard occurrence (`phase ∈ {.unchecked, .syncedHeld}`):
- `droppedBeforePrepare`: `drop_unfit` popped the wildcard and lower `Udp.pull`
  emitted `.Sent (.Refused .DoesNotFit)` at its exact position inside
  `preReports ++ postReports`, handing `u'` cleanly into `RetainedUdpBundleRel`;
- `promotedHeld`: survived with nonzero non-group same-family fallback → `.syncedHeld`;
- `stayedUnchecked`: survived from `.unchecked` with zero/group fallback → `.unchecked`;
- `lostFallbackToUnchecked`: survived from `.syncedHeld` after losing fallback → `.unchecked`
  (never classified as named `Withdrawn`). -/
inductive ColdWildcardSyncOutcome (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (u' : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (occ : ColdWildcardOccurrence) (pos : Nat) (phase : ColdWildcardPhase)
    (wcLog : List ColdWildcardEvent) (live : UdpLiveCfg)
    (preReports postReports : List Ab) : Prop where
  | droppedBeforePrepare (es : List RetainedUdpEvent) (repBefore repAfter : List Ab)
      (reportsSplit : preReports ++ postReports = repBefore ++ .Sent (.Refused .DoesNotFit) :: repAfter)
      (enteredRetained : RetainedUdpBundleRel mem c₀ facts₀ n u' (l ++ es)
        (h ++ pullHistoryOfReports (repBefore ++ repAfter)))
      (wcEvent : ColdWildcardEvent)
      (wcEventEq : wcEvent = .syncDropUnfit occ pos live)
  | promotedHeld (es : List RetainedUdpEvent) (pos' : Nat)
      (posLe : pos' ≤ pos)
      (fallbackOk : coldWildcardFallbackOk occ.family live.s4 live.s6 = true)
      (stillWildcard : ColdWildcardAdmissionRel mem c₀ facts₀ n u' (l ++ es)
        (h ++ pullHistoryOfReports (preReports ++ postReports))
        occ pos' .syncedHeld (wcLog ++ [.syncPromoteHeld occ pos pos' live]))
  | stayedUnchecked (es : List RetainedUdpEvent) (pos' : Nat)
      (wasUnchecked : phase = .unchecked)
      (posLe : pos' ≤ pos)
      (fallbackOff : coldWildcardFallbackOk occ.family live.s4 live.s6 = false)
      (stillWildcard : ColdWildcardAdmissionRel mem c₀ facts₀ n u' (l ++ es)
        (h ++ pullHistoryOfReports (preReports ++ postReports))
        occ pos' .unchecked (wcLog ++ [.syncStayUnchecked occ pos pos' live]))
  | lostFallbackToUnchecked (es : List RetainedUdpEvent) (pos' : Nat)
      (wasHeld : phase = .syncedHeld)
      (posLe : pos' ≤ pos)
      (fallbackOff : coldWildcardFallbackOk occ.family live.s4 live.s6 = false)
      (stillWildcard : ColdWildcardAdmissionRel mem c₀ facts₀ n u' (l ++ es)
        (h ++ pullHistoryOfReports (preReports ++ postReports))
        occ pos' .unchecked (wcLog ++ [.syncLoseFallback occ pos pos' live]))

/-- Whole-call `InterfaceOf.sync_sockets_slow` transition on
`ColdWildcardAdmissionRel` (`.unchecked` or `.syncedHeld`): constructs
`RetainedUdpSyncReportReceipt` directly from `sync_sockets_slow_factor` and
both native drain runs (`preDrain` and `postDrain`), installs
`ss'.tcp.host.device_mtu = s.cx.device_ip_mtu`, guarantees `ss'.udp.udp.send_error = none`,
and yields the exact 4-way `ColdWildcardSyncOutcome`. -/
theorem coldWildcardAdmission_sync_sockets_slow
    {R MB : Usize} {TM TE UE B G C O : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {wcLog : List ColdWildcardEvent}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sources : StackUdpSourcesValid s.stack)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (rel : ColdWildcardAdmissionRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
      ss.udp.udp l h occ pos phase wcLog)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    let live : UdpLiveCfg :=
      { s4 := UdpEffect.source4Of s.stack.sources.1 (addressListsOf s.stack.addresses),
        s6 := s.stack.sources.2, addrs := addressListsOf s.stack.addresses,
        z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 }
    ∃ preReports postReports addrs' uPre uSized uDrained uChecked tMtu,
      RetainedUdpSyncReportReceipt tcp udp s ss ss' addrs' uPre uSized uDrained uChecked
        tMtu preReports postReports ∧
      ColdWildcardSyncOutcome udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
        l h occ pos phase wcLog live preReports postReports ∧
      ss'.udp.udp.send_error = none := by
  intro live
  obtain ⟨q0, tagged0, st0⟩ := rel
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, steps⟩ := sync_sockets_slow_factor run
  have hReads := addresses ss.udp.udp.addresses s.stack.addresses addrs' steps.setAddresses
  have hOk := sources.targetCfgOk st0.body.config.cfg_ok.min_receive_buffer
  have pair := steps.unblocked s.stack.turn initControl.holder
  change (do
    let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked tMtu
    let u ← (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked uChecked
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
      s.stack.turn, initControl.holder⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _ at pair
  obtain ⟨_, _, pair⟩ := Library.bind_ok_inv pair
  obtain ⟨uUnblk, udpUnblocked, pair⟩ := Library.bind_ok_inv pair
  have sameUdp : uUnblk = ss'.udp.udp :=
    congrArg (fun p : TransportPair TM UM B G C O U P Rows Addr => p.second) (Library.ok_inj pair)
  have psSrc := st0.set_sources_pending hReads hOk
  obtain ⟨preRep, preTrace, hPreOut⟩ :=
    psSrc.drain_send_errors_ordered storage.rows hSendFacts hPhase (fun _ => st0.slotSound) steps.preDrain
  cases hPreOut with
  | droppedWildcard esPre qPre taggedPre repBPre repAPre hPreSplit relPre pendPre _ hSlPre =>
    obtain ⟨relSized, hPendSizedFn⟩ :=
      relPre.set_sizes_step s.stack.sizes.1 s.stack.sizes.2 (udpRowsOkOfLawful storage.rows)
        (Or.inl steps.preDrainEmpty) steps.setSizes
    have hPendSized := hPendSizedFn _ _ _ pendPre
    obtain ⟨esPost, qDrained, taggedDrained, postRep, postTrace, relDrained, hPendDrainedFn, _, _, hIdlePost, hSlotDrainedFn⟩ :=
      relSized.drain_send_errors_ordered storage.rows hSendFacts steps.postDrain
    have hPendDrained := hPendDrainedFn _ _ _ hPendSized
    have hSlotDrained : qDrained.res.ReportSlotSound := by
      cases hErrS : uSized.send_error with
      | none => obtain ⟨_, _, hQEq, _, _⟩ := hIdlePost hErrS; rw [hQEq]; exact hSlPre
      | some _ => exact hSlotDrainedFn (by rw [hErrS]; simp)
    obtain ⟨hRunChk, hKeptChk, bodyChk, hNUChk, hErrChk⟩ :=
      relDrained.check_sources_pending_step storage.metas storage.rows hPendDrained
        (Or.inl steps.postDrainEmpty) steps.checkSources
    have hChkNone : uChecked.send_error = none := hErrChk.trans steps.postDrainEmpty
    let stChk : RetainedUdpBundleState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n uChecked _ _ _ taggedDrained :=
      ⟨hRunChk, hKeptChk, hNUChk, bodyChk, hSlotDrained⟩
    obtain ⟨released, unblock, stRel, errRel⟩ := stChk.unblocked_step storage.rows
    have sameReleased : released = ss'.udp.udp := (Library.ok_inj (unblock.symm.trans udpUnblocked)).trans sameUdp
    rw [sameReleased] at stRel errRel
    refine ⟨preRep, postRep, addrs', uPre, uSized, uDrained, uChecked, tMtu,
      ⟨run, steps, hReads, preTrace, postTrace, sameUdp ▸ udpUnblocked⟩,
      .droppedBeforePrepare _ repBPre (repAPre ++ postRep) (by simp [hPreSplit, List.append_assoc])
        ⟨_, taggedDrained, by
          simpa only [pullHistoryOfReports, List.flatMap_append, List.append_assoc, List.singleton_append] using stRel⟩
        (.syncDropUnfit occ pos live) rfl,
      errRel.trans hChkNone⟩
  | survived esPre qPre taggedPre posPre hPosPreLe psPre _ hSlPre _ =>
    obtain ⟨posSized, hPosSizedLe, psSized⟩ :=
      psPre.set_sizes_step s.stack.sizes.1 s.stack.sizes.2 (udpRowsOkOfLawful storage.rows)
        hPhase steps.preDrainEmpty steps.setSizes
    obtain ⟨postRep, postTrace, hPostOut⟩ :=
      psSized.drain_send_errors_ordered storage.rows hSendFacts hPhase (fun _ => hSlPre) steps.postDrain
    cases hPostOut with
    | droppedWildcard esPost qDrained taggedDrained repBPost repAPost hPostSplit relDrained pendDrained _ hSlDrained =>
      obtain ⟨hRunChk, hKeptChk, bodyChk, hNUChk, hErrChk⟩ :=
        relDrained.check_sources_pending_step storage.metas storage.rows pendDrained
          (Or.inl steps.postDrainEmpty) steps.checkSources
      have hChkNone : uChecked.send_error = none := hErrChk.trans steps.postDrainEmpty
      let stChk : RetainedUdpBundleState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n uChecked _ _ _ taggedDrained :=
        ⟨hRunChk, hKeptChk, hNUChk, bodyChk, hSlDrained⟩
      obtain ⟨released, unblock, stRel, errRel⟩ := stChk.unblocked_step storage.rows
      have sameReleased : released = ss'.udp.udp := (Library.ok_inj (unblock.symm.trans udpUnblocked)).trans sameUdp
      rw [sameReleased] at stRel errRel
      refine ⟨preRep, postRep, addrs', uPre, uSized, uDrained, uChecked, tMtu,
        ⟨run, steps, hReads, preTrace, postTrace, sameUdp ▸ udpUnblocked⟩,
        .droppedBeforePrepare _ (preRep ++ repBPost) repAPost (by simp [hPostSplit, List.append_assoc])
          ⟨_, taggedDrained, by
            simpa only [pullHistoryOfReports, List.flatMap_append, List.append_assoc, List.singleton_append] using stRel⟩
          (.syncDropUnfit occ pos live) rfl,
        errRel.trans hChkNone⟩
    | survived esPost qDrained taggedDrained posDrained hPosDrainedLe psDrained _ hSlDrained hLvDrained =>
      have hPosTotal : posDrained ≤ pos := le_trans hPosDrainedLe (le_trans hPosSizedLe hPosPreLe)
      obtain ⟨hRunChk, hKeptChk, bodyChk, hChkNone⟩ :=
        psDrained.check_sources_step storage.metas storage.rows hPhase steps.postDrainEmpty steps.checkSources
      have hLvEq :
          ({ s4 := UdpEffect.source4Of s.stack.sources.1 (addressListsOf s.stack.addresses),
             s6 := s.stack.sources.2, addrs := addressListsOf s.stack.addresses,
             z4 := (cfgWithLive c₀ qDrained.live).z4,
             z6 := (cfgWithLive c₀ qDrained.live).z6 } : UdpLiveCfg) = live := by
        rw [hLvDrained]
        simp only [cfgWithLive, UdpLiveCfg.ofCfg, UdpLiveCfg.withSizes, live]
      rw [hLvEq] at hRunChk hKeptChk bodyChk
      cases hFb : coldWildcardFallbackOk occ.family live.s4 live.s6 with
      | true =>
        simp only [hFb, ↓reduceIte] at bodyChk
        let stChk : ColdWildcardTableState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
            uChecked _ _ _ taggedDrained occ posDrained .syncedHeld
            (wcLog ++ [.syncPromoteHeld occ pos posDrained live]) :=
          ⟨hRunChk, hKeptChk, Or.inl hChkNone, bodyChk, hSlDrained⟩
        obtain ⟨released, unblock, stRel, errRel⟩ := stChk.unblocked_step storage.rows (Or.inr rfl)
        have sameReleased : released = ss'.udp.udp :=
          (Library.ok_inj (unblock.symm.trans udpUnblocked)).trans sameUdp
        rw [sameReleased] at stRel errRel
        refine ⟨preRep, postRep, addrs', uPre, uSized, uDrained, uChecked, tMtu,
          ⟨run, steps, hReads, preTrace, postTrace, sameUdp ▸ udpUnblocked⟩,
          .promotedHeld _ posDrained hPosTotal hFb ⟨_, taggedDrained, by
            simpa only [pullHistoryOfReports, List.flatMap_append, List.append_assoc, List.singleton_append] using stRel⟩,
          errRel.trans hChkNone⟩
      | false =>
        simp only [hFb, Bool.false_eq_true, ↓reduceIte] at bodyChk
        rcases hPhase with rfl | rfl
        · let stChk : ColdWildcardTableState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
              uChecked _ _ _ taggedDrained occ posDrained .unchecked
              (wcLog ++ [.syncStayUnchecked occ pos posDrained live]) :=
            ⟨hRunChk, hKeptChk, Or.inl hChkNone, bodyChk, hSlDrained⟩
          obtain ⟨released, unblock, stRel, errRel⟩ := stChk.unblocked_step storage.rows (Or.inl rfl)
          have sameReleased : released = ss'.udp.udp :=
            (Library.ok_inj (unblock.symm.trans udpUnblocked)).trans sameUdp
          rw [sameReleased] at stRel errRel
          refine ⟨preRep, postRep, addrs', uPre, uSized, uDrained, uChecked, tMtu,
            ⟨run, steps, hReads, preTrace, postTrace, sameUdp ▸ udpUnblocked⟩,
            .stayedUnchecked _ posDrained rfl hPosTotal hFb ⟨_, taggedDrained, by
              simpa only [pullHistoryOfReports, List.flatMap_append, List.append_assoc, List.singleton_append] using stRel⟩,
            errRel.trans hChkNone⟩
        · let stChk : ColdWildcardTableState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
              uChecked _ _ _ taggedDrained occ posDrained .unchecked
              (wcLog ++ [.syncLoseFallback occ pos posDrained live]) :=
            ⟨hRunChk, hKeptChk, Or.inl hChkNone, bodyChk, hSlDrained⟩
          obtain ⟨released, unblock, stRel, errRel⟩ := stChk.unblocked_step storage.rows (Or.inl rfl)
          have sameReleased : released = ss'.udp.udp :=
            (Library.ok_inj (unblock.symm.trans udpUnblocked)).trans sameUdp
          rw [sameReleased] at stRel errRel
          refine ⟨preRep, postRep, addrs', uPre, uSized, uDrained, uChecked, tMtu,
            ⟨run, steps, hReads, preTrace, postTrace, sameUdp ▸ udpUnblocked⟩,
            .lostFallbackToUnchecked _ posDrained rfl hPosTotal hFb ⟨_, taggedDrained, by
              simpa only [pullHistoryOfReports, List.flatMap_append, List.append_assoc, List.singleton_append] using stRel⟩,
            errRel.trans hChkNone⟩

end ColdWildcardSync

#print axioms ColdWildcardPendingSync.check_sources_step
#print axioms ColdWildcardTableState.unblocked_step
#print axioms coldWildcardAdmission_sync_sockets_slow

end StackGlue.Poll
