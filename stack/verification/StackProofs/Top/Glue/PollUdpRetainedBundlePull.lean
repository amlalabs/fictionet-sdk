import StackProofs.Top.Glue.PollUdpRetainedSourceHead
import StackProofs.Top.Glue.PollUdpRetainedBundleSelect

/-! Raw `Takes.pull` (`MeetsRfc.pull`) and addressed report pull (`.inr ()` of
`udpApiWithPull`) on `RetainedUdpBundleState` / `RetainedUdpBundleRel` over
`retainedUdpForm`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedPull

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

private abbrev uRowsPl (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- What a pull tells of an event: the size is refused first, and the configured run reads the event as
one of `rfc/udp`. -/
def PulledEvent (e : RetainedUdpEvent) : Prop :=
  e.SizeFirst ∧ ∃ base, e.toConfigured = .pull (.base base)

/-- The configured run reads the events of a pull as events of `rfc/udp`. -/
theorem PulledEvent.base {es : List RetainedUdpEvent} (all : ∀ e ∈ es, PulledEvent e) :
    ∃ base : List (Udp.Host.ResolutionEvent Msg),
      es.map RetainedUdpEvent.toConfigured = (base.map UdpPullEvent.base).map UdpConfiguredEvent.pull := by
  induction es with
  | nil => exact ⟨[], rfl⟩
  | cons e es ih =>
    obtain ⟨one, read⟩ := (all e List.mem_cons_self).2
    obtain ⟨rest, reads⟩ := ih fun e' inside => all e' (List.mem_cons_of_mem _ inside)
    exact ⟨one :: rest, by rw [List.map_cons, read, reads]; rfl⟩

/-- Complete raw `Takes.pull` step on `RetainedUdpBundleState` over
`retainedUdpForm`. Handles pending IP/resolution refusals (with refill),
idle/sendable `.Nothing`, and unsendable bootstrap or withdrawn/unfit ordinary
sends (`.retainedRefuse ... .doesNotFit` or `.sourceNotLocal`). -/
theorem RetainedUdpBundleState.pull {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsPl mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) (now : U64) :
    ∃ p s' es q' tagged',
      (UdpTakes mem).pull s now = ok (p, s') ∧
      p ≠ .Taken ∧
      (p = .Nothing → es = [] ∧ q' = q ∧ tagged' = tagged) ∧
      RetainedUdpBundleState mem c₀ facts₀ n s' (l ++ es) (h ++ pulled p) q' tagged' ∧
      q'.live = q.live ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, PulledEvent e := by
  let c := cfgWithLive c₀ q.live
  let fLive := effectiveConfigFacts facts₀ c₀ q.live
  have hSf : fLive.sendFacts = sendFactsOf c := effectiveConfigFacts_sendFacts q.live hSendFacts
  cases hse : s.send_error with
  | some reason =>
    let report : Ab := .IpResult (some s.send_error_at) (.Refused reason)
    have hErrors : q.res.udp.errors = [ipSendRefusalOf reason] := by rw [st.body.errs, hse]
    have hSentPos : 0 < q.res.udp.host.sent := by
      have hb := st.body.sentBound; rw [hErrors, List.length_singleton] at hb; omega
    let cleared : Udp.Host.RunWithResolution :=
      { q.res with udp := { q.res.udp with host := { q.res.udp.host with sent := q.res.udp.host.sent - 1 }, errors := [] } }
    have delivered : Udp.Host.RunStep (Message := Msg) q.res.udp
        (.deliverError (ipSendRefusalOf reason)) cleared.udp :=
      Udp.Host.runStep_deliverError_iff.mpr
        { held := ⟨[], [], hErrors, rfl⟩, step := ⟨hSentPos, rfl, rfl⟩, sending := rfl, ephemeral_binds := rfl }
    let qMid : RunWithConfig := { res := cleared, live := q.live }
    let evDel : Udp.Host.ResolutionEvent Msg := .ordinary (.deliverError (ipSendRefusalOf reason))
    let h' : List UdpPullHistoryItem := h ++ [.up (.record report)]
    have stepped : RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base evDel))) qMid :=
      ⟨rfl, st.body.agrees, st.body.agrees, trivial, delivered, rfl⟩
    have hRun1 : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
        (l ++ [.configured (.pull (.base evDel))]) qMid :=
      Rfc.Runs.snoc st.run stepped
    have hRead : udpPullReading.up (.record report) (.inl (.result (.sendError (.passedUp (ipSendRefusalOf reason))))) := by
      cases reason <;> rfl
    have hKept1 : Kept (retainedUdpForm facts₀ c₀) udpPullReading
        (l ++ [.configured (.pull (.base evDel))]) h' :=
      kept_append_retained_events st.kept ⟨_, hRun1⟩ rfl rfl (.cons hRead .nil) .nil
    have hUpsEq : ups (projectUdpHistory h') = ups (projectUdpHistory h) ++ [.record report] := by
      simp only [h', projectUdpHistory_append, ups_append]; rfl
    have bodyCleared0 : RetainedUdpNormalBody mem c { s with send_error := none } cleared
        (ups (projectUdpHistory h)) n tagged :=
      { config := st.body.config,
        bootstrapMode := st.body.bootstrapMode, ephemeral := st.body.ephemeral, count := st.body.count,
        slots := st.body.slots, ports := st.body.ports, nodup := st.body.nodup, apart := st.body.apart,
        heldPorts := st.body.heldPorts, errs := rfl, sentBound := Nat.zero_le _, perm := st.body.perm,
        far := st.body.far, boot := st.body.boot, agrees := st.body.agrees, queueMap := st.body.queueMap,
        heads := st.body.heads, emptyRow := st.body.emptyRow,
        fifo := fun i sock hi hR => let r := st.body.fifo i sock hi hR; ⟨r.handle, r.rx, r.tx⟩,
        tailsReady := st.body.tailsReady, tagPresent := st.body.tagPresent, emptyReady := st.body.emptyReady }
    have bodyCleared : RetainedUdpNormalBody mem c { s with send_error := none } cleared
        (ups (projectUdpHistory h')) n tagged :=
      bodyCleared0.with_ups (fun hd => by rw [hUpsEq, handlePort_append])
    obtain ⟨sPost, hqf⟩ := bodyCleared.queue_failed_v6_returns rows rfl
    have hPull : (UdpTakes mem).pull s now = ok (.Up report, sPost) := by
      rw [pull_ip_refusal_effect mem s now hse, hqf, bind_ok]
    obtain ⟨es2, qFinal, taggedFinal, hLvEq, hDelta, hRunF, hKeptF, bodyF, hSlotF, wentF⟩ :=
      bodyCleared.queue_failed_v6_step rows hRun1 hKept1 rfl hqf
    have hSoundF : qFinal.res.ReportSlotSound := by
      cases hErr' : sPost.send_error with
      | none => exact hSlotF hErr'
      | some _ =>
        intro hEmp
        have hEq := bodyF.errs; rw [hErr'] at hEq; rw [hEq] at hEmp; cases hEmp
    refine ⟨.Up report, sPost, .configured (.pull (.base evDel)) :: es2, qFinal, taggedFinal,
      hPull, (fun h => by cases h), (fun h => by cases h), ?_, hLvEq,
      RetainedUdpEvent.went_append (RetainedUdpEvent.went_one stepped ⟨trivial, _, rfl⟩)
        (wentF.imp_right fun refills e inside => by obtain rfl := refills e inside; exact ⟨trivial, _, rfl⟩)⟩
    simpa only [List.append_assoc, List.singleton_append, pulled] using
      RetainedUdpBundleState.mk hRunF hKeptF bodyF hSoundF
  | none =>
    obtain ⟨s1, r, hss⟩ := select_sender_retained rows st.body now
    have hse1 : s1.send_error = none := hss.send_error.trans hse
    rcases r with _ | at'
    · refine ⟨.Nothing, s1, [], q, tagged, ?_, (fun h => by cases h), (fun _ => ⟨rfl, rfl, rfl⟩),
        ⟨by simpa using st.run, by simpa only [List.append_nil, pulled] using st.kept,
         by simpa only [List.append_nil, pulled] using hss.body, st.slotSound⟩, rfl, RetainedUdpEvent.went_none q⟩
      simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull, hse]
      rw [hss.sel]; simp
    · obtain ⟨hatn, sock, hsock, hne⟩ := hss.found
      obtain ⟨es, met, pay, hTx⟩ := (hss.body.fifo at' sock hatn hsock).tx
      cases es with
      | nil => exact (hne (UScalar.eq_of_val_eq (by simpa using hTx.view.len))).elim
      | cons m rest =>
        have hfr := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hTx.view
        have hfirst : Udp.first mem s1 at' = ok (some m) := (first_effect mem _ _ _).mpr (.socket hsock hfr)
        have hB := hss.body.boot.mode
        have hrow1 : ∀ i, ∃ o, (uRowsPl mem).row s1.rows i = ok o := fun i =>
          let ⟨o, _, acc⟩ := rows.law.agree s1.rows i; ⟨o, acc.row⟩
        have hunsp : unspecified_source mem m s1.bootstrap = ok (unspecOf m.entry && acquiringOf c.boot) := by
          rw [← UdpLayerMemory.with_boot mem hB]
          exact unspecified_source_spec mem c.boot m s1.bootstrap hss.body.bootstrapMode
        have dropAndRecheck : ∀ (reason : Udp.Host.SendRefusal) (ab : Ab)
            (hReadAb : udpPullReading.up (.record ab) (.inl (.result (.send (.refused reason)))))
            (hNotLocal : Bool)
            (hAns : answerOf at' m false hNotLocal = .Up ab)
            (hVerdict : Verdict mem s1 at' m false false hNotLocal)
            (hFirst : ∀ pay2 packet, m.offset.val + m.len.val ≤ pay2.length →
              RetainedSendOf c q.res.udp.host.ports q.res.udp.host.bootstrap pay2 m packet →
              reason = .doesNotFit ∨ Udp.Host.SendFits
                (sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap packet.request) packet.request)
            (hAllow : ∀ pay2 packet, m.offset.val + m.len.val ≤ pay2.length →
              RetainedSendOf c q.res.udp.host.ports q.res.udp.host.bootstrap pay2 m packet →
              RetainedSendAllowed (sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap packet.request)
                packet.taken (.refused reason)),
            ∃ s2 es' q' tagged',
              Udp.unsendable mem s1 at' now = ok (.Up ab, s2) ∧
              RetainedUdpBundleState mem c₀ facts₀ n s2 (l ++ es') (h ++ [.up (.record ab)]) q' tagged' ∧
              q'.live = q.live ∧
              Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es' q' ∧ ∀ e ∈ es', PulledEvent e := by
          intro reason ab hReadAb hNotLocal hAns hVerdict hFirst hAllow
          obtain ⟨o1, back1, acc1⟩ := rows.law.agree s1.rows at'
          obtain rfl := Library.ok_inj (acc1.row.symm.trans hsock)
          obtain ⟨qPop, hPop, _⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
            mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
            mem.coreconvertAsMutSelf_PayloadSliceU8Inst hTx.view
          have href := refuse_spec mem s1 at' sock back1 acc1.row_mut qPop hPop
          let uRef : UdpState := { s1 with rows := back1 (some { sock with tx := qPop, wait_v6 := .None }) }
          obtain ⟨earlier, packet, later, m2, pay2, hSplit, hNoEarlier, _, hFront2, hSend2, hBnd2, bodyRef, _⟩ :=
            hss.body.pop_at_row rows hatn hsock hne href none s1.send_error_at q.res.udp.host.sent [] rfl
              (Nat.zero_le _)
          rw [hfr] at hFront2; obtain rfl := Option.some.inj (Library.ok_inj hFront2)
          have hURefEq : { uRef with send_error := none, send_error_at := s1.send_error_at } = uRef := by
            cases s1; simp only [uRef] at *; cases hse1; rfl
          rw [hURefEq] at bodyRef
          have hRowRef : (uRowsPl mem).row uRef.rows at' = ok (some { sock with tx := qPop, wait_v6 := .None }) := by
            show (uRowsPl mem).row (back1 (some { sock with tx := qPop, wait_v6 := .None })) at' = _
            rw [(rows.law.write s1.rows at' sock back1 acc1.row_mut _).rows at', ite_eq_left rfl]
          obtain ⟨o2, back2, acc2⟩ := rows.law.agree uRef.rows at'
          obtain rfl := Library.ok_inj (acc2.row.symm.trans hRowRef)
          obtain ⟨sock', hck2, _, _, _, _, _, _, _, _, bodyCk⟩ :=
            bodyRef.socket_check_source_row hM rows hatn hRowRef acc2.row_mut
          have hUn : Udp.unsendable mem s1 at' now = ok (.Up ab, { uRef with rows := back2 (some sock') }) := by
            rw [← hAns]
            exact unsendable_of_run mem (.checked hVerdict (.dropped href) (.some acc2.row_mut hck2))
          have hNotFailed : packet.resolution.isFailed = false := by
            have hErrNil : q.res.udp.errors = [] := by rw [st.body.errs, hse]
            have hIn : packet ∈ q.res.pending := by
              rw [← hss.body.queueMap, hSplit, List.map_append, List.map_cons]
              exact List.mem_append_right _ List.mem_cons_self
            exact st.slotSound hErrNil packet hIn
          let sf := sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap packet.request
          let ev : RetainedUdpEvent := .retainedRefuse sf packet.request (some (toAddress m.local)) packet.ended reason
          let tagged' := earlier ++ later
          let qRes' : Udp.Host.RunWithResolution :=
            { udp := { q.res.udp with sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken, errors := [] }
              pending := tagged'.map Prod.snd }
          let q' : RunWithConfig := { res := qRes', live := q.live }
          have hErrsNil : q.res.udp.errors = [] := by rw [st.body.errs, hse]
          have hUdpEq : qRes'.udp = { q.res.udp with sending := (earlier.map Prod.snd ++ later.map Prod.snd).map Udp.Host.PendingSend.taken } := by
            dsimp only [qRes', tagged', List.map_append]
            rw [← hErrsNil, List.map_append]
          have hStep : RetainedUdpEvent.step facts₀ c₀ q ev q' :=
            ⟨rfl, st.body.agrees, rfl, (by rw [hSf]), earlier.map Prod.snd, packet, later.map Prod.snd,
              (by rw [← hss.body.queueMap, hSplit, List.map_append, List.map_cons]),
              congrArg (fun source => (packet.request, source)) hSend2.reported,
              rfl, hNotFailed, hAllow pay2.val packet hBnd2 hSend2,
              (by simp [q', qRes', tagged']), hUdpEq⟩
          have hRun' := Rfc.Runs.snoc st.run hStep
          have hKept' : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [ev]) (h ++ [.up (.record ab)]) :=
            kept_append_retained_events st.kept ⟨q', hRun'⟩ rfl rfl (.cons hReadAb .nil) .nil
          have bodyFinal : RetainedUdpNormalBody mem c { uRef with rows := back2 (some sock') } qRes'
              (ups (projectUdpHistory (h ++ [.up (.record ab)]))) n tagged' :=
            bodyCk.with_ups fun hd => by
              rw [projectUdpHistory_append, ups_append]; exact handlePort_append _ _ _
          have hSound' : qRes'.ReportSlotSound := fun _ p hp => by
            have hIn : p ∈ q.res.pending := by
              rw [← hss.body.queueMap, hSplit, List.map_append, List.map_cons]
              rw [show qRes'.pending = earlier.map Prod.snd ++ later.map Prod.snd by simp [qRes', tagged']] at hp
              rcases List.mem_append.mp hp with hL | hR
              · exact List.mem_append_left _ hL
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
            exact st.slotSound hErrsNil p hIn
          exact ⟨{ uRef with rows := back2 (some sock') }, [ev], q', tagged', hUn,
            ⟨hRun', hKept', bodyFinal, hSound'⟩, rfl,
            RetainedUdpEvent.went_one hStep ⟨hFirst pay2.val packet hBnd2 hSend2, _, rfl⟩⟩
        by_cases hU : (unspecOf m.entry && acquiringOf c.boot) = true
        · have hus : unspecified_source mem m s1.bootstrap = ok true := by rw [hunsp, hU]
          obtain ⟨b, hb, hbv⟩ : ∃ b, Udp.sendable_unspecified mem s1 m = ok b ∧
              (b = true ↔ (bootOf m.entry && acquiringOf c.boot) = true ∧
                BootsNow (uRowsPl mem) s1.rows n m ∧ fits_family m.remote m.len s1.size4_max s1.size6_max = ok true) := by
            rw [← UdpLayerMemory.with_boot mem hB]
            exact sendable_unspecified_spec mem c.boot s1 hss.body.bootstrapMode m n hss.body.count hrow1
          cases b with
          | true =>
            refine ⟨.Nothing, s1, [], q, tagged, ?_, (fun h => by cases h), (fun _ => ⟨rfl, rfl, rfl⟩),
              ⟨by simpa using st.run, by simpa only [List.append_nil, pulled] using st.kept,
               by simpa only [List.append_nil, pulled] using hss.body, st.slotSound⟩, rfl, RetainedUdpEvent.went_none q⟩
            simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull, hse]
            rw [hss.sel]; simp [hfirst, hus, hb]
          | false =>
            obtain ⟨fit, hfit, _⟩ := fits_family_ok m.remote m.len s1.size4_max s1.size6_max
            have hVer : Verdict mem s1 at' m false false fit :=
              .unspecified ((first_copy_ok mem _ _ _).mpr hfirst) hus hfit
            cases fit with
            | false =>
              obtain ⟨s2, es', q', tagged', hUn, st', hLv⟩ := dropAndRecheck .doesNotFit
                (.Unsent at' .DoesNotFit m.remote) rfl false rfl hVer (fun _ _ _ _ => .inl rfl) fun pay2 packet hBnd2 hSend2 => by
                  have hNotFit : ¬ Udp.Host.SendFits (sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap packet.request) packet.request := by
                    intro hF
                    have hT := (hSend2.fits_family_iff hBnd2).mpr hF
                    rw [hss.body.config.size4_max, hss.body.config.size6_max] at hfit
                    rw [hT] at hfit; cases Library.ok_inj hfit
                  exact (retainedSendAllowed_agrees_with_existing_on_compatible hSend2.reported).1.mpr
                    (current_rfc_replay_unfit_doesNotFit hNotFit).1
              refine ⟨.Up (.Unsent at' .DoesNotFit m.remote), s2, es', q', tagged', ?_, (fun h => by cases h),
                (fun h => by cases h), st', hLv⟩
              simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull, hse]
              rw [hss.sel]; simp [hfirst, hus, hb, hUn]
            | true =>
              obtain ⟨s2, es', q', tagged', hUn, st', hLv⟩ := dropAndRecheck .sourceNotLocal
                (.Unsent at' .SourceNotLocal m.remote) rfl true rfl hVer
                (fun _ _ hBnd2 hSend2 => .inr ((hSend2.fits_family_iff hBnd2).mp
                  (by rw [← hss.body.config.size4_max, ← hss.body.config.size6_max]; exact hfit))) fun pay2 packet hBnd2 hSend2 => by
                  obtain ⟨o, hEnt, hSp, _, _, _, hKind⟩ := hSend2.outbound
                  have hAcq : c.boot = .Acquiring := by
                    cases hc : c.boot <;> simp [hc, acquiringOf] at hU; rfl
                  rcases hKind with hbs | hrv | ⟨hH, _, _, _⟩ | ⟨hW, _, _, _⟩
                  · have hNotBn : ¬ BootsNow (uRowsPl mem) s1.rows n m := fun hBn => by
                      have hT : true = false := (hbv.mpr ⟨by simp [hEnt, hbs.unspecified, bootOf, hAcq, acquiringOf], hBn, hfit⟩).symm
                      cases hT
                    have hBootF : (sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap packet.request).bootstrap = false := by
                      cases hBf : (sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap packet.request).bootstrap with
                      | false => rfl
                      | true =>
                        exfalso; apply hNotBn
                        simp only [sendFactsOf, List.any_eq_true, beq_iff_eq] at hBf
                        obtain ⟨bp, hBpMem, hBpEq⟩ := hBf
                        obtain ⟨j, sj, hba, rfl⟩ := (hss.body.boot.ports bp).mp hBpMem
                        change sj.port.val = packet.request.srcPort at hBpEq
                        have hPort : sj.port = o.srcPort := UScalar.eq_of_val_eq (hBpEq.trans hSp.symm)
                        refine ⟨hbs.boot_send, j, sj, ⟨hba.lt, hba.row, ?_, ?_, hba.acquiring⟩⟩
                        · simpa only [hEnt, portOfEntry] using hPort
                        · simpa only [hEnt, portOfEntry, ← hPort] using hba.bound
                    exact ((retainedSendAllowed_agrees_with_existing_on_compatible hSend2.reported).2.1 hbs.asked _).mpr
                      (current_rfc_replay_bootstrapRevoked_refuse hSend2.reported hbs.asked hbs.zero (Or.inr hBootF)).1
                  · have hEndT : packet.taken.ended = true := by
                      rw [hSend2.ended]; simp [revokedEntry, hEnt, hrv.revoked]
                    exact ((retainedSendAllowed_agrees_with_existing_on_compatible hSend2.reported).2.1 hrv.boot.asked _).mpr
                      (current_rfc_replay_bootstrapRevoked_refuse hSend2.reported hrv.boot.asked hrv.boot.zero (Or.inl hEndT)).1
                  · exfalso; simp [hEnt, hH, unspecOf] at hU
                  · exfalso; simp [hEnt, hW, unspecOf] at hU
              refine ⟨.Up (.Unsent at' .SourceNotLocal m.remote), s2, es', q', tagged', ?_, (fun h => by cases h),
                (fun h => by cases h), st', hLv⟩
              simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull, hse]
              rw [hss.sel]; simp [hfirst, hus, hb, hUn]
        · have hus : unspecified_source mem m s1.bootstrap = ok false := by rw [hunsp]; simpa using hU
          obtain ⟨b, hb, hbv⟩ := sendable_spec mem s1 m
          cases b with
          | true =>
            refine ⟨.Nothing, s1, [], q, tagged, ?_, (fun h => by cases h), (fun _ => ⟨rfl, rfl, rfl⟩),
              ⟨by simpa using st.run, by simpa only [List.append_nil, pulled] using st.kept,
               by simpa only [List.append_nil, pulled] using hss.body, st.slotSound⟩, rfl, RetainedUdpEvent.went_none q⟩
            simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull, hse]
            rw [hss.sel]; simp [hfirst, hus, hb]
          | false =>
            have hSend0 : ∃ ps0, RetainedSendOf c q.res.udp.host.ports q.res.udp.host.bootstrap pay.val m ps0 := by
              cases hP : pendingAtRow at' tagged with
              | nil => rw [hP] at hTx; cases hTx.sends
              | cons ps0 _ => rw [hP] at hTx; cases hTx.sends with | cons hs0 _ => exact ⟨ps0, hs0⟩
            obtain ⟨ps0, hSend0⟩ := hSend0
            obtain ⟨o0, hEnt0, _, _, _, _, hKind0⟩ := hSend0.outbound
            have hNz0 : (toAddress m.local).zero = false := by
              rcases hKind0 with hbs | hrv | ⟨_, _, hNz, _⟩ | ⟨_, hNz, _, _⟩
              · exact absurd (by simp [hEnt0, hbs.unspecified, hbs.acquiring, unspecOf, acquiringOf]) hU
              · exact absurd (by simp [hEnt0, hrv.revoked, hrv.boot.acquiring, unspecOf, acquiringOf]) hU
              · exact hNz
              · exact hNz
            have hAwaits : Udp.awaits_source mem s1 m = ok false :=
              accepted_ordinary_never_awaits_source mem s1 m hNz0
            obtain ⟨fit, hfit, _⟩ := fits_family_ok m.remote m.len s1.size4_max s1.size6_max
            cases fit with
            | false =>
              have hHeldF : Udp.held_source mem s1 m = ok false :=
                held_source_false_of_unfit mem s1 m c.addrs hss.body.config.addresses hfit
              have hVer : Verdict mem s1 at' m false false false := by
                simpa using Verdict.specified ((first_copy_ok mem _ _ _).mpr hfirst) hus hHeldF hAwaits hfit
              obtain ⟨s2, es', q', tagged', hUn, st', hLv⟩ := dropAndRecheck .doesNotFit
                (.Unsent at' .DoesNotFit m.remote) rfl false rfl hVer (fun _ _ _ _ => .inl rfl) fun pay2 packet hBnd2 hSend2 => by
                  have hNotFit : ¬ Udp.Host.SendFits (sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap packet.request) packet.request := by
                    intro hF
                    have hT := (hSend2.fits_family_iff hBnd2).mpr hF
                    rw [hss.body.config.size4_max, hss.body.config.size6_max] at hfit
                    rw [hT] at hfit; cases Library.ok_inj hfit
                  exact (retainedSendAllowed_agrees_with_existing_on_compatible hSend2.reported).1.mpr
                    (current_rfc_replay_unfit_doesNotFit hNotFit).1
              refine ⟨.Up (.Unsent at' .DoesNotFit m.remote), s2, es', q', tagged', ?_, (fun h => by cases h),
                (fun h => by cases h), st', hLv⟩
              simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull, hse]
              rw [hss.sel]; simp [hfirst, hus, hb, hUn]
            | true =>
              obtain ⟨hW0, hAbs0, hChkU0⟩ : o0.check = .Withdrawn ∧ toAddress m.local ∉ hostAddressesOf c ∧
                  UdpEffect.checkOf c.s4 c.s6 c.addrs m.local = .Unchecked := by
                rcases hKind0 with hbs | hrv | ⟨hH, _, _, _⟩ | ⟨hW, _, hAbs, hChkU⟩
                · exact absurd (by simp [hEnt0, hbs.unspecified, hbs.acquiring, unspecOf, acquiringOf]) hU
                · exact absurd (by simp [hEnt0, hrv.revoked, hrv.boot.acquiring, unspecOf, acquiringOf]) hU
                · exfalso
                  have hT : true = false := (hbv.mpr ⟨Or.inl (by simp [hEnt0, hH, checkedOf]), hfit⟩).symm
                  cases hT
                · exact ⟨hW, hAbs, hChkU⟩
              have hHeldF : Udp.held_source mem s1 m = ok false := by
                unfold Udp.held_source
                rw [hSend0.sameFamily, bind_ok, hss.body.config.source4, hss.body.config.source6,
                  UdpEffect.check_eq hss.body.config.addresses, hChkU0, bind_ok,
                  bind_ok, hfit, bind_ok]; rfl
              have hNamed := udp_namedOf_of_nonzero hSend0.sameFamily hNz0
              have hVer : Verdict mem s1 at' m false false true := by
                simpa [hNamed] using Verdict.specified ((first_copy_ok mem _ _ _).mpr hfirst) hus hHeldF hAwaits hfit
              obtain ⟨s2, es', q', tagged', hUn, st', hLv⟩ := dropAndRecheck .sourceNotLocal
                (.Unsent at' .SourceNotLocal m.remote) rfl true rfl hVer
                (fun _ _ hBnd2 hSend2 => .inr ((hSend2.fits_family_iff hBnd2).mp
                  (by rw [← hss.body.config.size4_max, ← hss.body.config.size6_max]; exact hfit))) fun pay2 packet hBnd2 hSend2 =>
                  retainedSendAllowed_refuses_ordinary_lost_sourceNotLocal hSend2.reported hNz0 hAbs0
              refine ⟨.Up (.Unsent at' .SourceNotLocal m.remote), s2, es', q', tagged', ?_, (fun h => by cases h),
                (fun h => by cases h), st', hLv⟩
              simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull, hse]
              rw [hss.sel]; simp [hfirst, hus, hb, hUn]

/-- Exact `MeetsRfc.pull` clause for `RetainedUdpBundleRel` over
`retainedUdpForm facts₀ c₀` and `udpPullReading`. -/
theorem retainedUdpBundleRel_pull {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsPl mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (now : U64) (rel : RetainedUdpBundleRel mem c₀ facts₀ n s l h) :
    let r := retainedUdpForm facts₀ c₀
    ∃ p s' es, (UdpTakes mem).pull s now = ok (p, s') ∧
      RetainedUdpBundleRel mem c₀ facts₀ n s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ x, p = .Up x → ∀ why : Ur, True →
        ∃ s'' es', (UdpTakes mem).refused s' now why = ok s'' ∧
          RetainedUdpBundleRel mem c₀ facts₀ n s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  intro r
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨p, s', es, q', tagged', hPull, _, _, st', _⟩ := st.pull hM rows hSendFacts now
  refine ⟨p, s', es, hPull, ⟨q', tagged', st'⟩, retainedUdpForm_at _ _ _ _,
    st'.onTime hSendFacts _ _, fun x hp why _ => ?_⟩
  subst hp
  have refused := (st'.upper_refusal why).1
  exact ⟨s', [.configured (.pull (.base (.ordinary .upperRefusal)))], rfl,
    ⟨q', tagged', by simpa only [List.append_assoc, pulled, List.singleton_append] using refused⟩,
    retainedUdpForm_at _ _ _ _, refused.onTime hSendFacts _ _⟩

end RetainedPull

#print axioms RetainedUdpBundleState.pull
#print axioms retainedUdpBundleRel_pull

end StackGlue.Poll
