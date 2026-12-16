import StackProofs.Top.Glue.PollUdpRetainedBundleCalls
import StackProofs.Top.Glue.PollUdpRetainedBundlePull
import UdpLayer.Step.Send

/-! `ToUdp.Send` and full addressed `udpApiWithPull` call handling
(`retainedUdpBundleRel_call`) on `RetainedUdpBundleState` /
`RetainedUdpBundleRel`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

private abbrev uRowsSnd (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `RetainedSendOf` is invariant under replacing payload backing bytes that
preserve the slice read at `m`. -/
theorem RetainedSendOf.with_pay {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {pay1 pay2 : List U8} {m : Meta} {ps : Udp.Host.PendingSend}
    (h : RetainedSendOf c ports boots pay1 m ps)
    (hOct : octetsOf pay2 m = octetsOf pay1 m) :
    RetainedSendOf c ports boots pay2 m ps :=
  { h with data := by rw [hOct]; exact h.data }

private theorem acquiring_of_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsSnd mem)) {n : Usize} {s : UdpState} {r0 : Rows}
    (hSame : SameNonTxRows mem n s.rows r0)
    (src : Option fictionet_core.addresses.Address) (port : U16)
    (dst : fictionet_core.addresses.Address) :
    Udp.acquiring_of mem s src port dst =
    Udp.acquiring_of mem { s with rows := r0 } src port dst := by
  have acquiring :
      Udp.find_acquiring mem s port = Udp.find_acquiring mem { s with rows := r0 } port := by
    unfold Udp.find_acquiring
    rw [hSame.count1, hSame.count2, bind_ok, bind_ok]
    rw [find_acquiring_loop_sameNonTx rows hSame port n.val 0#usize (by simp) (by scalar_tac)]
  cases src <;> simp only [Udp.acquiring_of, Udp.acquiring_sender, acquiring]

private theorem pendingAtRow_append_single (j i : Usize)
    (tagged : List (Usize × Udp.Host.PendingSend)) (ps : Udp.Host.PendingSend) :
    pendingAtRow i (tagged ++ [(j, ps)]) =
      if i = j then pendingAtRow i tagged ++ [ps] else pendingAtRow i tagged := by
  simp only [pendingAtRow, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  by_cases hE : i = j
  · subst hE; simp
  · have hNe : j ≠ i := Ne.symm hE; simp [hE, hNe]

/-- A single ready append to an actual socket row preserves the retained
normal table and adds exactly that packet at the row's FIFO tail. -/
theorem RetainedUdpNormalBody.append_ready_queue {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {up : List Up'}
    {n j : Usize} {s0 : Socket U P} {q1 : Queue U P} {t' : Rows}
    {tagged : List (Usize × Udp.Host.PendingSend)} {psNew : Udp.Host.PendingSend}
    (body : RetainedUdpNormalBody mem c s q up n tagged)
    (psReady : psNew.resolution = .ready)
    (hjn : j.val < n.val) (hjs0 : (uRowsSnd mem).row s.rows j = ok (some s0))
    (hcnt' : (uRowsSnd mem).count t' = ok n)
    (hrow' : ∀ i, (uRowsSnd mem).row t' i =
      if i = j then ok (some { s0 with tx := q1 }) else (uRowsSnd mem).row s.rows i)
    (hTxNew : ∃ es met pay, RetainedTxQueue mem c q.udp.host.ports q.udp.host.bootstrap q1
      (pendingAtRow j tagged ++ [psNew]) es met pay) :
    RetainedUdpNormalBody mem c { s with rows := t' }
      { udp := { q.udp with sending := q.udp.sending ++ [psNew.taken] }, pending := q.pending ++ [psNew] }
      up n (tagged ++ [(j, psNew)]) := by
  let tagged' := tagged ++ [(j, psNew)]
  let qRes' : Udp.Host.RunWithResolution :=
    { udp := { q.udp with sending := q.udp.sending ++ [psNew.taken] }, pending := q.pending ++ [psNew] }
  have hAgrees' : qRes'.agrees := by
    change (q.pending ++ [psNew]).map Udp.Host.PendingSend.taken = q.udp.sending ++ _
    rw [List.map_append, body.agrees]
    rfl
  have hSlots' : Udp.Host.udpSlotCount (uRowsSnd mem) t' = c.slotCount := by
    rw [udpSlotCount_replace (uRowsSnd mem) body.count hcnt' (fun i _ => by
      rw [hrow']; by_cases e : i = j
      · subst e; simp only [↓reduceIte]; exact ⟨fun _ => ⟨s0, hjs0⟩, fun _ => ⟨_, rfl⟩⟩
      · simp [e]), body.slots]
  have hTagPres' : ∀ e ∈ tagged', e.1.val < n.val ∧ ∃ sk, (uRowsSnd mem).row t' e.1 = ok (some sk) := by
    intro e he
    simp only [tagged', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with hOld | rfl
    · obtain ⟨hi, sk, hR⟩ := body.tagPresent e hOld
      refine ⟨hi, ?_⟩; rw [hrow']
      by_cases hE : e.1 = j
      · exact ⟨{ s0 with tx := q1 }, by rw [ite_eq_left hE]⟩
      · exact ⟨sk, by rw [ite_eq_right hE]; exact hR⟩
    · exact ⟨hjn, { s0 with tx := q1 }, by rw [hrow', ite_eq_left rfl]⟩
  have hQMap' : tagged'.map Prod.snd = qRes'.pending := by
    simp [tagged', qRes', List.map_append, body.queueMap]
  exact
    { config := body.config, bootstrapMode := body.bootstrapMode, ephemeral := body.ephemeral,
      count := hcnt', slots := hSlots',
      ports := fun p => by
        rw [body.ports p]; constructor
        · rintro ⟨i, si, hb, rfl⟩
          by_cases e : i = j
          · subst e
            have eq : si = s0 := Option.some.inj (Library.ok_inj (hb.row.symm.trans hjs0))
            subst si
            exact ⟨i, { s0 with tx := q1 }, ⟨hjn, by rw [hrow', ite_eq_left rfl], hb.bound⟩, rfl⟩
          · exact ⟨i, si, ⟨hb.lt, by rw [hrow', ite_eq_right e]; exact hb.row, hb.bound⟩, rfl⟩
        · rintro ⟨i, si, hb, rfl⟩
          have hRi := hb.row; rw [hrow'] at hRi
          by_cases e : i = j
          · subst e; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hRi; subst si
            exact ⟨i, s0, ⟨hjn, hjs0, hb.bound⟩, rfl⟩
          · rw [ite_eq_right e] at hRi; exact ⟨i, si, ⟨hb.lt, hRi, hb.bound⟩, rfl⟩
      nodup := body.nodup,
      apart := fun i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne => by
        rw [hrow'] at hs1 hs2
        by_cases e1 : i1 = j
        · subst e1; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hs1; subst s1
          rw [ite_eq_right (Ne.symm hne)] at hs2
          exact body.apart i1 i2 s0 s2 hi1 hi2 hjs0 hs2 hp1 hp2 hne
        · rw [ite_eq_right e1] at hs1
          by_cases e2 : i2 = j
          · subst e2; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hs2; subst s2
            exact body.apart i1 i2 s1 s0 hi1 hi2 hs1 hjs0 hp1 hp2 hne
          · rw [ite_eq_right e2] at hs2; exact body.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
      heldPorts := body.heldPorts, errs := body.errs, sentBound := body.sentBound,
      perm := by
        have hP := flatMap_filterMap_perm_map (n := n) (tagged := tagged') (fun e he => (hTagPres' e he).1)
        rw [hQMap', hAgrees'] at hP; exact hP
      far := body.far,
      boot := boot_replace body.boot rfl j s0 { s0 with tx := q1 } hjs0 hrow' rfl rfl rfl rfl,
      agrees := hAgrees', queueMap := hQMap',
      heads := fun i sk hi hR hNe => by
        rw [hrow'] at hR
        by_cases hE : i = j
        · subst hE; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hR; subst sk
          change ∃ p, (pendingAtRow i tagged').head? = some p ∧ HeadResolution s0.wait_v6 p.resolution
          rw [pendingAtRow_append_single, ite_eq_left rfl]
          by_cases hEmpty : s0.tx.len = 0#usize
          · obtain ⟨es0, met0, pay0, hTx0⟩ := (body.fifo i s0 hjn hjs0).tx
            have hLen0 : es0.length = 0 := by have := hTx0.view.len; rw [hEmpty] at this; exact this.symm
            have hNilP : pendingAtRow i tagged = [] := List.eq_nil_of_length_eq_zero
              ((List.Forall₂.length_eq hTx0.sends).symm.trans hLen0)
            rw [hNilP, List.nil_append, List.head?_cons]
            exact ⟨psNew, rfl, by rw [body.emptyReady i s0 hjn hjs0 hEmpty, psReady]; exact .ready⟩
          · obtain ⟨p0, hp0, hRes0⟩ := body.heads i s0 hjn hjs0 hEmpty
            change (pendingAtRow i tagged).head? = some p0 at hp0
            cases hPA : pendingAtRow i tagged with
            | nil => simp [hPA] at hp0
            | cons hd tl => exact ⟨p0, by simpa [hPA] using hp0, hRes0⟩
        · rw [ite_eq_right hE] at hR
          change ∃ p, (pendingAtRow i tagged').head? = some p ∧ HeadResolution sk.wait_v6 p.resolution
          rw [pendingAtRow_append_single, ite_eq_right hE]
          exact body.heads i sk hi hR hNe
      emptyRow := fun i hi hN => by
        rw [hrow'] at hN
        by_cases hE : i = j
        · rw [ite_eq_left hE] at hN; cases Library.ok_inj hN
        · rw [ite_eq_right hE] at hN
          rw [pendingAtRow_append_single, ite_eq_right hE]; exact body.emptyRow i hi hN
      fifo := fun i sk hi hR => by
        rw [hrow'] at hR
        by_cases hE : i = j
        · subst hE; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hR; subst sk
          have r0 := body.fifo i s0 hjn hjs0
          rw [pendingAtRow_append_single, ite_eq_left rfl]
          exact ⟨r0.handle, RxQueue.socket r0.rx rfl rfl rfl rfl, hTxNew⟩
        · rw [ite_eq_right hE] at hR
          rw [pendingAtRow_append_single, ite_eq_right hE]
          have old := body.fifo i sk hi hR
          exact ⟨old.handle, old.rx, old.tx⟩
      tailsReady := fun i p hp => by
        rw [pendingAtRow_append_single] at hp
        by_cases hE : i = j
        · rw [ite_eq_left hE] at hp
          cases hPA : pendingAtRow i tagged with
          | nil => rw [hPA] at hp; simp at hp
          | cons hd tl =>
            rw [hPA] at hp
            simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.mem_append,
              List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with hIn | rfl
            · exact body.tailsReady i p (by rw [hPA]; exact hIn)
            · exact psReady
        · rw [ite_eq_right hE] at hp; exact body.tailsReady i p hp
      tagPresent := hTagPres',
      emptyReady := fun i sk hi hR h0 => by
        rw [hrow'] at hR
        by_cases hE : i = j
        · subst hE; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hR; subst sk
          obtain ⟨es', _, _, hTx'⟩ := hTxNew
          have hLen' : es'.length = (pendingAtRow i tagged ++ [psNew]).length := List.Forall₂.length_eq hTx'.sends
          have hVLen := hTx'.view.len; rw [h0] at hVLen
          rw [show (0#usize).val = 0 from rfl] at hVLen
          simp at hLen'
          omega
        · rw [ite_eq_right hE] at hR; exact body.emptyReady i sk hi hR h0 }

/-- `ToUdp.Send` on `RetainedUdpBundleState` under live configuration `c`:
covers IP-options refusal, oversize refusal, acquiring bootstrap send
(`BufferFull` + `.take`), and ordinary source-selected send (`choose_source`
refusal, `BufferFull` + `.take`). -/
theorem RetainedUdpBundleState.send {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk (uRowsSnd mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (hMaxPorts : facts₀.maxPorts = some c₀.slotCount) (now : U64)
    (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8)) (out : Slice U8) :
    ∃ answer next q' tagged' es,
      Udp.call mem s now (.Send req) out = ok (answer, next, out) ∧
      RetainedUdpBundleState mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.Send req, out))), .up (.answer (.inl (answer, out)))]) q' tagged' ∧
      q'.live = q.live := by
  let c := cfgWithLive c₀ q.live
  let fLive := effectiveConfigFacts facts₀ c₀ q.live
  have hSf : fLive.sendFacts = sendFactsOf c := effectiveConfigFacts_sendFacts q.live hSendFacts
  have hMp : fLive.maxPorts = some c.slotCount := by
    cases live : q.live <;> simpa only [fLive, c, live, effectiveConfigFacts, cfgWithLive, factsWithLive] using hMaxPorts
  have hOk := st.body.config.cfg_ok
  have hs4 := st.body.config.source4
  have hs6 := st.body.config.source6
  have hz4 := st.body.config.size4_max
  have hz6 := st.body.config.size6_max
  have hsA := st.body.config.addresses
  set busy : Bool := !q.res.udp.sending.isEmpty || fLive.maxPorts == some 0 with hbusydef
  set effF : Udp.Host.SendFacts := sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap (sendOf req) with heffF
  set stepF : Udp.Host.SendFacts := { effF with sendQueueBusy := busy } with hstepFdef
  have hstepFact : (Udp.Host.Ev.step (Message := Msg) (.send stepF (sendOf req))
      (.send (.refused .optionsUnsupported))).Factual fLive q.res.udp := by
    show stepF = { fLive.sendFacts q.res.udp.host.ports q.res.udp.host.bootstrap (sendOf req) with sendQueueBusy := busy }
    rw [hstepFdef, heffF, hSf]
  -- Helper for synchronous refusal outcomes (unchanged rows pointwise, unchanged `q` and `tagged`)
  have finishRefusal : ∀ (why : fictionet_interface_datagrams_with_ports.SendRefusal) (t' : Rows),
      Udp.send mem s req = ok (.Sent (.Refused why), { s with rows := t' }) →
      (uRowsSnd mem).count t' = ok n →
      (∀ i, (uRowsSnd mem).row t' i = (uRowsSnd mem).row s.rows i) →
      Udp.Host.RefusalAllowed stepF (sendOf req) (udpSendRefusalOf why) →
      ∃ answer next q' tagged' es,
        Udp.call mem s now (.Send req) out = ok (answer, next, out) ∧
        RetainedUdpBundleState mem c₀ facts₀ n next (l ++ es)
          (h ++ [.above (.call (.inl (.Send req, out))), .up (.answer (.inl (answer, out)))]) q' tagged' ∧
        q'.live = q.live := by
    intro why t' hSend hCnt' hSameR hRefAllow
    let ev : Udp.Host.Ev Msg := .step (.send stepF (sendOf req)) (.send (.refused (udpSendRefusalOf why)))
    have hFact : ev.Factual fLive q.res.udp := hstepFact
    have hRunStep : Udp.Host.RunStep q.res.udp ev q.res.udp :=
      Udp.Host.runStep_step_iff.mpr
        { send_error_room := fun _ h => (by cases h), unreachable := fun _ _ _ h => (by cases h),
          step := ⟨hRefAllow, rfl⟩,
          sending := (Udp.Host.sending_after_eq_self (fun _ h _ => by cases h) _).symm,
          errors := rfl, ephemeral_binds := rfl }
    have hPendStep : Udp.Host.pendingSendsStep q.res.udp.host ev q.res.pending q.res.pending := by
      simp only [Udp.Host.pendingSendsStep, ev]
      exact (Udp.Host.pending_after_eq_self (fun _ impossible _ => by cases impossible) _).symm
    have hResStep : Udp.Host.ResolutionEvent.step fLive q.res (.ordinary ev) q.res :=
      ⟨st.body.agrees, st.body.agrees, hFact, hRunStep, hPendStep⟩
    have hRun' : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
        (l ++ [.configured (.pull (.base (.ordinary ev)))]) q :=
      Rfc.Runs.snoc st.run ⟨rfl, hResStep⟩
    let ans : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg) := some (.Sent (.Refused why))
    have hKept' : Kept (retainedUdpForm facts₀ c₀) udpPullReading
        (l ++ [.configured (.pull (.base (.ordinary ev)))])
        (h ++ [.above (.call (.inl (.Send req, out))), .up (.answer (.inl (ans, out)))]) :=
      kept_append_retained_base_events (events := [.ordinary ev]) st.kept ⟨q, hRun'⟩ rfl
        (by
          change _ = [udpPullReading.above (ups h) (.call (.inl (.Send req, out)))]
          rw [udpPullReading_above_call_inl]
          rfl)
        (.cons (by cases why <;> rfl) .nil) .nil
    have hSlots' : Udp.Host.udpSlotCount (uRowsSnd mem) t' = c.slotCount := by
      rw [udpSlotCount_replace (uRowsSnd mem) st.body.count hCnt' (fun i _ => by simp [hSameR]), st.body.slots]
    have hUpEq : ∀ i, handlePort (ups (projectUdpHistory
        (h ++ [.above (.call (.inl (.Send req, out))), .up (.answer (.inl (ans, out)))]))) i =
        handlePort (ups (projectUdpHistory h)) i := fun i => by
      rw [projectUdpHistory_append, ups_append]; exact handlePort_append _ _ _
    have body' : RetainedUdpNormalBody mem c { s with rows := t' } q.res
        (ups (projectUdpHistory (h ++ [.above (.call (.inl (.Send req, out))), .up (.answer (.inl (ans, out)))])))
        n tagged := by
      refine RetainedUdpNormalBody.with_ups (ups := ups (projectUdpHistory h)) ?_ hUpEq
      exact {
          config := st.body.config
          bootstrapMode := st.body.bootstrapMode
          ephemeral := st.body.ephemeral
          count := hCnt'
          slots := hSlots'
          nodup := st.body.nodup
          heldPorts := st.body.heldPorts
          errs := st.body.errs
          sentBound := st.body.sentBound
          perm := st.body.perm
          far := st.body.far
          agrees := st.body.agrees
          queueMap := st.body.queueMap
          tailsReady := st.body.tailsReady
          ports := fun p => by rw [st.body.ports p]; simp [BoundAt.rows_iff hSameR],
          apart := fun i1 i2 s1 s2 hi1 hi2 hs1 hs2 => by rw [hSameR] at hs1 hs2; exact st.body.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2
          boot := boot_same st.body.boot rfl hSameR
          heads := fun i sk hi hR hNe => by rw [hSameR] at hR; exact st.body.heads i sk hi hR hNe
          emptyRow := fun i hi hN => by rw [hSameR] at hN; exact st.body.emptyRow i hi hN
          fifo := fun i sk hi hR => by rw [hSameR] at hR; exact st.body.fifo i sk hi hR
          tagPresent := fun e he => by
            obtain ⟨hi, sk, hR⟩ := st.body.tagPresent e he; exact ⟨hi, sk, by rw [hSameR]; exact hR⟩
          emptyReady := fun i sk hi hR h0 => by rw [hSameR] at hR; exact st.body.emptyReady i sk hi hR h0 }
    exact ⟨ans, { s with rows := t' }, q, tagged, [.configured (.pull (.base (.ordinary ev)))],
      by simp only [Udp.call, hSend, bind_ok, uncurry_apply_pair]; rfl, ⟨hRun', hKept', st.notUnfit, body', st.slotSound⟩, rfl⟩
  -- Helper for accepted `.take` outcomes pushing onto row `j`
  have finishTake : ∀ (j : Usize) (s0 : Socket U P) (q1 : Queue U P)
      (loc : fictionet_core.addresses.Address) (o : fictionet_interface_datagrams.IpSend Unit Unit) (t' : Rows),
      j.val < n.val → (uRowsSnd mem).row s.rows j = ok (some s0) → (uRowsSnd mem).count t' = ok n →
      (∀ i, (uRowsSnd mem).row t' i = if i = j then ok (some { s0 with tx := q1 }) else (uRowsSnd mem).row s.rows i) →
      Udp.send mem s req = ok (.Sent (.Sent o (some loc)), { s with rows := t' }) →
      answerUp (some (.Sent (.Sent o (some loc))), out) (.taken (sendOf req) (some (toAddress loc))) →
      (∃ ipO : Udp.Host.IpSend, Udp.Host.SendAllowed effF (sendOf req) (.sent ipO (some (toAddress loc)))) →
      (∃ es met pay, RetainedTxQueue mem c q.res.udp.host.ports q.res.udp.host.bootstrap q1
        (pendingAtRow j tagged ++ [⟨sendOf req, some (toAddress loc), .ready, false⟩]) es met pay) →
      ∃ answer next q' tagged' es,
        Udp.call mem s now (.Send req) out = ok (answer, next, out) ∧
        RetainedUdpBundleState mem c₀ facts₀ n next (l ++ es)
          (h ++ [.above (.call (.inl (.Send req, out))), .up (.answer (.inl (answer, out)))]) q' tagged' ∧
        q'.live = q.live := by
    intro j s0 q1 loc o t' hjn hjs0 hcnt' hrow' hSend hAns hAllow hTxNew
    let psNew : Udp.Host.PendingSend := ⟨sendOf req, some (toAddress loc), .ready, false⟩
    let tagged' := tagged ++ [(j, psNew)]
    let qUdp' : Udp.Host.Run := { q.res.udp with sending := q.res.udp.sending ++ [psNew.taken] }
    let qRes' : Udp.Host.RunWithResolution := { udp := qUdp', pending := q.res.pending ++ [psNew] }
    let q' : RunWithConfig := { res := qRes', live := q.live }
    let ev : Udp.Host.Ev Msg := .take effF (sendOf req) (some (toAddress loc))
    have hAgrees' : qRes'.agrees := by
      show qRes'.pending.map Udp.Host.PendingSend.taken = qUdp'.sending
      change (q.res.pending ++ [psNew]).map Udp.Host.PendingSend.taken = q.res.udp.sending ++ _
      rw [List.map_append, st.body.agrees]
      rfl
    have hRunStep : Udp.Host.RunStep q.res.udp ev qUdp' :=
      Udp.Host.runStep_take_iff.mpr
        { allowed := hAllow, host := rfl, sending := rfl, errors := rfl, ephemeral_binds := rfl }
    have hResStep : Udp.Host.ResolutionEvent.step fLive q.res (.ordinary ev) qRes' :=
      ⟨st.body.agrees, hAgrees', (by show effF = fLive.sendFacts _ _ _; rw [heffF, hSf]), hRunStep, rfl⟩
    have hRun' : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
        (l ++ [.configured (.pull (.base (.ordinary ev)))]) q' :=
      Rfc.Runs.snoc st.run ⟨rfl, hResStep⟩
    let ans : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg) := some (.Sent (.Sent o (some loc)))
    have hKept' : Kept (retainedUdpForm facts₀ c₀) udpPullReading
        (l ++ [.configured (.pull (.base (.ordinary ev)))])
        (h ++ [.above (.call (.inl (.Send req, out))), .up (.answer (.inl (ans, out)))]) :=
      kept_append_retained_base_events (events := [.ordinary ev]) st.kept ⟨q', hRun'⟩ rfl
        (by
          change _ = [udpPullReading.above (ups h) (.call (.inl (.Send req, out)))]
          rw [udpPullReading_above_call_inl]
          rfl) (.cons ((udpReading_up_iff (.answer (ans, out)) _).2 hAns) .nil) .nil
    have hUpEq : ∀ i, handlePort (ups (projectUdpHistory
        (h ++ [.above (.call (.inl (.Send req, out))), .up (.answer (.inl (ans, out)))]))) i =
        handlePort (ups (projectUdpHistory h)) i := fun i => by
      rw [projectUdpHistory_append, ups_append]; exact handlePort_append _ _ _
    have hSlot' : qRes'.ReportSlotSound := by
      intro hNoE p hp
      simp only [qRes', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hpOld | rfl
      · exact st.slotSound hNoE p hpOld
      · rfl
    have body' := (st.body.append_ready_queue rfl hjn hjs0 hcnt' hrow' hTxNew).with_ups hUpEq
    exact ⟨ans, { s with rows := t' }, q', tagged', [.configured (.pull (.base (.ordinary ev)))],
      by simp only [Udp.call, hSend, bind_ok, uncurry_apply_pair]; rfl, ⟨hRun', hKept', st.notUnfit, body', hSlot'⟩, rfl⟩
  -- Helper: non-empty row TX queue implies `q.res.udp.sending ≠ []`
  have sendingNonEmptyOfRow : ∀ {j : Usize} {s0 : Socket U P} {es0 : List Meta} {met0 : Slice Meta} {pay0 : Slice U8},
      j.val < n.val → (uRowsSnd mem).row s.rows j = ok (some s0) →
      RetainedTxQueue mem c q.res.udp.host.ports q.res.udp.host.bootstrap s0.tx (pendingAtRow j tagged) es0 met0 pay0 →
      es0 ≠ [] → q.res.udp.sending.isEmpty = false := by
    intro j s0 es0 met0 pay0 hjn _ hTx0 hNe
    have hPLen : (pendingAtRow j tagged).length ≠ 0 := by
      have := List.Forall₂.length_eq hTx0.sends; intro h0; exact hNe (List.eq_nil_of_length_eq_zero (this.trans h0))
    cases hPA : pendingAtRow j tagged with
    | nil => exact absurd (by simp [hPA]) hPLen
    | cons p0 _ =>
      have hMem : p0.taken ∈ (List.range n.val).flatMap (fun idx =>
          tagged.filterMap fun e => if e.1.val = idx then some e.2.taken else none) := by
        rw [List.mem_flatMap]
        refine ⟨j.val, List.mem_range.mpr hjn, ?_⟩
        have hIn : p0 ∈ pendingAtRow j tagged := by rw [hPA]; exact List.mem_cons_self
        rw [pendingAtRow, List.mem_filterMap] at hIn
        obtain ⟨e, he, hEq⟩ := hIn
        rw [List.mem_filterMap]
        refine ⟨e, he, ?_⟩
        split at hEq
        · rename_i hEj; subst hEj; cases hEq; simp
        · cases hEq
      have hInS := st.body.perm.mem_iff.mp hMem
      cases hS : q.res.udp.sending with
      | nil => rw [hS] at hInS; cases hInS
      | cons _ _ => rfl
  -- Now run `Udp.send` cases
  have hopt_empty : core.slice.Slice.is_empty req.options = ok (decide (req.options.length = 0)) := by
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (core.slice.Slice.is_empty_spec req.options)
    rw [hb, ok.injEq]
    by_cases h0 : req.options.length = 0
    · rw [decide_eq_true h0]; simpa [h0] using hbv
    · rw [decide_eq_false h0]; cases b <;> [rfl; exact absurd (by simpa using hbv) h0]
  by_cases hopt : req.options.length = 0
  swap
  · have hoptF : core.slice.Slice.is_empty req.options = ok false := by rw [hopt_empty, decide_eq_false hopt]
    have hoptPos : 0 < (sendOf req).options.length := by simp only [sendOf, octs_length]; have : req.options.val.length ≠ 0 := hopt; omega
    exact finishRefusal .OptionsUnsupported s.rows (by unfold Udp.send; rw [hoptF, bind_ok]; rfl)
      st.body.count (fun _ => rfl) ⟨0, rfl, hoptPos⟩
  have hoptT : core.slice.Slice.is_empty req.options = ok true := by rw [hopt_empty, decide_eq_true hopt]
  have hopt_nil : (sendOf req).options = [] := by simp [sendOf, List.eq_nil_of_length_eq_zero hopt]
  have hdatalen : (sendOf req).data.length = (Slice.len req.data).val := by simp [sendOf]
  have hbfit_ex : ∃ bfit, fits_family req.destination (Slice.len req.data) s.size4_max s.size6_max = ok bfit ∧
      (bfit = true ↔ Udp.Host.SendFits effF (sendOf req)) := by
    have hdst_fam : (sendOf req).destination.isV4 = (match req.destination with | .V4 _ => true | .V6 _ => false) := by
      simp only [sendOf]; cases req.destination <;> rfl
    have hmms : effF.mmsS = (match req.destination with | .V4 _ => s.size4_max.val | .V6 _ => s.size6_max.val) := by
      rw [heffF]; show (if (sendOf req).destination.isV4 then c.z4.val else c.z6.val) = _
      rw [hdst_fam]; cases req.destination <;> simp [hz4, hz6, c]
    cases hdst : req.destination with
    | V4 a =>
      rw [hdst] at hmms
      exact UdpLayerSend.fits_family_rfc (.V4 a) (Slice.len req.data) s.size4_max s.size6_max
        effF (sendOf req) (by rw [hdst_fam, hdst]) hdatalen hopt_nil rfl
        (by simp [sendOf]; scalar_tac) (by simp [sendOf]; scalar_tac) rfl hmms
    | V6 a =>
      rw [hdst] at hmms
      exact UdpLayerSend.fits_family_rfc (.V6 a) (Slice.len req.data) s.size4_max s.size6_max
        effF (sendOf req) (by rw [hdst_fam, hdst]) hdatalen hopt_nil rfl
        (by simp [sendOf]; scalar_tac) (by simp [sendOf]; scalar_tac) rfl hmms
  obtain ⟨bfit, hbfit, hbfitv⟩ := hbfit_ex
  cases bfit
  · exact finishRefusal .DoesNotFit s.rows (by unfold Udp.send; dsimp only; rw [hoptT, bind_ok, hbfit]; simp)
      st.body.count (fun _ => rfl) (by rw [hstepFdef]; intro hf; exact absurd (hbfitv.mpr hf) (by decide))
  -- Fits: check `acquiring_of` via empty-TX shadow
  obtain ⟨r0, hSame0, sim0⟩ := st.body.toEmptyTxSim rows
  obtain ⟨racq, hracq0, hrN, hrS⟩ := acquiring_of_spec rows sim0 req.source req.src_port req.destination
  have hracq : Udp.acquiring_of mem s req.source req.src_port req.destination = ok racq := by
    rw [acquiring_of_sameNonTx rows hSame0]; exact hracq0
  have hsmall_req : (Slice.len req.data).val + 8 ≤ Udp.maxLength := by
    obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok req.destination (Slice.len req.data) s.size4_max s.size6_max
    rw [hbfit, ok.injEq] at hb2; exact hb2v hb2.symm
  set tos : U8 := match req.tos with | some t => t | none => 0#u8 with htosdef
  have htos0 : req.tos = none → 0#u8 = tos := fun h => by simp [htosdef, h]
  have htos1 : ∀ t, req.tos = some t → t = tos := fun t h => by simp [htosdef, h]
  have sendAllowedAt (src reported : Udp.Host.Address) (A : Udp.IpAddrs) (initializing : Bool)
      (ipAddrs : Udp.Host.ipAddrs src (sendOf req).destination = some A)
      (selected : Udp.Host.sendSource effF (sendOf req) = some src)
      (reportedEq : src = reported)
      (sourceOk : Udp.Host.SourceOk effF src (sendOf req).destination)
      (initialization : Udp.Host.InitializationSend effF src (sendOf req).destination = initializing) :
      ∃ ip : Udp.Host.IpSend, Udp.Host.SendAllowed effF (sendOf req) (.sent ip (some reported)) := by
    have fits : Udp.Host.SendFits effF (sendOf req) := hbfitv.1 rfl
    have datagram := UdpClause.datagramFits_iff.mp (UdpClause.sendFits_iff.mp fits).datagram
    have checksum : (Udp.Host.sendCtx effF (sendOf req) A).checksumAddrs = A := by
      rw [heffF]
      cases A <;> rfl
    let bytes : Udp.Bytes :=
      Udp.layout ⟨(sendOf req).srcPort, (sendOf req).dstPort, (sendOf req).data⟩
        (Udp.transmittedChecksum (Udp.computedChecksum A
          (Udp.layout ⟨(sendOf req).srcPort, (sendOf req).dstPort, (sendOf req).data⟩ 0)))
    refine ⟨{ ipv6 := !(sendOf req).destination.isV4
              source := src.octets
              destination := (sendOf req).destination.octets
              protocol := Udp.protocolNumber.toNat
              tos := Udp.Host.sendTos (sendOf req).tos
              hopLimit := (sendOf req).ttl.map UInt8.toNat
              dfMode := (sendOf req).dfMode
              initializing := initializing
              options := []
              payload := bytes },
      UdpClause.sent_allowed_iff.mpr ⟨src,
        { addressed := ⟨rfl, rfl, rfl⟩, protocol := rfl, options := hopt_nil.symm
          hop_limit := rfl, tos := rfl, df_mode := rfl, initializing := initialization.symm
          receiver_limit := rfl, source := selected
          reported_eq := fun a equal => (Option.some.inj equal).symm.trans reportedEq.symm
          source_ok := sourceOk, owns_port := (by rw [heffF]; rfl), fits := fits
          encoded := ⟨A, ipAddrs, UdpClause.encodes_iff.mpr ⟨_,
            { src_port := datagram.src_port, dst_port := datagram.dst_port, length := datagram.length
              octets := rfl, checksum := Or.inl (by rw [checksum]) }⟩⟩ }⟩⟩
  cases racq with
  | some j =>
    obtain ⟨a, sj0, hacq⟩ := hrS j rfl
    obtain ⟨s0, hjs0, heq0⟩ := hSame0.row_some_of_right rows hacq.lt hacq.row
    have hjn := hacq.lt
    have hbso := bootSendOf_true hacq.boot_send
    obtain ⟨A, hA⟩ := hbso.same_ip
    set loc : fictionet_core.addresses.Address := .V4 (core.num.U32.to_be_bytes 0#u32) with hlocdef
    have hlocv : fictionet_core.addresses.Address.v4 0#u32 = ok loc := by unfold fictionet_core.addresses.Address.v4; simp [lift, hlocdef]
    have hlocA : toAddress loc = .v4 [0, 0, 0, 0] rfl := by simp only [hlocdef, toAddress, Udp.Host.Address.v4.injEq]; exact u32_zero_to_be_bytes
    have haA : toAddress a = .v4 [0, 0, 0, 0] rfl := by
      rcases a with u | u
      · exact (v4_eq_zero_iff u).1 (v4_zero_of hbso.zero)
      · have hv4 := hbso.v4
        simp [toAddress, Udp.Host.Address.isV4] at hv4
    have hsrcEq : toAddress a = toAddress loc := by rw [haA, hlocA]
    obtain ⟨o', back, acc⟩ := rows.law.agree s.rows j
    obtain ho' := Library.ok_inj (acc.row.symm.trans hjs0)
    subst o'
    obtain ⟨es0, met0, pay0, hTx0⟩ := (st.body.fifo j s0 hjn hjs0).tx
    have hover0 : pay0.length + req.data.length ≤ Usize.max := by
      have := hTx0.view.fitsP; have hdl := slice_len_val req.data; have hmx : 4294967295 ≤ Usize.max := by scalar_tac
      simp only [Udp.maxLength] at hsmall_req; omega
    let e : Entry := .Outbound req.src_port SourceCheck.Unspecified tos req.ttl (UdpBuild.explicitDfMode req.dont_fragment)
    obtain ⟨b, q1, hpo⟩ := push_tx_view _ _ _ _ hM hP hTx0.view loc req.destination req.dst_port e req.data hover0
    have hwrit := rows.law.write s.rows j s0 back acc.row_mut { s0 with tx := q1 }
    cases b with
    | false =>
      obtain ⟨rfl, hfull⟩ := hpo.full rfl
      have hSend : Udp.send mem s req = ok (.Sent (.Refused .BufferFull), { s with rows := back (some { s0 with tx := s0.tx }) }) := by
        unfold Udp.send; dsimp only; rw [hoptT, bind_ok, hbfit]; simp only [↓reduceIte, hracq, bind_ok]
        cases ht' : req.tos with
        | none => simp [hlocv, acc.row_mut, htos0 ht', hpo.call, e, UdpBuild.dfMode_result]
        | some t => simp [hlocv, acc.row_mut, htos1 t ht', hpo.call, e, UdpBuild.dfMode_result]
      have hRefBF : Udp.Host.RefusalAllowed stepF (sendOf req) .bufferFull := by
        rcases hfull with hne | hlt
        · left; simp [hstepFdef, hbusydef, sendingNonEmptyOfRow hjn hjs0 hTx0 hne]
        · right; refine ⟨c.cap, by rw [hstepFdef, heffF]; rfl, ?_⟩; rw [hdatalen, slice_len_val]; exact Nat.lt_of_le_of_lt hTx0.cap hlt
      exact finishRefusal .BufferFull _ hSend (by rw [hwrit.count, st.body.count])
        (fun i => by rw [hwrit.rows]; by_cases e' : i = j <;> simp [e', hjs0]) hRefBF
    | true =>
      obtain ⟨at', met', pay', hpq⟩ := hpo.queued rfl
      set o : fictionet_interface_datagrams.IpSend Unit Unit :=
        UdpBuild.ipSend loc req.destination PROTOCOL tos req.ttl (UdpBuild.explicitDfMode req.dont_fragment) () () (initializing := true) with hodef
      have hSend : Udp.send mem s req = ok (.Sent (.Sent o (some loc)), { s with rows := back (some { s0 with tx := q1 }) }) := by
        unfold Udp.send; dsimp only; rw [hoptT, bind_ok, hbfit]; simp only [↓reduceIte, hracq, bind_ok]
        cases ht' : req.tos with
        | none => simp [hlocv, acc.row_mut, htos0 ht', hpo.call, e, hodef, UdpBuild.dfMode_result]
        | some t => simp [hlocv, acc.row_mut, htos1 t ht', hpo.call, e, hodef, UdpBuild.dfMode_result]
      have hAns : answerUp (some (.Sent (.Sent o (some loc))), out) (.taken (sendOf req) (some (toAddress loc))) := by
        refine ⟨sendOf req, { taken := rfl, destination := rfl, tos := ?_, ttl := ?_, df_mode := by simp [hodef, sendOf, UdpBuild.explicitDfMode] }⟩
        · cases h : req.tos <;> simp [hodef, htosdef, h, sendOf, Udp.Host.sendTos]
        · cases h : req.ttl <;> simp [hodef, h, sendOf]
      have hboots : effF.bootstrap = true := by
        rw [heffF]; simp only [sendFactsOf, sendOf, List.any_eq_true, beq_iff_eq]
        refine ⟨portOfSock s0, (st.body.boot.ports _).2 ⟨j, s0,
          ⟨hjn, hjs0, by rw [heq0.port, hacq.port_eq]; exact hacq.port_ne, by rw [heq0.bootstrap]; exact hacq.acquiring, hacq.boot⟩, rfl⟩, ?_⟩
        simp [portOfSock, heq0.port, hacq.port_eq]
      have hAllow : ∃ o : Udp.Host.IpSend,
          Udp.Host.SendAllowed effF (sendOf req) (.sent o (some (toAddress loc))) := by
        have hipA : Udp.Host.ipAddrs (toAddress a) (sendOf req).destination = some A := by
          dsimp only [sendOf]
          match a, req.destination, A, hA with
          | .V4 _, .V4 _, .v4 _ _ _ _, ⟨h1, h2⟩ => subst h1 h2; rfl
          | .V6 _, .V6 _, .v6 _ _ _ _, ⟨h1, h2⟩ => subst h1 h2; rfl
        have hssrc' : Udp.Host.sendSource effF (sendOf req) = some (toAddress a) := by
          simp [Udp.Host.sendSource, sendOf, hacq.src]
        have hinitT : Udp.Host.InitializationSend effF (toAddress a) (sendOf req).destination = true := by
          simp [Udp.Host.InitializationSend, hboots, hbso.v4, hbso.zero, sendOf, hbso.broadcast]
        exact sendAllowedAt _ _ A true hipA hssrc' hsrcEq (Or.inr hinitT) hinitT
      let mNew := UdpBuild.queueMeta loc req.destination req.dst_port at' (Slice.len req.data) e
      let psNew : Udp.Host.PendingSend := ⟨sendOf req, some (toAddress loc), .ready, false⟩
      have hssrc : Udp.Host.sendSource (sendFactsOf c [] [] (sendOf req)) (sendOf req) =
          some (toAddress loc) := by
        simp [Udp.Host.sendSource, sendOf, hacq.src, hsrcEq]
      have hAsked : (sendOf req).source = some (toAddress loc) := by
        simp [sendOf, hacq.src, hsrcEq]
      have hSendOf : SendOf c pay'.val mNew ⟨sendOf req, some (toAddress loc), false⟩ := by
        refine
          { outbound :=
              ⟨{ srcPort := req.src_port, check := SourceCheck.Unspecified, tos := tos, ttl := req.ttl,
                  df := UdpBuild.explicitDfMode req.dont_fragment },
                { entry := rfl, src_port := rfl, tos := ?_, ttl := ?_, df := by simp [sendOf, UdpBuild.explicitDfMode]
                  source := Or.inr (Or.inl
                    { unspecified := rfl, acquiring := hacq.boot, v4 := by rw [hlocA]; rfl
                      zero := by rw [hlocA]; rfl
                      boot_send := bootSendOf_of (by rw [hlocA]; rfl) (by rw [hlocA]; rfl) hbso.broadcast
                      asked := hAsked }) }⟩
            destination := rfl, dst_port := rfl, data := ?_, no_options := ⟨hopt_nil, rfl⟩, reported := rfl
            source := hssrc, fits := hsmall_req, ended := revokedEntry_false rfl (fun h => nomatch h) }
        · cases h : req.tos <;> simp [htosdef, h, sendOf, Udp.Host.sendTos]
        · cases h : req.ttl <;> simp [h, sendOf]
        · rw [hpq.reads]; rfl
      obtain ⟨ipO, hAl⟩ := hAllow
      have hAcc : RetainedAcceptedEntry c q.res.udp.host.ports q.res.udp.host.bootstrap mNew psNew :=
        ⟨rfl, ⟨effF, ipO, AcceptedSendWitness.of_sendAllowed rfl hAl ⟨hopt_nil, rfl⟩
          (fun _ => rfl) (fun _ _ => hAsked), hAl, ⟨rfl, rfl, rfl, rfl⟩⟩,
         Or.inl ⟨⟨req.src_port, .Unspecified, tos, req.ttl, UdpBuild.explicitDfMode req.dont_fragment⟩,
           Or.inl rfl, hAsked, by rw [hlocA]; rfl, by rw [hlocA]; rfl⟩⟩
      have hSends' : List.Forall₂ (RetainedSendOf c q.res.udp.host.ports q.res.udp.host.bootstrap pay'.val)
          (es0 ++ [mNew]) (pendingAtRow j tagged ++ [psNew]) :=
        forall₂_append
          (List.forall₂_iff_get.mpr ⟨List.Forall₂.length_eq hTx0.sends, fun k hk1 hk2 =>
            ((List.forall₂_iff_get.mp hTx0.sends).2 k hk1 hk2).with_pay (hpq.keeps _ (List.getElem_mem hk1))⟩)
          (.cons (RetainedSendOf.of_sendOf hOk hSendOf hAcc) .nil)
      exact finishTake j s0 q1 loc o (back (some { s0 with tx := q1 })) hjn hjs0
        (by rw [hwrit.count, st.body.count]) hwrit.rows hSend hAns ⟨ipO, hAl⟩
        ⟨es0 ++ [mNew], met', pay', ⟨hpq.view, by rw [hpq.pay_len]; exact hTx0.cap, hSends'⟩⟩
  | none =>
    have hnb : ∀ a, req.source = some a →
        Udp.Host.InitializationSend (sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap (sendOf req))
          (toAddress a) (toAddress req.destination) = false := by
      intro a ha
      cases hI : Udp.Host.InitializationSend (sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap (sendOf req))
          (toAddress a) (toAddress req.destination)
      · rfl
      · exfalso; unfold Udp.Host.InitializationSend at hI; simp only [Bool.and_eq_true] at hI
        obtain ⟨⟨⟨hb, hv4⟩, hz⟩, hbc⟩ := hI
        have hany := hrN rfl a ha (bootSendOf_of hv4 hz hbc)
        simp only [sendFactsOf, sendOf] at hb; rw [hany] at hb; cases hb
    obtain ⟨rc, hrc, hrcm⟩ := choose_source_spec (X := UM) mem hOk hs4 hs6 hsA req q.res.udp.host busy hnb
    cases rc with
    | Err why =>
      exact finishRefusal why s.rows
        (by unfold Udp.send; dsimp only; rw [hoptT, bind_ok, hbfit]; simp [hracq, hrc])
        st.body.count (fun _ => rfl) hrcm
    | Ok loc =>
      obtain ⟨hssrc, hsok, hres⟩ := hrcm
      obtain ⟨A, hsf⟩ := src_facts hOk hsok hres
      have hdata_le_half : req.data.length + req.data.length ≤ Usize.max := by
        have hdl := slice_len_val req.data; have hmx : 4294967295 ≤ Usize.max := by scalar_tac
        simp only [Udp.maxLength] at hsmall_req; omega
      obtain ⟨sc, hscv⟩ : ∃ sc, UdpEffect.checkOf c.s4 c.s6 c.addrs loc = sc := ⟨_, rfl⟩
      have hsc : check mem.AddressListInst s.source4 s.source6 s.addresses loc = ok sc := by
        rw [hs4, hs6, UdpEffect.check_eq hsA, hscv]
      let e : Entry := .Outbound req.src_port sc tos req.ttl (UdpBuild.explicitDfMode req.dont_fragment)
      obtain ⟨t', bq, hqa⟩ := queue_anywhere_loop_spec (X := UM) mem hM hP rows req.destination loc
        req.dst_port e req.data n n.val 0#usize s.rows (by simp) (by simp) st.body.count
        (fun i si _ hi hsi => by
          obtain ⟨es, met, pay, hTx⟩ := (st.body.fifo i si hi hsi).tx
          have := hTx.view.fitsP; exact ⟨es, met, pay, ⟨hTx.view, by omega⟩⟩)
      have hLoop := hqa.loop
      dsimp only [e] at hLoop
      cases bq with
      | false =>
        obtain ⟨hsame, hfull⟩ := hqa.queued
        have hSend : Udp.send mem s req = ok (.Sent (.Refused .BufferFull), { s with rows := t' }) := by
          unfold Udp.send; dsimp only; rw [hoptT, bind_ok, hbfit]
          cases ht' : req.tos with
          | none => simp [hracq, hrc, hsc, htos0 ht', Udp.queue_anywhere, st.body.count, hLoop, UdpBuild.dfMode_result]
          | some t => simp [hracq, hrc, hsc, htos1 t ht', Udp.queue_anywhere, st.body.count, hLoop, UdpBuild.dfMode_result]
        have hRefBF : Udp.Host.RefusalAllowed stepF (sendOf req) .bufferFull := by
          rw [hstepFdef]
          by_cases hsc0 : c.slotCount = 0
          · left; simp [hbusydef, hMp, hsc0]
          · have hsc_pos : 0 < Udp.Host.udpSlotCount (uRowsSnd mem) s.rows := by rw [st.body.slots]; exact Nat.pos_of_ne_zero hsc0
            rw [udpSlotCount_eq (uRowsSnd mem) s.rows n st.body.count] at hsc_pos
            obtain ⟨k, hk⟩ := List.length_pos_iff_exists_mem.1 hsc_pos
            rw [List.mem_filter, List.mem_range] at hk
            obtain ⟨hkn, hk2⟩ := hk
            obtain ⟨hkb, s0, hs0⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hk2
            let i0 : Usize := UScalar.ofNatCore k hkb
            have hi0v : i0.val = k := UScalar.ofNatCore_val_eq hkb
            have hBelow : i0.val < n.val := hi0v.trans_lt hkn
            obtain ⟨es1, met1, pay1, hfull1⟩ := hfull i0 s0 (by simp) hBelow hs0
            obtain ⟨es0, met0, pay0, hTx0⟩ := (st.body.fifo i0 s0 hBelow hs0).tx
            obtain ⟨rfl, -, rfl⟩ := view_det hfull1.view hTx0.view
            rcases hfull1.full with hne | hlt
            · left; simp [hbusydef, sendingNonEmptyOfRow hBelow hs0 hTx0 hne]
            · right; refine ⟨c.cap, by rw [heffF]; rfl, ?_⟩; rw [hdatalen, slice_len_val]; exact Nat.lt_of_le_of_lt hTx0.cap hlt
        exact finishRefusal .BufferFull t' hSend hqa.row_count hsame hRefBF
      | true =>
        obtain ⟨j, s0, q', hqat⟩ := hqa.queued
        set o : fictionet_interface_datagrams.IpSend Unit Unit :=
          UdpBuild.ipSend loc req.destination PROTOCOL tos req.ttl (UdpBuild.explicitDfMode req.dont_fragment) () () with hodef
        have hSend : Udp.send mem s req = ok (.Sent (.Sent o (some loc)), { s with rows := t' }) := by
          unfold Udp.send; dsimp only; rw [hoptT, bind_ok, hbfit]
          cases ht' : req.tos with
          | none => simp [hracq, hrc, hsc, htos0 ht', Udp.queue_anywhere, st.body.count, hLoop, hodef, UdpBuild.dfMode_result]
          | some t => simp [hracq, hrc, hsc, htos1 t ht', Udp.queue_anywhere, st.body.count, hLoop, hodef, UdpBuild.dfMode_result]
        have hAns : answerUp (some (.Sent (.Sent o (some loc))), out) (.taken (sendOf req) (some (toAddress loc))) := by
          refine ⟨sendOf req, { taken := rfl, destination := rfl, tos := ?_, ttl := ?_, df_mode := by simp [hodef, sendOf, UdpBuild.explicitDfMode] }⟩
          · cases h : req.tos <;> simp [hodef, htosdef, h, sendOf, Udp.Host.sendTos]
          · cases h : req.ttl <;> simp [hodef, h, sendOf]
        obtain ⟨es0, met0, pay0, hTx0⟩ := (st.body.fifo j s0 hqat.lt hqat.row).tx
        have hover0 : pay0.length + req.data.length ≤ Usize.max := by have := hTx0.view.fitsP; omega
        obtain ⟨b, q1, hpo⟩ := push_tx_view _ _ _ _ hM hP hTx0.view loc req.destination req.dst_port e req.data hover0
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hqat.push.symm.trans hpo.call))
        obtain ⟨at', met', pay', hpq⟩ := hpo.queued rfl
        have hAllow : ∃ o : Udp.Host.IpSend,
            Udp.Host.SendAllowed effF (sendOf req) (.sent o (some (toAddress loc))) := by
          have hipA : Udp.Host.ipAddrs (toAddress loc) (sendOf req).destination = some A := by
            have hSourceIp := hsf.same_ip
            dsimp only [sendOf]
            match loc, req.destination, A, hSourceIp with
            | .V4 _, .V4 _, .v4 _ _ _ _, ⟨h1, h2⟩ => subst h1 h2; rfl
            | .V6 _, .V6 _, .v6 _ _ _ _, ⟨h1, h2⟩ => subst h1 h2; rfl
          have hssrc' : Udp.Host.sendSource effF (sendOf req) = some (toAddress loc) := by
            rw [heffF]; exact hssrc
          have hinitF : Udp.Host.InitializationSend effF (toAddress loc) (sendOf req).destination = false := by
            simp [Udp.Host.InitializationSend, hsf.not_zero]
          exact sendAllowedAt _ _ A false hipA hssrc' rfl
            (Or.inl ⟨by rw [heffF]; exact hsf.host, hsf.not_group, hsf.not_zero⟩) hinitF
        let mNew := UdpBuild.queueMeta loc req.destination req.dst_port at' (Slice.len req.data) e
        let psNew : Udp.Host.PendingSend := ⟨sendOf req, some (toAddress loc), .ready, false⟩
        have hSendOf : SendOf c pay'.val mNew ⟨sendOf req, some (toAddress loc), false⟩ := by
          refine
            { outbound := ⟨{ srcPort := req.src_port, check := sc, tos := tos, ttl := req.ttl, df := UdpBuild.explicitDfMode req.dont_fragment },
                { entry := rfl, src_port := rfl, tos := ?_, ttl := ?_, df := by simp [sendOf, UdpBuild.explicitDfMode]
                  source := Or.inl
                    { specified := hscv ▸ check_not_unspecified c.s4 c.s6 c.addrs loc,
                      not_revoked := hscv ▸ check_not_revoked c.s4 c.s6 c.addrs loc,
                      resolved := hres,
                      held := hsok.imp id (fun ho => ⟨ho, by
                        rw [(check_held_of_other c.s4 c.s6 c.addrs loc req.destination ho).1] at hscv
                        exact hscv.symm⟩) } }⟩
              destination := rfl, dst_port := rfl, data := ?_, no_options := ⟨hopt_nil, rfl⟩, reported := rfl
              source := hssrc, fits := hsmall_req
              ended := revokedEntry_false rfl (hscv ▸ check_not_revoked c.s4 c.s6 c.addrs loc) }
          · cases h : req.tos <;> simp [htosdef, h, sendOf, Udp.Host.sendTos]
          · cases h : req.ttl <;> simp [h, sendOf]
          · rw [hpq.reads]; rfl
        obtain ⟨ipO, hAl⟩ := hAllow
        have ⟨hNamed, hHeldEq⟩ := accepted_named_source_check hOk hsf
        have hScHeld : sc = .Held := hscv.symm.trans hHeldEq
        have hAcc : RetainedAcceptedEntry c q.res.udp.host.ports q.res.udp.host.bootstrap mNew psNew :=
          ⟨rfl, ⟨effF, ipO, AcceptedSendWitness.of_sendAllowed rfl hAl ⟨hopt_nil, rfl⟩
            (fun _ => rfl) (fun _ hz => absurd hz (by exact Bool.eq_false_iff.mp hsf.not_zero)), hAl, ⟨rfl, rfl, rfl, rfl⟩⟩,
           Or.inr ⟨⟨req.src_port, sc, tos, req.ttl, UdpBuild.explicitDfMode req.dont_fragment⟩, sc,
             ⟨rfl, hNamed, Or.inl hScHeld, ⟨fun _ => hsf.host, fun _ => hScHeld⟩⟩,
             hsf.not_zero, hsf.not_group, rfl⟩⟩
        have hSends' : List.Forall₂ (RetainedSendOf c q.res.udp.host.ports q.res.udp.host.bootstrap pay'.val)
            (es0 ++ [mNew]) (pendingAtRow j tagged ++ [psNew]) :=
          forall₂_append
            (List.forall₂_iff_get.mpr ⟨List.Forall₂.length_eq hTx0.sends, fun k hk1 hk2 =>
              ((List.forall₂_iff_get.mp hTx0.sends).2 k hk1 hk2).with_pay (hpq.keeps _ (List.getElem_mem hk1))⟩)
            (.cons (RetainedSendOf.of_sendOf hOk hSendOf hAcc) .nil)
        exact finishTake j s0 q' loc o t' hqat.lt hqat.row hqa.row_count hqat.rows hSend hAns ⟨ipO, hAl⟩
          ⟨es0 ++ [mNew], met', pay', ⟨hpq.view, by rw [hpq.pay_len]; exact hTx0.cap, hSends'⟩⟩

#print axioms RetainedSendOf.with_pay
#print axioms RetainedUdpBundleState.send

end StackGlue.Poll
