import StackProofs.Top.Glue.PollUdpRetainedBundleState

/-! `Udp.set_sizes`, a write of the sources, and the pulls that hand up owed SEND
errors, on the live retained UDP relation. A sync changes the sizes with
datagrams queued that no longer fit; they stay queued. -/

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
      RetainedUdpNormalBody mem (cfgWithLive c₀ q'.live) s' q'.res (ups (projectUdpHistory h)) n tagged' ∧
      (s'.send_error = none → q'.res.ReportSlotSound) ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e = .configured (.pull (.base .refill)) := by
  have hrb := queue_failed_resolution_readback mem s s' n b.count run
  have hErrsNil : q.res.udp.errors = [] := by rw [b.errs, hNoErr]
  cases hrb.1 with
  | unchanged =>
    exact ⟨[], q, tagged, rfl, Or.inl ⟨rfl, rfl, hErrsNil⟩, by simpa using hRun,
      by simpa using hKept, b,
      fun h0 _ packet hMem => Bool.eq_false_iff.mpr (List.filter_eq_nil_iff.mp
        (b.no_debt fun i sock hi hR hF => Classical.byContradiction fun hne => hrb.2 h0 i sock hi hR hne hF)
        packet hMem), RetainedUdpEvent.went_none q⟩
  | @queued i sock popped inside hrow hfail hne href =>
    obtain ⟨earlier, packet, later, _, _, split, noEarlier, status, _, _, _, body', _⟩ :=
      b.pop_at_row rows inside hrow hne href (some .AddressUnreachable6) i
        (q.res.udp.host.sent + 1) [.addressUnreachable6] rfl (by simp)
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
      hRun', hKept', body', fun h0 => (by cases h0), RetainedUdpEvent.went_one ⟨rfl, hstep⟩ rfl⟩

/-- UDP holds the sources `(raw4, raw6, targetAddrs)`, not checked yet; at the sources held
before, the state is a normal one. -/
def HasRetainedPendingSources (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (s : UdpState)
    (q : RunWithConfig) (ups : List Up') (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend))
    (raw4 : U32) (raw6 : U128) (targetAddrs : UdpEffect.AddressLists) : Prop :=
  ∃ p : PendingSourceCheck mem c₀ s q,
    p.raw4 = raw4 ∧ p.raw6 = raw6 ∧ p.targetAddrs = targetAddrs ∧
    RetainedUdpNormalBody mem (cfgWithLive c₀ q.live)
      { s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs } q.res ups n tagged

/-- Stage raw `(v4, v6, addrs)` onto a `.synced` `RetainedUdpSyncRel`, entering
`.pendingCheck` without touching any queued datagram. -/
theorem RetainedUdpSyncRel.set_sources_pending {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {v4 : U32} {v6 : U128} {addrs : Addr} {targetAddrs : UdpEffect.AddressLists}
    (rel : RetainedUdpSyncRel mem c₀ facts₀ n s l h q tagged)
    (hSynced : RetainedUdpNormalBody mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged)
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
  have sm' : RetainedUdpNormalBody mem (cfgWithLive c₀ q.live)
      { ({ s with source4 := v4, source6 := v6, addresses := addrs } : UdpState) with
        source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs }
      q.res (ups (projectUdpHistory h)) n tagged := by rw [hRest]; exact hSynced
  exact ⟨⟨rel.run, rel.kept, .pendingCheck p sm'⟩, ⟨p, rfl, rfl, rfl, sm'⟩⟩

/-- A pull with a SEND error owed hands that error up, for the socket it is owed to. -/
theorem RetainedUdpBundleState.pull_ip_refusal_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {now : U64} {p : layer.Pulled Ab} {reason : Nr}
    (rows : RowsOk (uRowsDr mem)) (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    (hErr : s.send_error = some reason) (hpull : (UdpTakes mem).pull s now = ok (p, s')) :
    p = .Up (.IpResult (some s.send_error_at) (.Refused reason)) ∧
    ∃ es q' tagged',
      RetainedUdpBundleState mem c₀ facts₀ n s' (l ++ es)
        (h ++ [.above (.call (.inr ())), .up (.answer (.inr p))]) q' tagged' ∧
      q'.live = q.live ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.Report := by
  let report : Ab := .IpResult (some s.send_error_at) (.Refused reason)
  rw [pull_ip_refusal_effect mem s now hErr] at hpull
  obtain ⟨sPost, hqf, hok⟩ := Library.bind_ok_inv hpull; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
  have hErrors : q.res.udp.errors = [ipSendRefusalOf reason] := by rw [st.body.errs, hErr]
  have hSentPos : 0 < q.res.udp.host.sent := by
    have hb := st.body.sentBound; rw [hErrors, List.length_singleton] at hb; omega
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
      Rfc.Runs.snoc (Rfc.Runs.snoc st.run (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.reportPull none))) q from rfl))
        (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base evDel))) qMid from ⟨rfl, st.body.agrees, st.body.agrees, trivial, delivered, rfl⟩)
  have hRead : udpPullReading.up (.answer (.inr (.Up report))) (.inl (.result (.sendError (.passedUp (ipSendRefusalOf reason))))) := by
    cases reason <;> rfl
  have hKept1 : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ evs1) h' :=
    kept_append_retained_events st.kept ⟨_, hRun1⟩ rfl rfl (.cons hRead .nil) .nil
  have hUpsEq : ups (projectUdpHistory h') = ups (projectUdpHistory h) ++ [.record report] := by
    simp only [h', projectUdpHistory_append, projectUdpHistory_pull_call, ups_append]; rfl
  have bodyCleared0 : RetainedUdpNormalBody mem c { s with send_error := none } cleared (ups (projectUdpHistory h)) n tagged :=
    { config := st.body.config,
      bootstrapMode := st.body.bootstrapMode, ephemeral := st.body.ephemeral, count := st.body.count,
      slots := st.body.slots, ports := st.body.ports, nodup := st.body.nodup, apart := st.body.apart,
      heldPorts := st.body.heldPorts, errs := rfl, sentBound := Nat.zero_le _, perm := st.body.perm,
      far := st.body.far, boot := st.body.boot, agrees := st.body.agrees, queueMap := st.body.queueMap,
      heads := st.body.heads, emptyRow := st.body.emptyRow,
      fifo := fun i sock hi hR => let r := st.body.fifo i sock hi hR; ⟨r.handle, r.rx, r.tx⟩,
      tailsReady := st.body.tailsReady, tagPresent := st.body.tagPresent, emptyReady := st.body.emptyReady }
  have bodyCleared : RetainedUdpNormalBody mem c { s with send_error := none } cleared (ups (projectUdpHistory h')) n tagged :=
    bodyCleared0.with_ups (fun hd => by rw [hUpsEq, handlePort_append])
  obtain ⟨es2, qFinal, taggedFinal, hLvEq, _, hRunF, hKeptF, modeF, hSlotF, wentF⟩ :=
    bodyCleared.queue_failed_v6_step rows hRun1 hKept1 rfl hqf
  have sound : qFinal.res.ReportSlotSound := by
    cases owes : sPost.send_error with
    | none => exact hSlotF owes
    | some _ =>
      intro empty
      have errors := modeF.errs
      rw [owes] at errors
      rw [errors] at empty
      cases empty
  exact ⟨rfl, evs1 ++ es2, qFinal, taggedFinal,
    ⟨by simpa only [List.append_assoc] using hRunF, by simpa only [List.append_assoc] using hKeptF, modeF, sound⟩,
    hLvEq, RetainedUdpEvent.went_append (es := evs1) (RetainedUdpEvent.went_append (q₁ := q) (q' := qMid)
      (es := [.configured (.pull (.reportPull none))]) (RetainedUdpEvent.went_one rfl trivial)
      (RetainedUdpEvent.went_one ⟨rfl, st.body.agrees, st.body.agrees, trivial, delivered, rfl⟩ trivial))
      (wentF.imp_right fun refills e inside => by obtain rfl := refills e inside; trivial)⟩

/-- The reports of the pulls made while a SEND error is owed, in order. -/
inductive UdpSendErrorDrainReports (mem : memory.Memory UM U P Rows Addr) (now : U64) :
    UdpState → UdpState → List Ab → Prop where
  | done {u : UdpState}
      (noError : u.send_error = none) :
      UdpSendErrorDrainReports mem now u u []
  | ipRefusal {u mid out : UdpState} {why : Nr} {reports : List Ab}
      (pending : u.send_error = some why)
      (pulled : (UdpTakes mem).pull u now =
        ok (.Up (.IpResult (some u.send_error_at) (.Refused why)), mid))
      (rest : UdpSendErrorDrainReports mem now mid out reports) :
      UdpSendErrorDrainReports mem now u out (.IpResult (some u.send_error_at) (.Refused why) :: reports)

/-- The same pulls, without their reports. -/
theorem UdpSendErrorDrainReports.toDrain {mem : memory.Memory UM U P Rows Addr} {now : U64}
    {u out : UdpState} {reports : List Ab}
    (recorded : UdpSendErrorDrainReports mem now u out reports) :
    UdpSendErrorDrain mem now u out := by
  induction recorded with
  | done noError => exact .done noError
  | ipRefusal pending pull _ ih => exact .step pending pull ih

/-- The same pulls, as the socket layer reads them. -/
theorem UdpSendErrorDrainReports.toPulls {mem : memory.Memory UM U P Rows Addr} {now : U64}
    {u out : UdpState} {reports : List Ab}
    (recorded : UdpSendErrorDrainReports mem now u out reports) :
    UdpRefusalPulls mem now u reports out := by
  induction recorded with
  | done noError => exact .done noError
  | ipRefusal pending pull _ ih => exact .step pending pull ih

/-- Pulling until no SEND error is owed (what `report_failed_v6` does to UDP) hands up each
owed error once and in order, and keeps the live relation. -/
theorem RetainedUdpBundleState.drain_send_errors_ordered
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u final : UdpState} {now : U64} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (hRows : RowsLawful (uRowsDr mem))
    (st : RetainedUdpBundleState mem c₀ facts₀ n u l h q tagged) (drain : UdpSendErrorDrain mem now u final) :
    ∃ es q' tagged' reports,
      UdpSendErrorDrainReports mem now u final reports ∧
      RetainedUdpBundleState mem c₀ facts₀ n final (l ++ es) (h ++ pullHistoryOfReports reports) q' tagged' ∧
      final.send_error = none ∧ q'.live = q.live ∧
      (u.send_error = none → final = u ∧ es = [] ∧ q' = q ∧ tagged' = tagged ∧ reports = []) ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.Report := by
  have rows := udpRowsOkOfLawful hRows
  induction drain generalizing l h q tagged with
  | @done u noErr =>
    exact ⟨[], q, tagged, [], .done noErr, by simpa [pullHistoryOfReports] using st, noErr, rfl,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, RetainedUdpEvent.went_none q⟩
  | @step u mid out why p someErr hPull rest ih =>
    obtain ⟨rfl, es1, q1, tagged1, st1, hLv1, went1⟩ := st.pull_ip_refusal_step rows someErr hPull
    obtain ⟨es2, q2, tagged2, reports, ordered, st2, hNone, hLv2, _, went2⟩ := ih st1
    exact ⟨es1 ++ es2, q2, tagged2, _ :: reports, .ipRefusal someErr hPull ordered,
      by simpa only [pullHistoryOfReports, List.flatMap_cons, List.append_assoc] using st2,
      hNone, hLv2.trans hLv1, fun h0 => (by rw [someErr] at h0; cases h0),
      RetainedUdpEvent.went_append went1 went2⟩

/-- `drain_send_errors_ordered` without the list of pulls. -/
theorem RetainedUdpBundleState.drain_send_errors
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u final : UdpState} {now : U64} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (hRows : RowsLawful (uRowsDr mem))
    (st : RetainedUdpBundleState mem c₀ facts₀ n u l h q tagged) (drain : UdpSendErrorDrain mem now u final) :
    ∃ es q' tagged' reports,
      RetainedUdpBundleState mem c₀ facts₀ n final (l ++ es) (h ++ pullHistoryOfReports reports) q' tagged' ∧
      final.send_error = none ∧ q'.live = q.live ∧
      (u.send_error = none → final = u ∧ es = [] ∧ q' = q ∧ tagged' = tagged ∧ reports = []) ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.Report := by
  obtain ⟨es, q', tagged', reports, _, drained⟩ := st.drain_send_errors_ordered hRows drain
  exact ⟨es, q', tagged', reports, drained⟩

/-- `Udp.set_sizes` configures the two sizes, whether or not the sources are checked. Nothing
leaves a queue and nothing is reported. -/
theorem RetainedUdpSyncRel.set_sizes_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)} (z4 z6 : Usize)
    (rel : RetainedUdpSyncRel mem c₀ facts₀ n s l h q tagged) :
    let lv' := (UdpLiveCfg.ofCfg (cfgWithLive c₀ q.live)).withSizes z4 z6
    RetainedUdpSyncRel mem c₀ facts₀ n { s with size4_max := z4, size6_max := z6 }
      (l ++ [.configured (.configure lv')]) h { q with live := some lv' } tagged ∧
    ∀ raw4 raw6 ta, HasRetainedPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 ta →
      HasRetainedPendingSources mem c₀ { s with size4_max := z4, size6_max := z6 } { q with live := some lv' }
        (ups (projectUdpHistory h)) n tagged raw4 raw6 ta := by
  intro lv'
  have hRun' := Rfc.Runs.snoc rel.run
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.configure lv')) { q with live := some lv' } from rfl)
  have hKept' : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [.configured (.configure lv')]) h := by
    simpa only [List.append_nil] using kept_append_retained_events (step := []) rel.kept ⟨_, hRun'⟩ rfl rfl .nil .nil
  have hCfgEq : cfgWithLive c₀ (some lv') = { cfgWithLive c₀ q.live with z4 := z4, z6 := z6 } := by
    cases hql : q.live <;> simp only [lv', hql, cfgWithLive, UdpLiveCfg.ofCfg, UdpLiveCfg.withSizes]
  have sized : ∀ {u : UdpState},
      RetainedUdpNormalBody mem (cfgWithLive c₀ q.live) u q.res (ups (projectUdpHistory h)) n tagged →
      RetainedUdpNormalBody mem (cfgWithLive c₀ (some lv')) { u with size4_max := z4, size6_max := z6 }
        q.res (ups (projectUdpHistory h)) n tagged :=
    fun body => by rw [hCfgEq]; exact body.with_sizes
  have keepPending : ∀ raw4 raw6 ta,
      HasRetainedPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 ta →
      HasRetainedPendingSources mem c₀ { s with size4_max := z4, size6_max := z6 } { q with live := some lv' }
        (ups (projectUdpHistory h)) n tagged raw4 raw6 ta := by
    rintro raw4 raw6 ta ⟨p, rfl, rfl, rfl, body⟩
    exact ⟨⟨p.raw4, p.raw6, p.rawAddrs, p.old4, p.old6, p.oldAddrs, p.targetAddrs,
      p.src4Eq, p.src6Eq, p.addrsEq, p.readsTarget,
      by rw [hCfgEq]; exact cfgWithSizes_ok (some (z4, z6)) p.targetOk⟩, rfl, rfl, rfl, sized body⟩
  refine ⟨⟨hRun', hKept', ?_⟩, keepPending⟩
  cases rel.mode with
  | synced body => exact .synced (sized body)
  | pendingCheck p body =>
    obtain ⟨p', _, _, _, body'⟩ := keepPending p.raw4 p.raw6 p.targetAddrs ⟨p, rfl, rfl, rfl, body⟩
    exact .pendingCheck p' body'

end RetainedLiveBundleDrain

#print axioms RetainedUdpNormalBody.queue_failed_v6_step
#print axioms RetainedUdpSyncRel.set_sources_pending
#print axioms RetainedUdpBundleState.pull_ip_refusal_step
#print axioms UdpSendErrorDrainReports.toDrain
#print axioms RetainedUdpBundleState.drain_send_errors_ordered
#print axioms RetainedUdpBundleState.drain_send_errors
#print axioms RetainedUdpSyncRel.set_sizes_step

end StackGlue.Poll
