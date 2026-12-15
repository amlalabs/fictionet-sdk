import StackProofs.Top.Glue.PollUdpConfiguredStable
import UdpLayer.Top.ResolutionPull
import UdpLayer.Top.ResolutionConsumed

/-! Dequeue helpers, raw and addressed report pulls (`Udp.pull` and
`udpApiWithPull`'s report-pull arm), and staged sync-drain recovery into
`UdpConfiguredStable` / `UdpConfiguredStableRel`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredPull

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
private abbrev uRowsPull (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Removing the selected socket's head preserves `UdpConfiguredStable`, leaving
every other socket queue intact and resetting the promoted head's resolution marker. -/
theorem UdpConfiguredStable.remove_head {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s next : UdpState} {l l' : List UdpConfiguredEvent} {h h' : List UdpPullHistoryItem}
    {q q' : RunWithConfig} {tagged earlier later : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    {i : Usize} {socket : Socket U P} {packet : Udp.Host.PendingSend}
    (split : tagged = earlier ++ (i, packet) :: later)
    (noEarlier : pendingAtRow i earlier = [])
    (read : ∀ j, (uRowsPull mem).row next.rows j =
      if j = i then ok (some socket) else (uRowsPull mem).row s.rows j)
    (reset : socket.wait_v6 = .None)
    (run' : Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) l' q')
    (kept' : Kept (udpConfiguredForm facts₀ c₀) udpPullReading l' h')
    (sim' : Sim mem (cfgWithLive c₀ q'.live) next q'.res.udp (ups (projectUdpHistory h')) n)
    (agrees' : q'.res.agrees) (pending' : (earlier ++ later).map Prod.snd = q'.res.pending)
    (fifo' : ∀ j new, j.val < n.val →
      (uRowsPull mem).row next.rows j = ok (some new) →
      Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        (cfgWithLive c₀ q'.live) q'.res.udp (ups (projectUdpHistory h')) j new
        ((pendingAtRow j (earlier ++ later)).map Udp.Host.PendingSend.taken))
    (slot' : q'.res.ReportSlotSound) :
    UdpConfiguredStable mem c₀ facts₀ n next l' h' q' (earlier ++ later) := by
  have queues (j : Usize) := pendingAtRow_drop_head (j := j) split noEarlier
  refine ⟨run', kept', sim'.config.send_error, ⟨sim', agrees', pending', ?_, fifo', ?_, ?_, ?_⟩, slot'⟩
  · intro j new within slot nonempty
    change ∃ entry, (pendingAtRow j (earlier ++ later)).head? = some entry ∧
      HeadResolution new.wait_v6 entry.resolution
    by_cases selected : j = i
    · subst j
      have queued := fifo' i new within slot
      rw [read i, ite_eq_left rfl] at slot
      obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
      cases atHead : pendingAtRow i (earlier ++ later) with
      | nil =>
        rw [atHead, List.map_nil] at queued
        obtain ⟨_, _, _, tx⟩ := queued.tx
        cases tx.sends
        exact (nonempty (UScalar.eq_of_val_eq tx.view.len)).elim
      | cons fresh rest =>
        have member : fresh ∈ (pendingAtRow i tagged).drop 1 := by
          rw [← (queues i).trans (ite_eq_left rfl), atHead]
          exact List.mem_cons_self
        exact ⟨fresh, rfl, by rw [reset, st.body.tailsReady i fresh member]; exact HeadResolution.ready⟩
    · rw [read j, ite_eq_right selected] at slot
      rw [queues, ite_eq_right selected]
      exact st.body.heads j new within slot nonempty
  · intro j p member
    rw [queues] at member
    split at member
    · exact st.body.tailsReady j p (List.mem_of_mem_drop member)
    · exact st.body.tailsReady j p member
  · intro entry member
    have original : entry ∈ tagged := by
      rw [split]
      rcases List.mem_append.mp member with before | after
      · exact List.mem_append_left _ before
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ after)
    obtain ⟨within, old, slot⟩ := st.body.tagPresent entry original
    refine ⟨within, ?_⟩
    rw [read entry.1]
    by_cases selected : entry.1 = i
    · rw [ite_eq_left selected]
      exact ⟨_, rfl⟩
    · rw [ite_eq_right selected]
      exact ⟨old, slot⟩
  · intro j new within slot empty
    rw [read j] at slot
    by_cases selected : j = i
    · rw [ite_eq_left selected] at slot
      obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
      exact reset
    · rw [ite_eq_right selected] at slot
      exact st.body.emptyReady j new within slot empty

/-- Match a native dequeue from a live-configured UDP state to its tracked
FIFO occurrence, retaining every other socket's pending send queue. -/
theorem UdpConfiguredStable.consumed_send {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s next : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {udp : Udp.Host.Run} {request : Udp.Host.SendRequest} {source : Option Udp.Host.Address}
    {ended : Bool} {update : WaitV6 → WaitV6} {g : Nat → List Udp.Host.Taken}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (canonical : ∀ i : Usize, g i.val = (pendingAtRow i tagged).map Udp.Host.PendingSend.taken)
    (consumed : ConsumedSend mem (cfgWithLive c₀ q.live) s next q.res.udp udp
      (ups (projectUdpHistory h)) n g request source ended update)
    (sim : Sim mem (cfgWithLive c₀ q.live) next udp (ups (projectUdpHistory h)) n)
    (reset : ∀ i sock, i.val < n.val →
      (uRowsPull mem).row s.rows i = ok (some sock) →
      g i.val = ⟨request, source, ended⟩ :: (g i.val).drop 1 → update sock.wait_v6 = .None) :
    ∃ earlier packet later,
      q.res.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd ∧
      packet.taken = ⟨request, source, ended⟩ ∧
      let tagged' := earlier ++ later
      let afterRes : Udp.Host.RunWithResolution :=
        { udp := { udp with sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken }
          pending := tagged'.map Prod.snd }
      let after : RunWithConfig := { res := afterRes, live := q.live }
      ∀ l' h',
        (∀ i, handlePort (ups (projectUdpHistory h')) i = handlePort (ups (projectUdpHistory h)) i) →
        Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) l' after →
        Kept (udpConfiguredForm facts₀ c₀) udpPullReading l' h' →
        afterRes.ReportSlotSound →
        UdpConfiguredStable mem c₀ facts₀ n next l' h' after tagged' := by
  obtain ⟨i, old, new, remain, pre, post, inside, row, read, wait, first, beforeSends, afterSends, rowView⟩ :=
    consumed
  have physical : pendingAtRow i tagged ≠ [] := by
    intro empty
    rw [canonical i, empty, List.map_nil] at first
    cases first
  obtain ⟨packet, head⟩ : ∃ packet, (pendingAtRow i tagged).head? = some packet := by
    cases queue : pendingAtRow i tagged with
    | nil => exact (physical queue).elim
    | cons hd tl => exact ⟨hd, rfl⟩
  obtain ⟨earlier, later, split, noEarlier, _⟩ := pendingAtRow_head_position head
  have pending : q.res.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
    rw [← st.body.queueMap, split, List.map_append, List.map_cons]
  have actualHead : pendingAtRow i tagged = packet :: pendingAtRow i later := by
    rw [split]
    simp only [pendingAtRow, List.filterMap_append, List.filterMap_cons, ↓reduceIte]
    change pendingAtRow i earlier ++ packet :: pendingAtRow i later = _
    rw [noEarlier]
    rfl
  have identified := first
  rw [canonical i, actualHead, List.map_cons] at identified
  have pair : packet.taken = ⟨request, source, ended⟩ := (List.cons.inj identified).1
  have tail : (pendingAtRow i later).map Udp.Host.PendingSend.taken = remain :=
    (List.cons.inj identified).2
  refine ⟨earlier, packet, later, pending, pair, ?_⟩
  intro tagged' afterRes after l' h' up run' kept' slot'
  have permutation : udp.sending.Perm afterRes.udp.sending := by
    rw [afterSends]
    apply (List.perm_cons ⟨request, source, ended⟩).1
    have actual := List.perm_middle (a := ⟨request, source, ended⟩) (l₁ := pre) (l₂ := post)
    have exactPosition := List.perm_middle (a := packet.taken)
      (l₁ := (earlier.map Prod.snd).map Udp.Host.PendingSend.taken)
      (l₂ := (later.map Prod.snd).map Udp.Host.PendingSend.taken)
    rw [← beforeSends] at actual
    rw [pair] at exactPosition
    have atPosition : q.res.udp.sending =
        (earlier.map Prod.snd).map Udp.Host.PendingSend.taken ++
          ⟨request, source, ended⟩ :: (later.map Prod.snd).map Udp.Host.PendingSend.taken := by
      rw [← st.body.agrees, pending, List.map_append, List.map_cons, pair]
    rw [← atPosition] at exactPosition
    simpa only [afterRes, tagged', List.map_append] using actual.symm.trans exactPosition
  have clean : new.wait_v6 = .None := by
    rw [wait]
    apply reset i old inside row
    rw [first]; rfl
  have nextSim : Sim mem (cfgWithLive c₀ after.live) next after.res.udp (ups (projectUdpHistory h')) n :=
    sim_ups (sim_sending_perm sim permutation) up
  refine st.remove_head split noEarlier read clean run' kept' nextSim rfl rfl ?_ slot'
  intro j sock within slot
  have row' := rowView.1 j sock within slot
  rw [pendingAtRow_drop_head split noEarlier]
  by_cases selected : j = i
  · subst j
    rw [ite_eq_left rfl, actualHead]
    simpa only [↓reduceIte, List.drop_succ_cons, List.drop_zero, tail] using
      row_congr (q' := after.res.udp) row' rfl (up i)
  · have distinct : j.val ≠ i.val := fun eq => selected (UScalar.eq_of_val_eq eq)
    rw [ite_eq_right selected, ← canonical]
    simpa only [ite_eq_right distinct] using row_congr (q' := after.res.udp) row' rfl (up j)

private theorem runs_insert_reportPull {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {l : List UdpConfiguredEvent} {es : List (Udp.Host.ResolutionEvent Msg)}
    {q q' : RunWithConfig} (marker : Option Bool)
    (hStart : Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) l q)
    (hRun : Rfc.Runs (fun x => x = q) (UdpConfiguredEvent.step facts₀ c₀)
      (es.map (fun e => .pull (.base e))) q') :
    Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀)
      (l ++ .pull (.reportPull marker) :: es.map (fun e => .pull (.base e))) q' := by
  induction es using List.reverseRecOn generalizing q' with
  | nil =>
    simp only [List.map_nil] at hRun
    generalize hxs : ([] : List UdpConfiguredEvent) = xs at hRun
    cases hRun with
    | nil hq => subst hq; exact Rfc.Runs.snoc hStart rfl
    | snoc _ _ => simp at hxs
  | append_singleton es e ih =>
    rw [List.map_append, List.map_singleton] at hRun ⊢
    generalize hxs : es.map (fun e => UdpConfiguredEvent.pull (.base e)) ++ [.pull (.base e)] = xs at hRun
    cases hRun with
    | nil _ => simp at hxs
    | snoc hprev hstep =>
      have hlEq := List.append_inj_left' hxs rfl
      have hevEq := List.singleton_inj.mp (List.append_inj_right' hxs rfl)
      subst hlEq; subst hevEq
      simpa only [List.cons_append, List.append_assoc] using Rfc.Runs.snoc (ih hprev) hstep

/-- Deliver a pending IP SEND refusal from `UdpConfiguredStable` and scan for
the next queued IPv6 resolution failure into the cleared report slot. -/
theorem UdpConfiguredStable.pull_pending_ip_refusal_raw {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)} {reason : Nr}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsPull mem)) (pending : s.send_error = some reason) (now : U64) :
    let report : Ab := .IpResult (some s.send_error_at) (.Refused reason)
    ∃ (next : UdpState) (es : List (Udp.Host.ResolutionEvent Msg)) (q' : RunWithConfig)
      (tagged' : List (Usize × Udp.Host.PendingSend)),
      (UdpTakes mem).pull s now = ok (.Up report, next) ∧
      Rfc.Runs (fun x => x = q) (UdpConfiguredEvent.step facts₀ c₀)
        (es.map (fun e => .pull (.base e))) q' ∧
      UdpConfiguredStable mem c₀ facts₀ n next
        (l ++ es.map (fun e => .pull (.base e))) (h ++ [.up (.record report)]) q' tagged' ∧
      q'.live = q.live ∧
      es.flatMap Udp.Host.ResolutionEvent.below = [] ∧
      es.flatMap Udp.Host.ResolutionEvent.above = [] ∧
      List.Forall₂ Udp.Host.udpResolutionReading.up [.record report]
        (es.flatMap Udp.Host.ResolutionEvent.up) ∧
      es.flatMap Udp.Host.ResolutionEvent.down = [] := by
  intro report
  let c := cfgWithLive c₀ q.live
  let cleared : UdpState := { s with send_error := none }
  let midRes : Udp.Host.RunWithResolution :=
    { q.res with udp := { q.res.udp with host := { q.res.udp.host with sent := q.res.udp.host.sent - 1 }, errors := [] } }
  let qMid : RunWithConfig := { res := midRes, live := q.live }
  let evDel : Udp.Host.ResolutionEvent Msg := .ordinary (.deliverError (ipSendRefusalOf reason))
  let h' : List UdpPullHistoryItem := h ++ [.up (.record report)]
  obtain ⟨delivered, simCleared, ipReport⟩ := deliver_pending_ip_refusal_sim mem st.body.sim pending
  have hStepDel : UdpConfiguredEvent.step facts₀ c₀ q (.pull (.base evDel)) qMid :=
    ⟨rfl, st.body.agrees, st.body.agrees, trivial, delivered, rfl⟩
  have hRun1 := Rfc.Runs.snoc st.run hStepDel
  have hRelStep1 : Rfc.Runs (fun x => x = q) (UdpConfiguredEvent.step facts₀ c₀) [.pull (.base evDel)] qMid :=
    Rfc.Runs.snoc (Rfc.Runs.nil (init := fun x => x = q) rfl) hStepDel
  have hRead : Udp.Host.udpResolutionReading.up (.record report)
      (.result (.sendError (.passedUp (ipSendRefusalOf reason)))) := by
    cases reason <;> rfl
  have hKept1 : Kept (udpConfiguredForm facts₀ c₀) udpPullReading
      (l ++ [.pull (.base evDel)]) h' :=
    kept_append_cfg_base_events (events := [evDel]) (step := [.up (.record report)])
      st.kept ⟨qMid, hRun1⟩ rfl rfl (.cons hRead .nil) .nil
  have hUpsEq : ups (projectUdpHistory h') = ups (projectUdpHistory h) ++ [.record report] := by
    simp only [h', projectUdpHistory_append, ups_append]; rfl
  have bodyCleared : UdpSizeNormalBody mem c cleared midRes (ups (projectUdpHistory h')) n tagged :=
    ⟨by rw [hUpsEq]; exact simCleared, st.body.agrees, st.body.queueMap, st.body.heads,
      fun i sock hi hr => row_congr (st.body.fifo i sock hi hr) rfl (by rw [hUpsEq, handlePort_append]),
      st.body.tailsReady, st.body.tagPresent, st.body.emptyReady⟩
  obtain ⟨next, scanned⟩ := queue_failed_resolution_returns mem rows bodyCleared.sim
  have hPull : (UdpTakes mem).pull s now = ok (.Up report, next) := by
    change Udp.queue_failed_v6 mem cleared = ok next at scanned
    rw [pull_ip_refusal_effect mem s now pending ipReport, scanned, Std.bind_ok]
  have hrb := queue_failed_resolution_readback mem cleared next n bodyCleared.sim.count scanned
  cases hrb.1 with
  | unchanged =>
    exact ⟨cleared, [evDel], qMid, tagged, hPull, hRelStep1,
      ⟨hRun1, hKept1, Or.inl rfl, bodyCleared, fun _ => bodyCleared.no_debt (hrb.2 rfl)⟩,
      rfl, rfl, rfl, .cons hRead .nil, rfl⟩
  | @queued i sock popped inside hrow hfail hne href =>
    obtain ⟨earlier, packet, later, _, _, split, noEarlier, status, _, _, _, body'⟩ :=
      cfg_pop_at_row rows bodyCleared inside hrow hne href (some .AddressUnreachable6) i
        (midRes.udp.host.sent + 1) [.addressUnreachable6] rfl (by simp) (Or.inr (ne_unfit inside))
    rw [hfail] at status
    obtain ⟨token, hdebt⟩ := status.failed_token
    let tagged' := earlier ++ later
    let qRes' : Udp.Host.RunWithResolution :=
      { udp := { midRes.udp with
          host := { midRes.udp.host with sent := midRes.udp.host.sent + 1 }
          sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken
          errors := [.addressUnreachable6] }
        pending := tagged'.map Prod.snd }
    let q' : RunWithConfig := { res := qRes', live := q.live }
    have hpend : midRes.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
      rw [← bodyCleared.queueMap, split, List.map_append, List.map_cons]
    have hsends : midRes.udp.sending =
        (earlier.map Prod.snd ++ packet :: later.map Prod.snd).map Udp.Host.PendingSend.taken := by
      rw [← bodyCleared.agrees, hpend]
    have hStepRefill : UdpConfiguredEvent.step facts₀ c₀ qMid (.pull (.base .refill)) q' := by
      refine ⟨rfl, bodyCleared.agrees, rfl, ?_⟩
      change Udp.Host.QueueResolutionError midRes.udp midRes.pending qRes'.udp qRes'.pending
      rw [hpend]
      simpa only [qRes', tagged', List.map_append] using
        Udp.Host.QueueResolutionError.queue midRes.udp packet (earlier.map Prod.snd) (later.map Prod.snd)
          token hdebt rfl hsends
    have hRun2 : Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀)
        (l ++ [.pull (.base evDel), .pull (.base .refill)]) q' := by
      simpa only [List.append_assoc, List.singleton_append] using Rfc.Runs.snoc hRun1 hStepRefill
    have hRelStep2 : Rfc.Runs (fun x => x = q) (UdpConfiguredEvent.step facts₀ c₀)
        [.pull (.base evDel), .pull (.base .refill)] q' :=
      Rfc.Runs.snoc hRelStep1 hStepRefill
    have hKept2 : Kept (udpConfiguredForm facts₀ c₀) udpPullReading
        (l ++ [.pull (.base evDel), .pull (.base .refill)]) h' :=
      kept_append_cfg_base_events (events := [evDel, .refill]) (step := [.up (.record report)])
        st.kept ⟨q', hRun2⟩ rfl rfl (.cons hRead .nil) .nil
    have hSlot' : q'.res.ReportSlotSound := fun h0 => by cases h0
    exact ⟨_, [evDel, .refill], q', tagged', hPull, hRelStep2,
      ⟨hRun2, hKept2, Or.inr (ne_unfit inside), body', hSlot'⟩,
      rfl, rfl, rfl, .cons hRead .nil, rfl⟩

/-- Quiet raw `Udp.pull` returning `.Nothing` preserves `UdpConfiguredStable` unchanged. -/
theorem UdpConfiguredStable.pull_nothing_raw {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s next : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsPull mem)) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) (now : U64)
    (run : (UdpTakes mem).pull s now = ok (.Nothing, next)) :
    UdpConfiguredStable mem c₀ facts₀ n next l h q tagged := by
  obtain ⟨p, after, native⟩ :=
    pull_sim mem metaLaw rows st.body.sim now (effectiveConfigFacts facts₀ c₀ q.live)
      (effectiveConfigFacts_sendFacts q.live hSendFacts)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (native.returns.symm.trans run))
  obtain ⟨_, _, result⟩ := native.after
  obtain ⟨_, rfl⟩ := result.nothingRun rfl
  exact st.selected rows (by simpa only [List.append_nil] using result.sim) (result.nothing rfl)

/-- When the report slot is empty, an upward SEND refusal from `Udp.pull`
dequeues the selected socket's actual head under the live effective configuration. -/
theorem UdpConfiguredStable.pull_unfit_raw {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s next : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)} {x : Ab}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsPull mem)) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) (now : U64)
    (emptySlot : s.send_error = none)
    (run : (UdpTakes mem).pull s now = ok (.Up x, next)) :
    ∃ (es : List (Udp.Host.ResolutionEvent Msg)) (q' : RunWithConfig)
      (tagged' : List (Usize × Udp.Host.PendingSend)),
      Rfc.Runs (fun r => r = q) (UdpConfiguredEvent.step facts₀ c₀)
        (es.map (fun e => .pull (.base e))) q' ∧
      UdpConfiguredStable mem c₀ facts₀ n next
        (l ++ es.map (fun e => .pull (.base e))) (h ++ [.up (.record x)]) q' tagged' ∧
      q'.live = q.live ∧
      es.flatMap Udp.Host.ResolutionEvent.below = [] ∧
      es.flatMap Udp.Host.ResolutionEvent.above = [] ∧
      List.Forall₂ Udp.Host.udpResolutionReading.up [.record x]
        (es.flatMap Udp.Host.ResolutionEvent.up) ∧
      es.flatMap Udp.Host.ResolutionEvent.down = [] := by
  let c := cfgWithLive c₀ q.live
  let fLive := effectiveConfigFacts facts₀ c₀ q.live
  have hSf : fLive.sendFacts = sendFactsOf c := effectiveConfigFacts_sendFacts q.live hSendFacts
  have noDebt := st.slotSound (by rw [st.body.sim.errs, emptySlot])
  obtain ⟨g, canonical, view⟩ := st.body.row_witness
  obtain ⟨p, result, native⟩ := pull_sim_from_rows mem metaLaw rows st.body.sim now fLive view hSf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (native.returns.symm.trans run))
  obtain ⟨es, udp, proof, dequeue⟩ := native.after
  obtain ⟨selected, request, source, ended, reason, selection, selectedSim, rfl, nextSim, consumed⟩ :=
    dequeue emptySlot x rfl
  let ev : Udp.Host.Ev Msg :=
    refuseEv (sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap request) request source ended reason
  have selectedSt := st.selected rows selectedSim selection
  obtain ⟨earlier, packet, later, position, key, finish⟩ :=
    selectedSt.consumed_send canonical consumed nextSim (fun _ _ _ _ _ => rfl)
  let tagged' := earlier ++ later
  let afterRes : Udp.Host.RunWithResolution :=
    { udp := { udp with sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken }
      pending := tagged'.map Prod.snd }
  let q' : RunWithConfig := { res := afterRes, live := q.live }
  have factual : ev.Factual fLive q.res.udp := proof.factual ev List.mem_cons_self
  have steps := proof.steps
  change PullRun mem s.rows n _ q.res.udp [ev] udp at steps
  have ordinary : Udp.Host.RunStep (Message := Msg) q.res.udp ev udp := by
    generalize hes : [ev] = es at steps
    cases steps with
    | none => cases hes
    | one e q'' step =>
      obtain rfl := (List.cons.inj hes).1
      exact step
    | refill reason' cleared popped delivered room failed removed =>
      exact absurd (List.cons.inj hes).1 (refuseEv_ne_deliver _ _ _ _ _ _)
  have kreq : packet.request = request := congrArg Udp.Host.Taken.req key
  have ksrc : packet.reportedSource = source := congrArg Udp.Host.Taken.source key
  have kend : packet.ended = ended := congrArg Udp.Host.Taken.ended key
  have actual : q.res.udp.sending =
      (earlier.map Prod.snd).map Udp.Host.PendingSend.taken ++
        ⟨request, source, ended⟩ :: (later.map Prod.snd).map Udp.Host.PendingSend.taken := by
    rw [← st.body.agrees, position, List.map_append, List.map_cons, key]
  have reindexed : Udp.Host.RunStep q.res.udp ev afterRes.udp := by
    have hre := refuseEv_reindex ordinary actual
    simpa only [afterRes, tagged', List.map_append] using hre
  have occurrences : Udp.Host.pendingSendsStep q.res.udp.host ev q.res.pending afterRes.pending := by
    rw [position]
    simpa only [afterRes, tagged', List.map_append] using
      refuseEv_pending (by simp [Udp.Host.PendingSend.requestAndSource, kreq, ksrc]) kend
        (noDebt packet (by rw [position]; simp))
  have hResStep : Udp.Host.ResolutionEvent.step fLive q.res (.ordinary ev) afterRes :=
    ⟨st.body.agrees, rfl, factual, reindexed, occurrences⟩
  have hCfgStep : UdpConfiguredEvent.step facts₀ c₀ q (.pull (.base (.ordinary ev))) q' :=
    ⟨rfl, hResStep⟩
  have advanced := Rfc.Runs.snoc st.run hCfgStep
  have hRelStep : Rfc.Runs (fun r => r = q) (UdpConfiguredEvent.step facts₀ c₀)
      [.pull (.base (.ordinary ev))] q' :=
    Rfc.Runs.snoc (Rfc.Runs.nil (init := fun r => r = q) rfl) hCfgStep
  have hBelow : ([Udp.Host.ResolutionEvent.ordinary ev]).flatMap Udp.Host.ResolutionEvent.below = [] := by
    change ev.below.map Sum.inl ++ [] = []; rw [refuseEv_below]; rfl
  have hAbove : ([Udp.Host.ResolutionEvent.ordinary ev]).flatMap Udp.Host.ResolutionEvent.above = [] := by
    change ev.above ++ [] = []; rw [refuseEv_above]; rfl
  have hMade : List.Forall₂ Udp.Host.udpResolutionReading.up [.record x]
      (([Udp.Host.ResolutionEvent.ordinary ev]).flatMap Udp.Host.ResolutionEvent.up) := by
    change List.Forall₂ Udp.Host.udpResolutionReading.up [.record x] (ev.up ++ [])
    rw [List.append_nil]
    have visible : List.Forall₂ upRel [.record x] ev.up := by
      simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using proof.up
    exact visible.imp (fun a u reads => (udpReading_up_iff a u).2 reads)
  have hDown : ([Udp.Host.ResolutionEvent.ordinary ev]).flatMap Udp.Host.ResolutionEvent.down = [] := by
    change ev.down ++ [] = []; rw [refuseEv_down]; rfl
  have hKept : Kept (udpConfiguredForm facts₀ c₀) udpPullReading
      (l ++ [.pull (.base (.ordinary ev))]) (h ++ [.up (.record x)]) :=
    kept_append_cfg_base_events (events := [.ordinary ev]) (step := [.up (.record x)])
      st.kept ⟨q', advanced⟩ hBelow
      (by rw [hAbove]; rfl)
      (by
        rw [List.forall₂_map_right_iff]
        have hm := hMade
        generalize hus : ([Udp.Host.ResolutionEvent.ordinary ev]).flatMap Udp.Host.ResolutionEvent.up = us at hm ⊢
        cases hm with
        | cons h1 h2 =>
          cases h2
          exact .cons h1 .nil)
      (by rw [hDown]; exact .nil)
  have handles : ∀ i,
      handlePort (ups (projectUdpHistory (h ++ [.up (.record x)]))) i =
        handlePort (ups (projectUdpHistory h)) i := by
    intro i
    rw [projectUdpHistory_append, ups_append]
    change handlePort (ups (projectUdpHistory h) ++ [.record x]) i = _
    rw [handlePort_append]
  have slot' : afterRes.ReportSlotSound :=
    st.slotSound.ordinary hResStep (fun r h => refuseEv_ne_deliver _ _ _ _ _ r h)
  exact ⟨[.ordinary ev], q', tagged', hRelStep,
    finish (l ++ [.pull (.base (.ordinary ev))]) (h ++ [.up (.record x)]) handles advanced hKept slot',
    rfl, hBelow, hAbove, hMade, hDown⟩

/-- Complete raw `Udp.pull` transition from `UdpConfiguredStable` covering pending
IP refusals, quiet `.Nothing`, and live-configured SEND refusals. -/
theorem UdpConfiguredStable.pull_raw {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsPull mem)) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) (now : U64) :
    ∃ (p : layer.Pulled Ab) (next : UdpState) (es : List (Udp.Host.ResolutionEvent Msg))
      (q' : RunWithConfig) (tagged' : List (Usize × Udp.Host.PendingSend)),
      (UdpTakes mem).pull s now = ok (p, next) ∧
      Rfc.Runs (fun r => r = q) (UdpConfiguredEvent.step facts₀ c₀)
        (es.map (fun e => .pull (.base e))) q' ∧
      UdpConfiguredStable mem c₀ facts₀ n next
        (l ++ es.map (fun e => .pull (.base e))) (h ++ pulled p) q' tagged' ∧
      q'.live = q.live ∧
      es.flatMap Udp.Host.ResolutionEvent.below = [] ∧
      es.flatMap Udp.Host.ResolutionEvent.above = [] ∧
      List.Forall₂ Udp.Host.udpResolutionReading.up (ups (pulled p : List UdpBaseHistoryItem))
        (es.flatMap Udp.Host.ResolutionEvent.up) ∧
      es.flatMap Udp.Host.ResolutionEvent.down = [] := by
  cases slot : s.send_error with
  | some reason =>
    obtain ⟨next, es, q', tagged', hPull, hStep, st', hLv, hB, hA, hU, hD⟩ :=
      st.pull_pending_ip_refusal_raw rows slot now
    exact ⟨.Up (.IpResult (some s.send_error_at) (.Refused reason)), next, es, q', tagged',
      hPull, hStep, st', hLv, hB, hA, hU, hD⟩
  | none =>
    obtain ⟨p, next, native⟩ :=
      pull_sim mem metaLaw rows st.body.sim now (effectiveConfigFacts facts₀ c₀ q.live)
        (effectiveConfigFacts_sendFacts q.live hSendFacts)
    cases p with
    | Nothing =>
      exact ⟨.Nothing, next, [], q, tagged, native.returns, .nil rfl,
        by simpa only [List.map_nil, List.append_nil, pulled] using
          st.pull_nothing_raw metaLaw rows hSendFacts now native.returns,
        rfl, rfl, rfl, .nil, rfl⟩
    | Taken =>
      obtain ⟨_, _, proof⟩ := native.after
      exact (proof.not_taken rfl).elim
    | Up x =>
      obtain ⟨es, q', tagged', hStep, st', hLv, hB, hA, hU, hD⟩ :=
        st.pull_unfit_raw metaLaw rows hSendFacts now slot native.returns
      exact ⟨.Up x, next, es, q', tagged', native.returns, hStep, st', hLv, hB, hA, hU, hD⟩

/-- Exact `MeetsRfc.pull` clause for `UdpConfiguredStableRel` over
`udpConfiguredForm facts₀ c₀` and `udpPullReading`. -/
theorem udpConfiguredStableRel_pull {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsPull mem)) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} (now : U64)
    (rel : UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    let r := udpConfiguredForm facts₀ c₀
    ∃ p s' es, (UdpTakes mem).pull s now = ok (p, s') ∧
      UdpConfiguredStableRel mem c₀ facts₀ n s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ x, p = .Up x → ∀ why : Ur, True → ∃ s'' es', (UdpTakes mem).refused s' now why = ok s'' ∧
        UdpConfiguredStableRel mem c₀ facts₀ n s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨p, next, es, q', tagged', hPull, _, st', _, _, _, _, _⟩ :=
    st.pull_raw metaLaw rows hSendFacts now
  refine ⟨p, next, es.map (fun e => .pull (.base e)), hPull, ⟨q', tagged', st'⟩,
    udpConfiguredForm_at _ _ _ _, st'.onTime rows hSendFacts _ _, fun x hp why _ => ?_⟩
  subst hp
  have refused := st'.upper_refusal rows why
  refine ⟨next, [.pull (.base (.ordinary .upperRefusal))], rfl,
    ⟨q', tagged', by simpa only [pulled, List.append_assoc, List.singleton_append] using refused⟩,
    udpConfiguredForm_at _ _ _ _, refused.onTime rows hSendFacts _ _⟩

/-- Addressed report pull (`udpApiWithPull`'s `.inr ()` call) on `UdpConfiguredStable`,
matching `udpPullReading` byte-for-byte via `udpAddressedPullEvents`. -/
theorem UdpConfiguredStable.pull_addressed {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsPull mem)) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) (now : U64) :
    ∃ (report : layer.Pulled Ab) (next : UdpState) (es : List (Udp.Host.ResolutionEvent Msg))
      (q' : RunWithConfig) (tagged' : List (Usize × Udp.Host.PendingSend)),
      (UdpTakes mem).pull s now = ok (report, next) ∧
      UdpConfiguredStable mem c₀ facts₀ n next
        (l ++ (udpAddressedPullEvents report es).map .pull)
        (h ++ [.above (.call (.inr ())), .up (.answer (.inr report))]) q' tagged' ∧
      q'.live = q.live := by
  obtain ⟨report, next, es, q', tagged', hPull, hStep, st', hLv, hB, hA, hU, hD⟩ :=
    st.pull_raw metaLaw rows hSendFacts now
  let marker : Option Bool := match (generalizing := false) report with
    | .Nothing => some false
    | .Taken => some true
    | .Up _ => none
  have hMapEq : (udpAddressedPullEvents report es).map UdpConfiguredEvent.pull =
      .pull (.reportPull marker) :: es.map (fun e => .pull (.base e)) := by
    unfold udpAddressedPullEvents
    simp only [marker, List.map_cons, List.map_map]
    cases report <;> rfl
  have hRun' : Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀)
      (l ++ (udpAddressedPullEvents report es).map .pull) q' := by
    rw [hMapEq]; exact runs_insert_reportPull marker st.run hStep
  have hKept' := kept_append_cfg_addressed_pull st.kept ⟨q', hRun'⟩ hB hA hU hD
  have hProjEq :
      projectUdpHistory (h ++ [.above (.call (.inr ())), .up (.answer (.inr report))]) =
        projectUdpHistory (h ++ pulled report) := by
    rw [projectUdpHistory_append, projectUdpHistory_append, projectUdpHistory_pull_call]
    cases report <;> rfl
  refine ⟨report, next, es, q', tagged', hPull,
    ⟨hRun', hKept', st'.notUnfit, ?_, st'.slotSound⟩, hLv⟩
  rw [hProjEq]; exact st'.body

/-- Bridge any staged `UdpConfiguredRel` through `UdpSendErrorDrain` and
`Udp.check_sources` back into steady-state `UdpConfiguredStableRel`. -/
theorem udpConfiguredStableRel_staged_drain_to_stable {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsPull mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u uDrained uChecked : UdpState} {now : U64}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (rel : UdpConfiguredRel mem c₀ facts₀ n u l h q tagged)
    (hSlotIfNone : u.send_error = none → q.res.ReportSlotSound)
    (drain : UdpSendErrorDrain mem now u uDrained)
    (compatible : ∀ {log history q' pending} raw4 raw6 targetAddrs,
      UdpConfiguredRel mem c₀ facts₀ n uDrained log history q' pending →
      HasPendingSources mem c₀ uDrained q' (ups (projectUdpHistory history)) n pending
        raw4 raw6 targetAddrs →
      QueueSourcesCompatible { cfgWithLive c₀ q'.live with
        s4 := UdpEffect.source4Of raw4 targetAddrs, s6 := raw6, addrs := targetAddrs } q'.res.udp)
    (hchk : Udp.check_sources mem uDrained = ok uChecked) :
    ∃ es reports,
      UdpConfiguredStableRel mem c₀ facts₀ n uChecked (l ++ es) (h ++ pullHistoryOfReports reports) ∧
      uChecked.send_error = none := by
  obtain ⟨esDrain, qD, taggedD, reports, relD, _, hNoneD, _, hIdleD, hSlotD, _⟩ :=
    udp_send_error_drain_preserves_configured_rel hRows hSendFacts rel drain
  have hSlotDrained : qD.res.ReportSlotSound := by
    cases hErr0 : u.send_error with
    | none => obtain ⟨_, _, hQEq, _, _⟩ := hIdleD hErr0; rw [hQEq]; exact hSlotIfNone hErr0
    | some _ => exact hSlotD (by rw [hErr0]; simp)
  obtain ⟨esChk, qC, relC, smC, hResEq, _⟩ :=
    relD.check_sources_step hM hRows
      (fun raw4 raw6 target pending => compatible raw4 raw6 target relD pending) (Or.inl hNoneD) hchk
  have hChkNone : uChecked.send_error = none := by
    unfold Udp.check_sources at hchk
    obtain ⟨_, _, hchk⟩ := Library.bind_ok_inv hchk
    obtain ⟨_, _, hchk⟩ := Library.bind_ok_inv hchk
    obtain ⟨_, _, hchk⟩ := Library.bind_ok_inv hchk
    cases Library.ok_inj hchk
    exact hNoneD
  refine ⟨esDrain ++ esChk, reports, ?_, hChkNone⟩
  rw [← List.append_assoc]
  exact UdpConfiguredStableRel.of_sync_exit relC smC hChkNone (by rw [hResEq]; exact hSlotDrained)

/-- Whole-call `InterfaceOf.sync_sockets_slow` exit directly into `UdpConfiguredStableRel`. -/
theorem sync_sockets_slow_udp_configured_stable_exit
    {R MB : Usize} {TM TE UE B G C O : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {initial joined : Joined R MB TM UM B G C O U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {control : Control} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List UdpPullEvent} {h : List UdpPullHistoryItem} {targetAddrs : UdpEffect.AddressLists}
    (hM : SliceLawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsPull udp.fictionet_layer_udpmemoryMemoryInst))
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (prior : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial joined)
    (related : Related s ss control joined)
    (live : PrefixLive tcp udp (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial) s ss control joined)
    (rel : UdpReportPullRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h)
    (hReads : ∀ addrs', udp.set_addresses ss.udp.udp.addresses s.stack.addresses = ok addrs' →
      UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst addrs' targetAddrs)
    (hOk : CfgOk { c₀ with
      s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs,
      s6 := s.stack.sources.2,
      addrs := targetAddrs })
    (hCompat : ∀ q tagged, StableCallRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp
      (udpPullLog l) (projectUdpHistory h) q tagged →
      QueueSourcesCompatible { c₀ with
        s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs,
        s6 := s.stack.sources.2,
        addrs := targetAddrs } q.udp)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    let j' := joinedView s ss' control
    PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial j' ∧
    PrefixLive tcp udp (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial) s ss' control j' ∧
    ∃ uChecked es reports,
      UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n uChecked
        (l.map UdpConfiguredEvent.pull ++ es) (h ++ pullHistoryOfReports reports) ∧
      uChecked.send_error = none := by
  obtain ⟨hReach', hLive', uChecked, es, q', tagged', preRep, postRep, _, _,
    relC, smC, hLvEq, hNone, hSlot, _, _⟩ :=
    sync_sockets_slow_udp_configured_replay hM hRows hSendFacts prior related live rel hReads hOk hCompat run
  rw [← hLvEq] at smC
  exact ⟨hReach', hLive', uChecked, es, preRep ++ postRep,
    UdpConfiguredStableRel.of_sync_exit relC smC hNone hSlot, hNone⟩

end ConfiguredPull

#print axioms UdpConfiguredStable.remove_head
#print axioms UdpConfiguredStable.consumed_send
#print axioms UdpConfiguredStable.pull_pending_ip_refusal_raw
#print axioms UdpConfiguredStable.pull_nothing_raw
#print axioms UdpConfiguredStable.pull_unfit_raw
#print axioms UdpConfiguredStable.pull_raw
#print axioms udpConfiguredStableRel_pull
#print axioms UdpConfiguredStable.pull_addressed
#print axioms udpConfiguredStableRel_staged_drain_to_stable
#print axioms sync_sockets_slow_udp_configured_stable_exit

end StackGlue.Poll
