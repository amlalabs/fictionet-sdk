import StackProofs.Top.Glue.PollUdpRetainedBundleProgress

/-! IPv6 address-resolution callbacks (`failed_v6` and `waiting_for_v6` +
`deferred`) on `RetainedUdpBundleState` / `RetainedUdpBundleRel`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedV6Callbacks

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
local notation "UdpLayer" mem =>
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal mem

private abbrev uRowsPg (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Native `Layer.failed_v6` on `RetainedUdpBundleState`. -/
theorem RetainedUdpBundleState.failed_v6 {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsPg mem)) (now : U64) (token : U128) :
    ∃ next after tagged' es,
      (UdpLayer mem).failed_v6 s now token = ok next ∧
      RetainedUdpBundleState mem c₀ facts₀ n next (l ++ es) (h ++ [.failed token.val]) after tagged' ∧
      after.live = q.live ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es after ∧ ∀ e ∈ es, e.Plain := by
  let mark (packet : Udp.Host.PendingSend) :=
    { packet with resolution := packet.resolution.recordFailure token.val }
  let taggedM := tagged.map fun entry => (entry.1, mark entry.2)
  let afterMarkRes : Udp.Host.RunWithResolution :=
    { q.res with pending := Udp.Host.recordResolutionFailure token.val q.res.pending }
  let afterMark : RunWithConfig := { res := afterMarkRes, live := q.live }
  obtain ⟨markedRows, read, count, run⟩ := failed_resolution_effect mem rows s now token n st.body.count
  have step := Udp.Host.ResolutionStep.failed q.res.pending token.val
  have markedAgrees : afterMarkRes.agrees := step.keeps_taken.trans st.body.agrees
  have committed : Udp.Host.ResolutionEvent.step (Message := Msg)
      (effectiveConfigFacts facts₀ c₀ q.live) q.res (.notice (.failed token.val)) afterMarkRes :=
    ⟨st.body.agrees, markedAgrees, rfl, step⟩
  have runMark := Rfc.Runs.snoc st.run
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base (.notice (.failed token.val))))) afterMark from
      ⟨rfl, committed⟩)
  have keptMark := kept_append_retained_base_events (events := [.notice (.failed token.val)])
    (step := [.failed token.val]) st.kept ⟨afterMark, runMark⟩ rfl rfl .nil .nil
  have sameUp : ups (projectUdpHistory (h ++ [.failed token.val])) = ups (projectUdpHistory h) := by
    rw [projectUdpHistory_append, ups_append]; exact List.append_nil _
  have hRowSome : ∀ i sk, i.val < n.val → (uRowsPg mem).row markedRows i = ok (some sk) →
      ∃ old, (uRowsPg mem).row s.rows i = ok (some old) ∧ sk = markResolutionFailed token old := by
    intro i sk hi hR; obtain ⟨old, _, acc⟩ := rows.law.agree s.rows i
    rw [read i hi, acc.row, bind_ok] at hR
    cases old with
    | none => cases Library.ok_inj hR
    | some v => exact ⟨v, acc.row, (Option.some.inj (Library.ok_inj hR)).symm⟩
  have hRowNone : ∀ i, i.val < n.val → (uRowsPg mem).row markedRows i = ok none →
      (uRowsPg mem).row s.rows i = ok none := by
    intro i hi hR; obtain ⟨old, _, acc⟩ := rows.law.agree s.rows i
    rw [read i hi, acc.row, bind_ok] at hR
    cases old with
    | none => exact acc.row
    | some _ => cases Library.ok_inj hR
  have hSlots : Udp.Host.udpSlotCount (uRowsPg mem) markedRows = (cfgWithLive c₀ q.live).slotCount := by
    rw [udpSlotCount_replace (uRowsPg mem) st.body.count count (fun i hi => by
      obtain ⟨old, _, acc⟩ := rows.law.agree s.rows i
      rw [read i hi, acc.row, bind_ok]; cases old <;> simp), st.body.slots]
  let markedState : UdpState := { s with rows := markedRows }
  have hTagPresM : ∀ e ∈ taggedM, e.1.val < n.val ∧ ∃ sk, (uRowsPg mem).row markedRows e.1 = ok (some sk) := by
    intro e he; obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp he
    obtain ⟨hi, sk, hR⟩ := st.body.tagPresent old hOld
    exact ⟨hi, markResolutionFailed token sk, by rw [read old.1 hi, hR, bind_ok, Option.map_some]⟩
  have hQMapM : taggedM.map Prod.snd = afterMarkRes.pending := by
    simp only [taggedM, afterMarkRes, List.map_map, Function.comp_def,
      Udp.Host.recordResolutionFailure, ← st.body.queueMap, mark]
  have bodyMark : RetainedUdpNormalBody mem (cfgWithLive c₀ afterMark.live) markedState afterMark.res
      (ups (projectUdpHistory (h ++ [.failed token.val]))) n taggedM :=
    ({ config := st.body.config, bootstrapMode := st.body.bootstrapMode, ephemeral := st.body.ephemeral,
       count := count, slots := hSlots,
       ports := fun p => by
         rw [st.body.ports p]; constructor
         · rintro ⟨i, s0, hb, rfl⟩
           exact ⟨i, markResolutionFailed token s0,
             ⟨hb.lt, by rw [read i hb.lt, hb.row, bind_ok, Option.map_some], hb.bound⟩, rfl⟩
         · rintro ⟨i, sk, hb, rfl⟩
           obtain ⟨old, hOld, rfl⟩ := hRowSome i sk hb.lt hb.row
           exact ⟨i, old, ⟨hb.lt, hOld, hb.bound⟩, rfl⟩
       nodup := st.body.nodup,
       apart := fun i j si sj hi hj hRi hRj hp1 hp2 hne => by
         obtain ⟨oi, hOi, rfl⟩ := hRowSome i si hi hRi
         obtain ⟨oj, hOj, rfl⟩ := hRowSome j sj hj hRj
         exact st.body.apart i j oi oj hi hj hOi hOj hp1 hp2 hne
       heldPorts := st.body.heldPorts, errs := st.body.errs, sentBound := st.body.sentBound,
       perm := by
         have hP := flatMap_filterMap_perm_map (n := n) (tagged := taggedM) (fun e he => (hTagPresM e he).1)
         rw [hQMapM, markedAgrees] at hP; exact hP
       far := st.body.far,
       boot := ⟨st.body.boot.mode, fun p => by
           rw [st.body.boot.ports p]; constructor
           · rintro ⟨i, s0, hb, rfl⟩
             exact ⟨i, markResolutionFailed token s0,
               ⟨hb.lt, by rw [read i hb.lt, hb.row, bind_ok, Option.map_some], hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
           · rintro ⟨i, sk, hb, rfl⟩
             obtain ⟨old, hOld, rfl⟩ := hRowSome i sk hb.lt hb.row
             exact ⟨i, old, ⟨hb.lt, hOld, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩,
         fun i sk hi hR hAcq => by
           obtain ⟨old, hOld, rfl⟩ := hRowSome i sk hi hR
           have acquiring := st.body.boot.acquiring i old hi hOld hAcq
           exact ⟨acquiring.port_ne, acquiring.address, acquiring.remote⟩⟩,
       agrees := markedAgrees, queueMap := hQMapM,
       heads := fun i sock inside slot nonempty => by
         change ∃ packet, (pendingAtRow i taggedM).head? = some packet ∧ HeadResolution sock.wait_v6 packet.resolution
         rw [show pendingAtRow i taggedM = (pendingAtRow i tagged).map mark from pendingAtRow_map i mark tagged, List.head?_map]
         exact st.body.heads.record_failure mem token rows.law read i sock inside slot nonempty
       emptyRow := fun i hi hN => by
         have hN0 := hRowNone i hi hN
         rw [pendingAtRow_map i mark tagged, (st.body.emptyRow i hi hN0).1]
         exact ⟨rfl, (st.body.emptyRow i hi hN0).2⟩
       fifo := fun i sock inside slot => by
         obtain ⟨old, hOld, rfl⟩ := hRowSome i sock inside slot
         have orig := st.body.fifo i old inside hOld
         obtain ⟨esT, metT, payT, hTxT⟩ := orig.tx
         refine ⟨orig.handle, RxQueue.socket orig.rx rfl rfl rfl rfl, esT, metT, payT,
           ⟨hTxT.view, hTxT.cap, ?_⟩⟩
         rw [pendingAtRow_map i mark tagged, List.forall₂_map_right_iff]
         exact hTxT.sends.imp fun m p hs =>
           { outbound := hs.outbound, destination := hs.destination, dst_port := hs.dst_port,
             data := hs.data, no_options := hs.no_options, reported := hs.reported, fits := hs.fits,
             ended := hs.ended, sameFamily := hs.sameFamily, accepted := ⟨hs.accepted.reported, hs.accepted.accepted, hs.accepted.origin⟩ }
       tailsReady := fun i packet member => by
         rw [pendingAtRow_map, ← List.map_drop, List.mem_map] at member
         obtain ⟨old, oldMember, rfl⟩ := member
         simp only [mark, st.body.tailsReady i old oldMember, Udp.Host.SendResolution.recordFailure]
       tagPresent := hTagPresM,
       emptyReady := fun i sock inside slot empty => by
         obtain ⟨old, hOld, rfl⟩ := hRowSome i sock inside slot
         simp only [markResolutionFailed, st.body.emptyReady i old inside hOld empty] } :
      RetainedUdpNormalBody mem (cfgWithLive c₀ afterMark.live) markedState afterMark.res
        (ups (projectUdpHistory h)) n taggedM).with_ups (fun _ => by rw [sameUp])
  cases slot : markedState.send_error with
  | some reason =>
    have scanned : Udp.queue_failed_v6 mem markedState = ok markedState := by
      simp [Udp.queue_failed_v6, slot, core.option.Option.is_some]
    have sound : afterMark.res.ReportSlotSound := fun empty => by
      have hne := bodyMark.errs; rw [slot] at hne; rw [hne] at empty; cases empty
    exact ⟨markedState, afterMark, taggedM, [.configured (.pull (.base (.notice (.failed token.val))))],
      run.trans scanned, ⟨runMark, keptMark, bodyMark, sound⟩, rfl, RetainedUdpEvent.went_one ⟨rfl, committed⟩ trivial⟩
  | none =>
    obtain ⟨next, scan⟩ := bodyMark.queue_failed_v6_returns rows slot
    obtain ⟨es2, q', tagged', hLv', _, hRun', hKept', body', hSlot', wentScan⟩ :=
      bodyMark.queue_failed_v6_step rows runMark keptMark slot scan
    have sound : q'.res.ReportSlotSound := by
      cases hErr' : next.send_error with
      | none => exact hSlot' hErr'
      | some _ => intro empty; have hne := body'.errs; rw [hErr'] at hne; rw [hne] at empty; cases empty
    refine ⟨next, q', tagged', .configured (.pull (.base (.notice (.failed token.val)))) :: es2, run.trans scan, ?_, hLv',
      RetainedUdpEvent.went_append (RetainedUdpEvent.went_one (facts₀ := facts₀) (c₀ := c₀)
        (Holds := RetainedUdpEvent.Plain) (q := q) (q' := afterMark)
        (e := .configured (.pull (.base (.notice (.failed token.val))))) ⟨rfl, committed⟩ trivial)
        (wentScan.imp_right fun refills e inside => by obtain rfl := refills e inside; trivial)⟩
    simpa only [List.append_assoc, List.singleton_append] using
      RetainedUdpBundleState.mk hRun' hKept' body' sound

/-- Resolution failure callback on `RetainedUdpBundleRel` (matching `UdpBundlePack.failedV6`). -/
theorem retainedUdpBundleRel_failed_v6 {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRowsPg mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {h : List UdpPullHistoryItem} (now : U64) (token : U128)
    (related : ∃ l, RetainedUdpBundleRel mem c₀ facts₀ n s l h) :
    ∃ next, (UdpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      ∃ l, RetainedUdpBundleRel mem c₀ facts₀ n next l (h ++ [.failed token.val]) := by
  obtain ⟨l, q, tagged, st⟩ := related
  obtain ⟨next, after, tagged', es, run, kept, _⟩ := st.failed_v6 (udpRowsOkOfLawful hRows) now token
  exact ⟨next, run, l ++ es, after, tagged', kept⟩

private theorem RetainedUdpBundleState.prepared_ipv6_head {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {header : fictionet_core.layer.Header Rd}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    (ready : RetainedReady mem s n header) {address : Std.Array U8 16#usize}
    (ipv6 : header.requested.destination = .V6 address) :
    ∃ sock packet,
      (uRowsPg mem).row s.rows s.chosen = ok (some sock) ∧
      sock.tx.len ≠ 0#usize ∧ (pendingAtRow s.chosen tagged).head? = some packet ∧
      packet.request.destination.isV4 = false := by
  obtain ⟨_, i, sock, _, _, entry, _, _, _, selected, inside, read, view, _, _, sending, _⟩ := ready.ready
  obtain ⟨_, _, _, fifo⟩ := (st.body.fifo i sock inside read).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det fifo.view view
  have nonempty : sock.tx.len ≠ 0#usize := by
    intro empty; have len := view.len; rw [empty] at len; simp at len
  obtain ⟨packet, head, _⟩ := st.body.heads i sock inside read nonempty
  change (pendingAtRow i tagged).head? = some packet at head
  have destination : entry.remote = header.requested.destination := by
    unfold send_of at sending
    split at sending <;>
      obtain ⟨_, _, made⟩ := Library.bind_ok_inv sending <;>
      exact congrArg (fun req : fictionet_interface_datagrams.IpSend U32 Unit => req.destination) (Library.ok_inj made)
  have family : packet.request.destination.isV4 = false := by
    have queued := fifo.sends
    cases sameQueue : pendingAtRow i tagged with
    | nil => rw [sameQueue] at head; cases head
    | cons first _ =>
      rw [sameQueue] at head queued
      obtain rfl := (Option.some.inj head).symm
      cases queued with
      | cons sends _ =>
        have sameDest : toAddress entry.remote = packet.request.destination := sends.destination
        rw [← sameDest, destination, ipv6]; rfl
  exact ⟨sock, packet, by rw [selected]; exact read, nonempty, by rw [selected]; exact head, family⟩

private theorem RetainedUdpBundleState.waiting {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsPg mem)) {sock : Socket U P}
    (selected : (uRowsPg mem).row s.rows s.chosen = ok (some sock))
    (nonempty : sock.tx.len ≠ 0#usize)
    {packet : Udp.Host.PendingSend} (head : (pendingAtRow s.chosen tagged).head? = some packet)
    (ipv6 : packet.request.destination.isV4 = false) (token : U128) :
    ∃ next after tagged',
      (UdpLayer mem).waiting_for_v6 s token = ok next ∧
      RetainedUdpBundleState mem c₀ facts₀ n next (l ++ [.configured (.pull (.base (.notice (.waiting token.val))))])
        (h ++ [.waiting token.val]) after tagged' ∧
      after.live = q.live ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) [.configured (.pull (.base (.notice (.waiting token.val))))] after ∧
      ∀ e ∈ [RetainedUdpEvent.configured (.pull (.base (.notice (.waiting token.val))))], e.Plain := by
  have within : s.chosen.val < n.val := by
    by_contra outside
    rw [rows.past s.rows n s.chosen st.body.count (Nat.le_of_not_gt outside)] at selected
    cases Library.ok_inj selected
  obtain ⟨earlier, later, split, noEarlier, _⟩ := pendingAtRow_head_position head
  let marked : Udp.Host.PendingSend := { packet with resolution := .waiting token.val }
  let tagged' := earlier ++ (s.chosen, marked) :: later
  let afterRes : Udp.Host.RunWithResolution := { q.res with pending := tagged'.map Prod.snd }
  let after : RunWithConfig := { res := afterRes, live := q.live }
  have position : q.res.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
    rw [← st.body.queueMap, split, List.map_append, List.map_cons]
  let fLive := effectiveConfigFacts facts₀ c₀ q.live
  obtain ⟨next, run, heads, step⟩ := st.body.heads.waiting_step mem rows st.body.count
    selected nonempty st.body.agrees head ipv6 position fLive token
  obtain ⟨other2, ran2, read⟩ := waiting_for_v6_effect mem rows s token
  have hNext2 : other2 = next := Library.ok_inj (ran2.symm.trans run); rw [hNext2] at read
  obtain ⟨_, absent⟩ | ⟨old, oldRead, hNextFields, hCount, read⟩ := read
  · rw [selected] at absent; cases Library.ok_inj absent
  have hOld : old = sock := (Option.some.inj (Library.ok_inj (selected.symm.trans oldRead))).symm
  rw [hOld] at read
  have hCnt' := hCount.trans st.body.count
  have sameTail (i : Usize) : (pendingAtRow i tagged').drop 1 = (pendingAtRow i tagged).drop 1 := by
    by_cases chosen : i = s.chosen
    · subst i
      simp only [tagged', split, pendingAtRow, List.filterMap_append, List.filterMap_cons, ↓reduceIte]
      change (pendingAtRow s.chosen earlier ++ marked :: pendingAtRow s.chosen later).drop 1 =
        (pendingAtRow s.chosen earlier ++ packet :: pendingAtRow s.chosen later).drop 1
      rw [noEarlier]; rfl
    · simp [tagged', split, pendingAtRow, List.filterMap_append, Ne.symm chosen]
  have nextHeads (i : Usize) :
      (pendingAtRow i tagged').head? = if i = s.chosen then some marked else (pendingAtRow i tagged).head? := by
    by_cases chosen : i = s.chosen
    · subst i
      simp only [tagged', pendingAtRow, List.filterMap_append, List.filterMap_cons, ↓reduceIte]
      change (pendingAtRow s.chosen earlier ++ marked :: pendingAtRow s.chosen later).head? = _
      rw [noEarlier]; rfl
    · simp [tagged', split, pendingAtRow, List.filterMap_append, chosen, Ne.symm chosen]
  have committed : Udp.Host.ResolutionEvent.step (Message := Msg) fLive q.res (.notice (.waiting token.val)) afterRes := by
    simpa only [afterRes, tagged', marked, List.map_append, List.map_cons] using step
  have run' := Rfc.Runs.snoc st.run
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base (.notice (.waiting token.val))))) after from
      ⟨rfl, committed⟩)
  have kept' := kept_append_retained_base_events (events := [.notice (.waiting token.val)])
    (step := [.waiting token.val]) st.kept ⟨after, run'⟩ rfl rfl .nil .nil
  have sameUp : ups (projectUdpHistory (h ++ [.waiting token.val])) = ups (projectUdpHistory h) := by
    rw [projectUdpHistory_append, ups_append]; exact List.append_nil _
  have hRowOf : ∀ i sk, (uRowsPg mem).row next.rows i = ok (some sk) →
      (i = s.chosen ∧ sk = { sock with wait_v6 := .Resolving token }) ∨
      (i ≠ s.chosen ∧ (uRowsPg mem).row s.rows i = ok (some sk)) := by
    intro i sk hR; rw [read i] at hR
    by_cases hE : i = s.chosen
    · subst hE; rw [ite_eq_left rfl, ite_eq_right nonempty] at hR
      exact Or.inl ⟨rfl, (Option.some.inj (Library.ok_inj hR)).symm⟩
    · rw [ite_eq_right hE] at hR; exact Or.inr ⟨hE, hR⟩
  have hRowNone : ∀ i, (uRowsPg mem).row next.rows i = ok none →
      i ≠ s.chosen ∧ (uRowsPg mem).row s.rows i = ok none := by
    intro i hN; rw [read i] at hN
    by_cases hE : i = s.chosen
    · subst hE; rw [ite_eq_left rfl, ite_eq_right nonempty] at hN; cases Library.ok_inj hN
    · rw [ite_eq_right hE] at hN; exact ⟨hE, hN⟩
  have hTagPres' : ∀ e ∈ tagged', e.1.val < n.val ∧ ∃ sk, (uRowsPg mem).row next.rows e.1 = ok (some sk) := by
    intro entry member
    have source : entry.1.val < n.val ∧ ∃ old0, (uRowsPg mem).row s.rows entry.1 = ok (some old0) := by
      simp only [tagged', List.mem_append, List.mem_cons] at member
      rcases member with eL | rfl | eR
      · exact st.body.tagPresent entry (by rw [split]; exact List.mem_append_left _ eL)
      · exact ⟨within, sock, selected⟩
      · exact st.body.tagPresent entry (by rw [split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ eR))
    obtain ⟨inside, old0, slot0⟩ := source
    refine ⟨inside, ?_⟩; rw [read entry.1]
    by_cases chosen : entry.1 = s.chosen
    · rw [ite_eq_left chosen, ite_eq_right nonempty]; exact ⟨_, rfl⟩
    · rw [ite_eq_right chosen]; exact ⟨old0, slot0⟩
  have hSlots : Udp.Host.udpSlotCount (uRowsPg mem) next.rows = (cfgWithLive c₀ q.live).slotCount := by
    rw [udpSlotCount_replace (uRowsPg mem) st.body.count hCnt' (fun i _ => by
      rw [read i]; by_cases hE : i = s.chosen
      · subst hE; simp only [↓reduceIte, ite_eq_right nonempty]; exact ⟨fun _ => ⟨sock, selected⟩, fun _ => ⟨_, rfl⟩⟩
      · simp [hE]), st.body.slots]
  have hPAEq : ∀ i, i ≠ s.chosen → pendingAtRow i tagged' = pendingAtRow i tagged := fun i hne => by
    simp [tagged', split, pendingAtRow, List.filterMap_append, Ne.symm hne]
  have hPAChosen : pendingAtRow s.chosen tagged' = marked :: pendingAtRow s.chosen later := by
    simp only [tagged', pendingAtRow, List.filterMap_append, List.filterMap_cons, ↓reduceIte]
    change pendingAtRow s.chosen earlier ++ marked :: pendingAtRow s.chosen later = _
    rw [noEarlier]; rfl
  have hPAChosenOld : pendingAtRow s.chosen tagged = packet :: pendingAtRow s.chosen later := by
    simp only [split, pendingAtRow, List.filterMap_append, List.filterMap_cons, ↓reduceIte]
    change pendingAtRow s.chosen earlier ++ packet :: pendingAtRow s.chosen later = _
    rw [noEarlier]; rfl
  have hBody' : RetainedUdpNormalBody mem (cfgWithLive c₀ after.live) next after.res
      (ups (projectUdpHistory (h ++ [.waiting token.val]))) n tagged' := by
    refine RetainedUdpNormalBody.with_ups (ups := ups (projectUdpHistory h)) (ups' := ups (projectUdpHistory (h ++ [.waiting token.val]))) ?_
      (fun _ => by rw [sameUp])
    refine {
       config := (by rw [hNextFields]; exact st.body.config),
       bootstrapMode := (by rw [hNextFields]; exact st.body.bootstrapMode),
       ephemeral := (by rw [hNextFields]; exact st.body.ephemeral),
       count := hCnt', slots := hSlots,
       ports := fun p => by
         rw [st.body.ports p]; constructor
         · rintro ⟨i, s0, hb, rfl⟩
           by_cases hE : i = s.chosen
           · subst hE
             have socketEq : s0 = sock := Option.some.inj (Library.ok_inj (hb.row.symm.trans selected))
             subst s0
             exact ⟨s.chosen, { sock with wait_v6 := .Resolving token },
               ⟨within, by rw [read s.chosen, ite_eq_left rfl, ite_eq_right nonempty], hb.bound⟩, rfl⟩
           · exact ⟨i, s0, ⟨hb.lt, by rw [read i, ite_eq_right hE]; exact hb.row, hb.bound⟩, rfl⟩
         · rintro ⟨i, sk, hb, rfl⟩
           rcases hRowOf i sk hb.row with ⟨rfl, rfl⟩ | ⟨_, hR⟩
           · exact ⟨s.chosen, sock, ⟨within, selected, hb.bound⟩, rfl⟩
           · exact ⟨i, sk, ⟨hb.lt, hR, hb.bound⟩, rfl⟩
       nodup := st.body.nodup,
       apart := fun i j si sj hi hj hRi hRj hp1 hp2 hne => by
         rcases hRowOf i si hRi with ⟨rfl, rfl⟩ | ⟨_, hRi0⟩
         · rcases hRowOf j sj hRj with ⟨hEq, _⟩ | ⟨_, hRj0⟩
           · exact absurd hEq.symm hne
           · exact st.body.apart s.chosen j sock sj hi hj selected hRj0 hp1 hp2 hne
         · rcases hRowOf j sj hRj with ⟨rfl, rfl⟩ | ⟨_, hRj0⟩
           · exact st.body.apart i s.chosen si sock hi hj hRi0 selected hp1 hp2 hne
           · exact st.body.apart i j si sj hi hj hRi0 hRj0 hp1 hp2 hne
       heldPorts := st.body.heldPorts,
       errs := by rw [hNextFields]; exact st.body.errs,
       sentBound := st.body.sentBound,
       perm := by
         have hP := flatMap_filterMap_perm_map (n := n) (tagged := tagged') (fun e he => (hTagPres' e he).1)
         rw [show tagged'.map Prod.snd = afterRes.pending from rfl, committed.2.1] at hP; exact hP
       far := st.body.far,
       boot := boot_replace st.body.boot rfl s.chosen sock { sock with wait_v6 := .Resolving token }
         selected (fun i => by rw [read i]; by_cases hE : i = s.chosen; simp [hE, nonempty]; simp [hE])
         rfl rfl rfl rfl,
       agrees := committed.2.1, queueMap := rfl,
       heads := by simpa only [nextHeads] using heads,
       emptyRow := fun i hi hN => by
         obtain ⟨hNe, hN0⟩ := hRowNone i hN
         rw [hPAEq i hNe]; exact st.body.emptyRow i hi hN0
       fifo := fun i new inside slot => by
         rcases hRowOf i new slot with ⟨rfl, rfl⟩ | ⟨hNe, hR0⟩
         · have orig := st.body.fifo s.chosen sock within selected
           obtain ⟨esT, metT, payT, hTxT⟩ := orig.tx
           refine ⟨orig.handle, RxQueue.socket orig.rx rfl rfl rfl rfl, esT, metT, payT,
             ⟨hTxT.view, hTxT.cap, ?_⟩⟩
           rw [hPAChosen]; have hS := hTxT.sends; rw [hPAChosenOld] at hS
           cases hS with
           | cons hHd hTl =>
             exact .cons
               { outbound := hHd.outbound
                 destination := hHd.destination
                 dst_port := hHd.dst_port
                 data := hHd.data
                 no_options := hHd.no_options
                 reported := hHd.reported
                 fits := hHd.fits
                 ended := hHd.ended
                 sameFamily := hHd.sameFamily
                 accepted := ⟨hHd.accepted.reported, hHd.accepted.accepted, hHd.accepted.origin⟩ } hTl
         · rw [hPAEq i hNe]; exact st.body.fifo i new inside hR0
       tailsReady := fun i p member => by rw [sameTail i] at member; exact st.body.tailsReady i p member
       tagPresent := hTagPres',
       emptyReady := fun i new inside slot empty => by
         rcases hRowOf i new slot with ⟨rfl, rfl⟩ | ⟨_, hR0⟩
         · exact (nonempty empty).elim
         · exact st.body.emptyReady i new inside hR0 empty }
  exact ⟨next, after, tagged', run, ⟨run', kept', hBody', st.slotSound.waiting committed⟩, rfl, RetainedUdpEvent.went_one ⟨rfl, committed⟩ trivial⟩

/-- Native `waiting_for_v6` + `deferred` after an IPv6 `prepare` on `RetainedUdpBundleState`. -/
theorem RetainedUdpBundleState.waiting_after_prepare {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l l₀ : List RetainedUdpEvent} {h h₀ : List UdpPullHistoryItem}
    {q q₀ : RunWithConfig} {tagged tagged₀ : List (Usize × Udp.Host.PendingSend)}
    {now : U64} {header : fictionet_core.layer.Header Rd}
    (st : RetainedUdpBundleState mem c₀ facts₀ n next l h q tagged)
    (before : RetainedUdpBundleState mem c₀ facts₀ n s l₀ h₀ q₀ tagged₀)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsPg mem))
    (run : (UdpLayer mem).prepare s now = ok (some header, next))
    {address : Std.Array U8 16#usize} (ipv6 : header.requested.destination = .V6 address) (token : U128) :
    ∃ marked deferred after tagged',
      (UdpLayer mem).waiting_for_v6 next token = ok marked ∧
      (UdpLayer mem).deferred marked now = ok deferred ∧
      RetainedUdpBundleState mem c₀ facts₀ n deferred (l ++ [.configured (.pull (.base (.notice (.waiting token.val))))])
        (h ++ [.waiting token.val, .deferred (callTime now)]) after tagged' ∧
      after.live = q.live ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) [.configured (.pull (.base (.notice (.waiting token.val))))] after ∧
      ∀ e ∈ [RetainedUdpEvent.configured (.pull (.base (.notice (.waiting token.val))))], e.Plain := by
  obtain ⟨_, _, prepared⟩ := before.prepare hM rows now
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (prepared.prepare.symm.trans run))
  obtain ⟨_, _, read, nonempty, head, family⟩ := st.prepared_ipv6_head (prepared.ready header rfl).2 ipv6
  obtain ⟨marked, after, tagged', waitRun, waiting, went⟩ := st.waiting rows read nonempty head family token
  obtain ⟨deferred, deferRun, finished, _⟩ := waiting.deferred rows now
  exact ⟨marked, deferred, after, tagged', waitRun, deferRun,
    by simpa only [List.append_assoc, List.singleton_append] using finished, went⟩

/-- Resolution waiting + deferral callback on `RetainedUdpBundleRel`
(matching `UdpBundlePack.waitingV6`). -/
theorem retainedUdpBundleRel_waiting_v6 {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsPg mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s₀ s : UdpState} {h₀ h : List UdpPullHistoryItem} {now : U64}
    {hd : fictionet_core.layer.Header Rd} (token : U128)
    (before : ∃ l, RetainedUdpBundleRel mem c₀ facts₀ n s₀ l h₀)
    (prepare : (UdpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s))
    (ipv6 : ∃ a, hd.requested.destination = .V6 a)
    (related : ∃ l, RetainedUdpBundleRel mem c₀ facts₀ n s l h) :
    ∃ marked deferred,
      (UdpTakes mem).LayerInst.waiting_for_v6 s token = ok marked ∧
      (UdpTakes mem).LayerInst.deferred marked now = ok deferred ∧
      ∃ l, RetainedUdpBundleRel mem c₀ facts₀ n deferred l
        (h ++ [.waiting token.val, .deferred (callTime now)]) := by
  obtain ⟨_, _, _, stBefore⟩ := before
  obtain ⟨_, _, _, stReady⟩ := related
  obtain ⟨_, family⟩ := ipv6
  obtain ⟨marked, deferred, after, tagged', waitRun, deferRun, kept, _⟩ :=
    stReady.waiting_after_prepare stBefore (UdpLayerRfc.Lawful.of_chain hM)
      (udpRowsOkOfLawful hRows) prepare family token
  exact ⟨marked, deferred, waitRun, deferRun, _, after, tagged', kept⟩

end RetainedV6Callbacks

#print axioms RetainedUdpBundleState.failed_v6
#print axioms retainedUdpBundleRel_failed_v6
#print axioms RetainedUdpBundleState.waiting_after_prepare
#print axioms retainedUdpBundleRel_waiting_v6

end StackGlue.Poll
