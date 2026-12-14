import UdpLayer.Inv.CallRel
import UdpLayer.Lemmas.Bridge
import UdpLayer.Lemmas.Sim.ResolutionFailure

/-! Apply a failure notice to the socket-indexed UDP call history. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls Udp.Host UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

private theorem pendingAtRow_map (i : Usize) (f : PendingSend → PendingSend)
    (tagged : List (Usize × PendingSend)) :
    pendingAtRow i (tagged.map (fun entry => (entry.1, f entry.2))) =
      (pendingAtRow i tagged).map f := by
  unfold pendingAtRow
  induction tagged with
  | nil => rfl
  | cons entry rest ih =>
    by_cases selected : entry.1 = i
    · simpa [selected] using congrArg (List.cons (f entry.2)) ih
    · simpa [selected] using ih

/-- The notice itself marks every matching head. The native scan runs
after this step and may move one debt into the report slot. -/
theorem ResolutionCallRel.mark_failure {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (now token : U64) :
    ∃ marked after tagged',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now token =
        Udp.queue_failed_v6 mem marked ∧
      ResolutionCallRel mem c facts n marked (l ++ [.notice (.failed token.val)])
        (h ++ [.failed token.val]) after tagged' := by
  let mark (packet : PendingSend) :=
    { packet with resolution := packet.resolution.recordFailure token.val }
  let tagged' := tagged.map fun entry => (entry.1, mark entry.2)
  let after := { q with pending := recordResolutionFailure token.val q.pending }
  obtain ⟨marked, read, count, run⟩ :=
    failed_resolution_effect mem rows s now token n related.sim.count
  have step := ResolutionStep.failed q.pending token.val
  have markedAgrees : after.agrees := step.keeps_requests.trans related.agrees
  have committed : ResolutionEvent.step (Message := Msg) facts q (.notice (.failed token.val)) after :=
    ⟨related.agrees, markedAgrees, rfl, step⟩
  have history := Rfc.Runs.snoc related.run committed
  have kept := extend_kept related.kept (es := [.notice (.failed token.val)])
    (xs := [.failed token.val]) ⟨after, history⟩ rfl rfl .nil .nil
  have sameUp : ups (h ++ [.failed token.val]) = ups h := by
    rw [ups_append]
    exact List.append_nil _
  have sim := mark_failed_rows_sim mem rows.law related.sim count read
  refine ⟨{ s with rows := marked }, after, tagged', run,
    ⟨history, kept, ?_, markedAgrees, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [sameUp]
    exact sim
  · simp only [tagged', after, List.map_map, Function.comp_def, recordResolutionFailure,
      ← related.queueMap, mark]
  · intro i sock inside slot nonempty
    change ∃ packet, (pendingAtRow i tagged').head? = some packet ∧
      HeadResolution sock.wait_v6 packet.resolution
    rw [show pendingAtRow i tagged' = (pendingAtRow i tagged).map mark from
      pendingAtRow_map i mark tagged, List.head?_map]
    exact related.heads.record_failure mem token rows.law read i sock inside slot nonempty
  · intro i sock inside slot
    rw [sameUp]
    change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row marked i = ok (some sock) at slot
    obtain ⟨old, _, access⟩ := rows.law.agree s.rows i
    rw [read i inside, access.row, bind_ok] at slot
    cases old with
    | none => cases Library.ok_inj slot
    | some value =>
      obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
      change Row _ _ c q.udp (ups h) i (markResolutionFailed token value)
        ((pendingAtRow i tagged').map PendingSend.requestAndSource)
      rw [pendingAtRow_map]
      change Row _ _ c q.udp (ups h) i (markResolutionFailed token value)
        ((recordResolutionFailure token.val (pendingAtRow i tagged)).map PendingSend.requestAndSource)
      rw [recordResolutionFailure_keeps_sends]
      have original := related.fifo i value inside access.row
      exact ⟨original.handle, RxQueue.socket original.rx rfl rfl rfl rfl, original.tx⟩
  · intro i packet member
    rw [pendingAtRow_map, ← List.map_drop, List.mem_map] at member
    obtain ⟨old, oldMember, rfl⟩ := member
    have ready := related.tailsReady i old oldMember
    simp only [mark, ready, SendResolution.recordFailure]
  · intro entry member
    obtain ⟨old, actual, rfl⟩ := List.mem_map.mp member
    obtain ⟨inside, socket, slot⟩ := related.tagPresent old actual
    refine ⟨inside, markResolutionFailed token socket, ?_⟩
    change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row marked old.1 = _
    rw [read old.1 inside, slot, bind_ok, Option.map_some]
  · intro i sock inside slot empty
    change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row marked i = ok (some sock) at slot
    obtain ⟨old, _, access⟩ := rows.law.agree s.rows i
    rw [read i inside, access.row, bind_ok] at slot
    cases old with
    | none => cases Library.ok_inj slot
    | some old =>
      obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
      simp only [markResolutionFailed, related.emptyReady i old inside access.row empty]

/-- The report scan consumes the first packet of the socket that actually
lost its head. The remaining queue starts with an unmarked packet. -/
theorem ResolutionCallRel.refill {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {n : Usize}
    {s next : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (room : q.udp.errors = [])
    (run : Udp.queue_failed_v6 mem s = ok next) :
    ∃ es after tagged',
      ResolutionCallRel mem c facts n next (l ++ es) h after tagged' ∧
      (es = [] ∨ es = [.refill]) := by
  cases queue_failed_resolution_effect mem s next n related.sim.count run with
  | unchanged =>
    exact ⟨[], q, tagged, by simpa only [List.append_nil] using related, Or.inl rfl⟩
  | @queued i sock popped inside read failed nonempty dropped =>
    obtain ⟨packet, head, status⟩ := related.heads i sock inside read nonempty
    rw [failed] at status
    obtain ⟨token, debt⟩ := status.failed_token
    obtain ⟨earlier, later, split, noEarlier, _⟩ := pendingAtRow_head_position head
    let tagged' := earlier ++ later
    let after : RunWithResolution :=
      { udp := { q.udp with
          host := { q.udp.host with sent := q.udp.host.sent + 1 }
          sending := (tagged'.map Prod.snd).map PendingSend.requestAndSource
          errors := [.addressUnreachable6] }
        pending := tagged'.map Prod.snd }
    have pending : q.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
      rw [← related.queueMap, split, List.map_append, List.map_cons]
    have step : ResolutionEvent.step (Message := Msg) facts q .refill after := by
      refine ⟨related.agrees, rfl, ?_⟩
      change QueueResolutionError q.udp q.pending after.udp after.pending
      rw [pending]
      have sends : q.udp.sending =
          (earlier.map Prod.snd ++ packet :: later.map Prod.snd).map PendingSend.requestAndSource := by
        rw [← related.agrees, pending]
      simpa only [after, tagged', List.map_append] using
        QueueResolutionError.queue q.udp packet (earlier.map Prod.snd) (later.map Prod.snd) token debt room sends
    have trace := Rfc.Runs.snoc related.run step
    have kept := extend_kept related.kept (es := [.refill]) (xs := []) ⟨after, trace⟩
      rfl rfl .nil .nil
    have sameHist : h ++ [] = h := List.append_nil _
    rw [sameHist] at kept
    have nextQueue (j : Usize) : pendingAtRow j tagged' =
        if j = i then (pendingAtRow j tagged).drop 1 else pendingAtRow j tagged := by
      by_cases selected : j = i
      · subst j
        simp only [tagged', split, pendingAtRow, List.filterMap_append, List.filterMap_cons, ↓reduceIte]
        change pendingAtRow i earlier ++ pendingAtRow i later =
          (pendingAtRow i earlier ++ packet :: pendingAtRow i later).drop 1
        rw [noEarlier]
        rfl
      · simp [tagged', split, pendingAtRow, List.filterMap_append, selected, Ne.symm selected]
    obtain ⟨g, canonical, rowView⟩ := related.row_witness mem
    obtain ⟨entries, met, pay, tx⟩ := (rowView.1 i sock inside read).tx
    cases entries with
    | nil =>
      have empty : sock.tx.len = 0#usize := UScalar.eq_of_val_eq tx.view.len
      exact (nonempty empty).elim
    | cons entry rest =>
      obtain ⟨slot, back, access⟩ := rows.law.agree s.rows i
      have same := Library.ok_inj (access.row.symm.trans read)
      subst slot
      obtain ⟨queue, pop, tail⟩ := pop_view
        mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst tx.view
      have refused := UdpLayerRfc.refuse_spec mem s i sock back access.row_mut queue pop
      obtain rfl := Library.ok_inj (dropped.symm.trans refused)
      obtain ⟨removed, remaining, first, readback, afterRows⟩ :=
        sim_tx_pop_from_rows mem rows related.sim rowView inside read access.row_mut tx.view tail
          s.turn s.chosen (some .AddressUnreachable6) i (q.udp.host.sent + 1)
          [.addressUnreachable6] rfl (by simp) (Or.inr (ne_unfit inside))
      have pendingHead : pendingAtRow i tagged = packet :: pendingAtRow i later := by
        rw [split]
        simp only [pendingAtRow, List.filterMap_append, List.filterMap_cons, ↓reduceIte]
        change pendingAtRow i earlier ++ packet :: pendingAtRow i later = _
        rw [noEarlier]
        rfl
      have firstPair : (removed.req, removed.rep) = packet.requestAndSource := by
        rw [canonical i, pendingHead, List.map_cons] at first
        exact (List.cons.inj first).1.symm
      have fifoTail : remaining = (pendingAtRow i later).map PendingSend.requestAndSource := by
        rw [canonical i, pendingHead, List.map_cons] at first
        exact (List.cons.inj first).2.symm
      have reordered : (removed.pre ++ removed.post).Perm after.udp.sending := by
        apply (List.perm_cons (removed.req, removed.rep)).1
        have actual := List.perm_middle (a := (removed.req, removed.rep))
          (l₁ := removed.pre) (l₂ := removed.post)
        have selected := List.perm_middle (a := packet.requestAndSource)
          (l₁ := (earlier.map Prod.snd).map PendingSend.requestAndSource)
          (l₂ := (later.map Prod.snd).map PendingSend.requestAndSource)
        rw [← readback.split] at actual
        rw [← firstPair] at selected
        have current : q.udp.sending =
            (earlier.map Prod.snd).map PendingSend.requestAndSource ++
              (removed.req, removed.rep) :: (later.map Prod.snd).map PendingSend.requestAndSource := by
          rw [← related.agrees, pending, List.map_append, List.map_cons, firstPair]
        rw [← current] at selected
        simpa only [after, tagged', List.map_append] using actual.symm.trans selected
      let newSocket : Socket M P := { sock with tx := queue, wait_v6 := .None }
      let written := rows.law.write s.rows i sock back access.row_mut newSocket
      have fifo (j : Usize) (new : Socket M P) (within : j.val < n.val)
          (slot : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some newSocket)) j = ok (some new)) :
          Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
            c after.udp (ups h) j new ((pendingAtRow j tagged').map PendingSend.requestAndSource) := by
        have queued := afterRows.1 j new within slot
        by_cases selected : j = i
        · subst j
          rw [nextQueue, ite_eq_left rfl, pendingHead]
          simpa only [↓reduceIte, fifoTail, List.drop_succ_cons, List.drop_zero] using
            row_congr (q' := after.udp) queued rfl rfl
        · have distinct : j.val ≠ i.val := fun eq => selected (UScalar.eq_of_val_eq eq)
          rw [nextQueue, ite_eq_right selected, ← canonical]
          simpa only [distinct, ↓reduceIte] using row_congr (q' := after.udp) queued rfl rfl
      refine ⟨[.refill], after, tagged',
        ⟨trace, kept, sim_sending_perm readback.sim reordered, rfl, rfl, ?_, fifo, ?_, ?_, ?_⟩, Or.inr rfl⟩
      · intro j new within slot nonempty
        by_cases selected : j = i
        · subst j
          have queued := fifo i new within slot
          change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some newSocket)) i = _ at slot
          rw [written.rows i, ite_eq_left rfl] at slot
          obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
          cases atHead : pendingAtRow i tagged' with
          | nil =>
            rw [atHead, List.map_nil] at queued
            obtain ⟨entries, _, _, tx⟩ := queued.tx
            cases tx.sends
            exact (nonempty (UScalar.eq_of_val_eq tx.view.len)).elim
          | cons fresh rest =>
            have queueEq : pendingAtRow i tagged' = (pendingAtRow i tagged).drop 1 := by
              rw [nextQueue, ite_eq_left rfl]
            have member : fresh ∈ (pendingAtRow i tagged).drop 1 := by
              rw [← queueEq, atHead]
              exact List.mem_cons_self
            have ready := related.tailsReady i fresh member
            change ∃ packet, (pendingAtRow i tagged').head? = some packet ∧
              HeadResolution newSocket.wait_v6 packet.resolution
            refine ⟨fresh, by rw [atHead]; rfl, ?_⟩
            rw [ready]
            exact HeadResolution.ready
        · change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some newSocket)) j = _ at slot
          rw [written.rows j, ite_eq_right selected] at slot
          change ∃ p, (pendingAtRow j tagged').head? = some p ∧ HeadResolution new.wait_v6 p.resolution
          rw [nextQueue, ite_eq_right selected]
          exact related.heads j new within slot nonempty
      · intro j p member
        rw [nextQueue] at member
        split at member
        · exact related.tailsReady j p (List.mem_of_mem_drop member)
        · exact related.tailsReady j p member
      · intro e member
        have original : e ∈ tagged := by
          rw [split]
          rcases List.mem_append.mp member with before | after
          · exact List.mem_append_left _ before
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ after)
        obtain ⟨within, old, slot⟩ := related.tagPresent e original
        refine ⟨within, ?_⟩
        change ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some newSocket)) e.1 = ok (some sock)
        rw [written.rows e.1]
        by_cases selected : e.1 = i
        · rw [ite_eq_left selected]
          exact ⟨_, rfl⟩
        · rw [ite_eq_right selected]
          exact ⟨old, slot⟩
      · intro j socket inside slot empty
        change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some newSocket)) j = _ at slot
        rw [written.rows j] at slot
        by_cases selected : j = i
        · rw [ite_eq_left selected] at slot
          obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
          rfl
        · rw [ite_eq_right selected] at slot
          exact related.emptyReady j socket inside slot empty

/-- Apply the failure callback, taking a report debt only when the
existing send-result slot is free. -/
theorem ResolutionCallRel.failed {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (now token : U64) :
    ∃ next after tagged' es,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now token = ok next ∧
      ResolutionCallRel mem c facts n next
        (l ++ ResolutionEvent.notice (.failed token.val) :: es) (h ++ [.failed token.val]) after tagged' ∧
      (es = [] ∨ es = [.refill]) := by
  obtain ⟨marked, afterMark, tags, run, mark⟩ := related.mark_failure rows now token
  cases slot : marked.send_error with
  | some reason =>
    have scanned : Udp.queue_failed_v6 mem marked = ok marked := by
      simp [Udp.queue_failed_v6, slot, core.option.Option.is_some]
    exact ⟨marked, afterMark, tags, [], run.trans scanned, mark, Or.inl rfl⟩
  | none =>
    have empty : afterMark.udp.errors = [] := by rw [mark.sim.errs, slot]
    obtain ⟨next, scan⟩ := queue_failed_resolution_returns mem rows mark.sim
    obtain ⟨es, after, remaining, result, events⟩ := mark.refill rows empty scan
    refine ⟨next, after, remaining, es, run.trans scan, ?_, events⟩
    simpa only [List.append_assoc, List.singleton_append] using result

#print axioms ResolutionCallRel.mark_failure
#print axioms ResolutionCallRel.refill
#print axioms ResolutionCallRel.failed

end UdpLayerTop
