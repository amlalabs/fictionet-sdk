import UdpLayer.Top.Join.ReportPullResolution
import StackProofs.Top.Glue.PollEntryUdpSizeNative

/-! # The UDP state at changing sizes, and its steps

`UdpSizeStateRel` ties the native state to a run of `udpSizeForm` and the boundary history. New
sizes and the delivery of IP's refusal keep it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section SizeRelation

variable {UM U P Rows Addr : Type}

local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- The native state `s` is the end of the run `l`, whose boundary history is `h`, at the sizes in
force after `l`. -/
structure UdpSizeStateRel (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (s : UdpState)
    (l : List UdpSizeEvent) (h : List UdpPullHistoryItem)
    (q : RunWithSizes) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  run : Rfc.Runs (udpSizeInit facts₀) (UdpSizeEvent.step facts₀) l q
  kept : Kept (udpSizeForm facts₀) udpPullReading l h
  body : UdpSizeNormalBody mem (cfgWithSizes c₀ q.appliedSizes) s q.res (ups (projectUdpHistory h)) n tagged

theorem UdpSizeStateRel.count_eq {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpSizeEvent} {h : List UdpPullHistoryItem}
    {q : RunWithSizes} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rel : UdpSizeStateRel mem c₀ facts₀ n s l h q tagged) :
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n :=
  rel.body.sim.count

/-- Shared head-pop update for `UdpSizeNormalBody` (used by `queue_failed_v6`). -/
private theorem UdpSizeNormalBody.pop_at_row {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s uRef : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n i : Usize}
    {sock : Socket U P} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (b : UdpSizeNormalBody mem c s q ups n tagged)
    (inside : i.val < n.val)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock))
    (hne : sock.tx.len ≠ 0#usize)
    (href : Udp.refuse mem s i = ok uRef)
    (se' : Option Nr) (sea' : Usize) (sent' : Nat) (errs' : List StackBoundary.SendRefusal)
    (herrs' : errs' = match se' with | none => [] | some f => [ipSendRefusalOf f])
    (hbound' : errs'.length ≤ sent') :
    ∃ earlier packet later m, ∃ pay : Slice U8,
      tagged = earlier ++ (i, packet) :: later ∧
      pendingAtRow i earlier = [] ∧
      HeadResolution sock.wait_v6 packet.resolution ∧
      Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok (some m) ∧
      SendOf c pay.val m packet.taken ∧
      m.offset.val + m.len.val ≤ pay.length ∧
      let tagged' := earlier ++ later
      let q' : Udp.Host.RunWithResolution :=
        { udp := { q.udp with
            host := { q.udp.host with sent := sent' }
            sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken
            errors := errs' }
          pending := tagged'.map Prod.snd }
      UdpSizeNormalBody mem c { uRef with send_error := se', send_error_at := sea' } q' ups n tagged' := by
  obtain ⟨packet, head, status⟩ := b.heads i sock inside hrow hne
  obtain ⟨earlier, later, split, noEarlier, _⟩ := pendingAtRow_head_position head
  obtain ⟨g, canonical, rowView⟩ := b.row_witness
  obtain ⟨entries, met, pay, tx⟩ := (rowView.1 i sock inside hrow).tx
  cases entries with
  | nil => exact (hne (UScalar.eq_of_val_eq tx.view.len)).elim
  | cons m rest =>
    obtain ⟨slot, back, access⟩ := rows.law.agree s.rows i
    have hslot := Library.ok_inj (access.row.symm.trans hrow); subst slot
    have hfront := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst tx.view
    have hfitBuf : m.offset.val + m.len.val ≤ pay.length :=
      UdpRing.layout_bounds tx.view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
    obtain ⟨queue, pop, tail⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst tx.view
    have refused := refuse_spec mem s i sock back access.row_mut queue pop
    obtain rfl := Library.ok_inj (href.symm.trans refused)
    obtain ⟨removed, remaining, first, readback, afterRows⟩ :=
      sim_tx_pop_from_rows mem rows b.sim rowView inside hrow access.row_mut tx.view tail
        s.turn s.chosen se' sea' sent' errs' herrs' hbound'
    have pendingHead : pendingAtRow i tagged = packet :: pendingAtRow i later := by
      rw [split]; simp only [pendingAtRow, List.filterMap_append, List.filterMap_cons, ↓reduceIte]
      change pendingAtRow i earlier ++ packet :: pendingAtRow i later = _
      rw [noEarlier]; rfl
    have firstSend : (⟨removed.req, removed.rep, removed.ended⟩ : Udp.Host.Taken) = packet.taken := by
      rw [canonical i, pendingHead, List.map_cons] at first; exact (List.cons.inj first).1.symm
    have fifoTail : remaining = (pendingAtRow i later).map Udp.Host.PendingSend.taken := by
      rw [canonical i, pendingHead, List.map_cons] at first; exact (List.cons.inj first).2.symm
    let tagged' := earlier ++ later
    let q' : Udp.Host.RunWithResolution :=
      { udp := { q.udp with
          host := { q.udp.host with sent := sent' }
          sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken
          errors := errs' }
        pending := tagged'.map Prod.snd }
    have reordered : (removed.pre ++ removed.post).Perm q'.udp.sending := by
      apply (List.perm_cons (⟨removed.req, removed.rep, removed.ended⟩ : Udp.Host.Taken)).1
      have actual := List.perm_middle (a := (⟨removed.req, removed.rep, removed.ended⟩ : Udp.Host.Taken)) (l₁ := removed.pre) (l₂ := removed.post)
      have selected := List.perm_middle (a := packet.taken)
        (l₁ := (earlier.map Prod.snd).map Udp.Host.PendingSend.taken)
        (l₂ := (later.map Prod.snd).map Udp.Host.PendingSend.taken)
      rw [← readback.split] at actual; rw [← firstSend] at selected
      have current : q.udp.sending =
          (earlier.map Prod.snd).map Udp.Host.PendingSend.taken ++
            (⟨removed.req, removed.rep, removed.ended⟩ : Udp.Host.Taken) :: (later.map Prod.snd).map Udp.Host.PendingSend.taken := by
        rw [← b.agrees, ← b.queueMap, split, List.map_append, List.map_cons,
            List.map_append, List.map_cons, firstSend]
      rw [← current] at selected
      simpa only [q', tagged', List.map_append] using actual.symm.trans selected
    let newSock : Socket U P := { sock with tx := queue, wait_v6 := .None }
    have written := rows.law.write s.rows i sock back access.row_mut newSock
    have queues (j : Usize) := pendingAtRow_drop_head (j := j) split noEarlier
    have hfifo : ∀ j new, j.val < n.val →
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some newSock)) j = ok (some new) →
        Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          c q'.udp ups j new ((pendingAtRow j tagged').map Udp.Host.PendingSend.taken) := by
      intro j new hj hslot'
      have queued := afterRows.1 j new hj hslot'
      by_cases selected : j = i
      · subst j; rw [queues, ite_eq_left rfl, pendingHead]
        simpa only [↓reduceIte, fifoTail, List.drop_succ_cons, List.drop_zero] using
          row_congr (q' := q'.udp) queued rfl rfl
      · have distinct : j.val ≠ i.val := fun eq => selected (UScalar.eq_of_val_eq eq)
        rw [queues, ite_eq_right selected, ← canonical]
        simpa only [distinct, ↓reduceIte] using row_congr (q' := q'.udp) queued rfl rfl
    refine ⟨earlier, packet, later, m, pay, split, noEarlier, status, hfront,
      by rw [← firstSend]; exact readback.send, hfitBuf, ?_⟩
    refine ⟨sim_sending_perm readback.sim reordered, rfl, rfl, ?_, hfifo, ?_, ?_, ?_⟩
    · intro j new hj hslot' hne'
      change ∃ entry, (pendingAtRow j tagged').head? = some entry ∧
        HeadResolution new.wait_v6 entry.resolution
      by_cases selected : j = i
      · subst j
        have queued := hfifo i new hj hslot'
        rw [written.rows i, ite_eq_left rfl] at hslot'
        obtain rfl := (Option.some.inj (Library.ok_inj hslot')).symm
        cases atHead : pendingAtRow i tagged' with
        | nil =>
          rw [atHead, List.map_nil] at queued; obtain ⟨_, _, _, tx'⟩ := queued.tx
          cases tx'.sends; exact (hne' (UScalar.eq_of_val_eq tx'.view.len)).elim
        | cons fresh rest' =>
          have mem' : fresh ∈ (pendingAtRow i tagged).drop 1 := by
            rw [← (queues i).trans (ite_eq_left rfl), atHead]; exact List.mem_cons_self
          exact ⟨fresh, rfl, by rw [b.tailsReady i fresh mem']; exact HeadResolution.ready⟩
      · rw [written.rows j, ite_eq_right selected] at hslot'
        rw [queues, ite_eq_right selected]
        exact b.heads j new hj hslot' hne'
    · intro j p hp; rw [queues] at hp; split at hp
      · exact b.tailsReady j p (List.mem_of_mem_drop hp)
      · exact b.tailsReady j p hp
    · intro entry he
      have orig : entry ∈ tagged := by
        rw [split]; rcases List.mem_append.mp he with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      obtain ⟨within, old, hro⟩ := b.tagPresent entry orig
      refine ⟨within, ?_⟩; rw [written.rows entry.1]
      by_cases selected : entry.1 = i
      · rw [ite_eq_left selected]; exact ⟨_, rfl⟩
      · rw [ite_eq_right selected]; exact ⟨old, hro⟩
    · intro j new hj hslot' hempty
      rw [written.rows j] at hslot'
      by_cases selected : j = i
      · rw [ite_eq_left selected] at hslot'
        obtain rfl := (Option.some.inj (Library.ok_inj hslot')).symm; rfl
      · rw [ite_eq_right selected] at hslot'
        exact b.emptyReady j new hj hslot' hempty

private theorem kept_append_size_events {facts₀ : Udp.Host.Facts}
    {l events : List UdpSizeEvent} {h step : List UdpPullHistoryItem}
    (before : Kept (udpSizeForm facts₀) udpPullReading l h)
    (allowed : (udpSizeForm facts₀).Allowed (l ++ events))
    (below : events.flatMap (udpSizeForm facts₀).below = tookBelow udpPullReading h step)
    (above : events.flatMap (udpSizeForm facts₀).above = tookAbove udpPullReading h step)
    (up : List.Forall₂ udpPullReading.up (ups step) ((udpSizeForm facts₀).madeUp events))
    (down : List.Forall₂ udpPullReading.down (downs step) ((udpSizeForm facts₀).madeDown events)) :
    Kept (udpSizeForm facts₀) udpPullReading (l ++ events) (h ++ step) := by
  refine ⟨allowed, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, before.below, below]
    simpa only [List.nil_append] using (tookBelow_append (rd := udpPullReading) [] h step).symm
  · rw [List.flatMap_append, before.above, above]
    simpa only [List.nil_append] using (tookAbove_append (rd := udpPullReading) [] h step).symm
  · rw [Rfc.madeUp, List.flatMap_append, ups_append]; exact forall₂_append before.up up
  · rw [Rfc.madeDown, List.flatMap_append, downs_append]; exact forall₂_append before.down down

/-- Upgrade any pre-sync `UdpReportPullRel` to `UdpSizeStateRel` with
`appliedSizes = none`, preserving `ReportSlotSound`. -/
theorem UdpSizeStateRel.of_udpReportPullRel
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpPullEvent} {h : List UdpPullHistoryItem}
    (rel : UdpReportPullRel mem c₀ facts₀ n s l h) :
    ∃ q tagged,
      UdpSizeStateRel mem c₀ facts₀ n s (l.map UdpSizeEvent.pull) h
        { res := q, appliedSizes := none } tagged ∧
      q.ReportSlotSound := by
  obtain ⟨kept, q, tagged, rcr, slotSound⟩ := rel
  obtain ⟨liftedRun, liftedKept⟩ := udpSizeForm_lift_pull rcr.run kept
  exact ⟨q, tagged,
    ⟨liftedRun, liftedKept, rcr.sim, rcr.agrees, rcr.queueMap, rcr.heads, rcr.fifo,
      rcr.tailsReady, rcr.tagPresent, rcr.emptyReady⟩,
    slotSound⟩

/-- Helper: running `queue_failed_v6` on a `UdpSizeNormalBody` with `send_error = none`
and `q.res.udp.errors = []` emits at most one `.pull (.base .refill)` event. -/
private theorem queue_failed_v6_step {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s s' : UdpState}
    {l : List UdpSizeEvent} {h : List UdpPullHistoryItem}
    {q : RunWithSizes} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hRun : Rfc.Runs (udpSizeInit facts₀) (UdpSizeEvent.step facts₀) l q)
    (hKept : Kept (udpSizeForm facts₀) udpPullReading l h)
    (hNoErr : s.send_error = none)
    (b : UdpSizeNormalBody mem (cfgWithSizes c₀ q.appliedSizes) s q.res (ups (projectUdpHistory h)) n tagged)
    (run : Udp.queue_failed_v6 mem s = ok s') :
    ∃ es q' tagged',
      (es = [] ∨ es = [.pull (.base .refill)]) ∧
      q'.appliedSizes = q.appliedSizes ∧
      ((s' = s ∧ q'.res.pending.length = q.res.pending.length ∧ q'.res.udp.errors = []) ∨
        (q'.res.pending.length + 1 = q.res.pending.length ∧ q'.res.udp.errors = [.addressUnreachable6])) ∧
      UdpSizeStateRel mem c₀ facts₀ n s' (l ++ es) h q' tagged' ∧
      (s'.send_error = none → q'.res.ReportSlotSound) := by
  have hrb := queue_failed_resolution_readback mem s s' n b.sim.count run
  have hErrsNil : q.res.udp.errors = [] := by rw [b.sim.errs, hNoErr]
  cases hrb.1 with
  | unchanged =>
    refine ⟨[], q, tagged, Or.inl rfl, rfl, Or.inl ⟨rfl, rfl, hErrsNil⟩, ?_, fun h0 _ => b.no_debt (hrb.2 h0)⟩
    simpa only [List.append_nil] using UdpSizeStateRel.mk hRun hKept b
  | @queued i sock popped inside hrow hfail hne href =>
    obtain ⟨earlier, packet, later, _, _, split, noEarlier, status, _, _, _, body'⟩ :=
      b.pop_at_row rows inside hrow hne href (some .AddressUnreachable6) i
        (q.res.udp.host.sent + 1) [.addressUnreachable6] rfl (by simp)
    rw [hfail] at status
    obtain ⟨token, hdebt⟩ := status.failed_token
    let tagged' := earlier ++ later
    let qRes' : Udp.Host.RunWithResolution :=
      { udp := { q.res.udp with
          host := { q.res.udp.host with sent := q.res.udp.host.sent + 1 }
          sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken
          errors := [.addressUnreachable6] }
        pending := tagged'.map Prod.snd }
    let q' : RunWithSizes := { res := qRes', appliedSizes := q.appliedSizes }
    have hpend : q.res.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
      rw [← b.queueMap, split, List.map_append, List.map_cons]
    have hLen : q'.res.pending.length + 1 = q.res.pending.length := by
      rw [hpend]; simp [q', qRes', tagged']; omega
    have hstep : Udp.Host.ResolutionEvent.step (Message := Msg)
        (effectiveFacts facts₀ q.appliedSizes) q.res .refill qRes' := by
      refine ⟨b.agrees, rfl, ?_⟩
      change Udp.Host.QueueResolutionError q.res.udp q.res.pending qRes'.udp qRes'.pending
      rw [hpend]
      have hsends : q.res.udp.sending =
          (earlier.map Prod.snd ++ packet :: later.map Prod.snd).map Udp.Host.PendingSend.taken := by
        rw [← b.agrees, hpend]
      simpa only [qRes', tagged', List.map_append] using
        Udp.Host.QueueResolutionError.queue q.res.udp packet (earlier.map Prod.snd)
          (later.map Prod.snd) token hdebt hErrsNil hsends
    have hRun' := Rfc.Runs.snoc hRun (show UdpSizeEvent.step facts₀ q (.pull (.base .refill)) q' from ⟨rfl, hstep⟩)
    have hKept' : Kept (udpSizeForm facts₀) udpPullReading (l ++ [.pull (.base .refill)]) h := by
      simpa only [List.append_nil] using
        kept_append_size_events (step := []) hKept ⟨_, hRun'⟩ rfl rfl .nil .nil
    refine ⟨[.pull (.base .refill)], q', tagged', Or.inr rfl, rfl, Or.inr ⟨hLen, rfl⟩,
      ⟨hRun', hKept', body'⟩, fun h0 => by cases h0⟩

/-- New sizes, whatever is queued and whatever refusal is owed: one `.setSizes` event, and nothing
crosses UDP's boundary. A datagram that no longer fits waits for its socket's turn. -/
theorem UdpSizeStateRel.set_sizes_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpSizeEvent} {h : List UdpPullHistoryItem}
    {q : RunWithSizes} {tagged : List (Usize × Udp.Host.PendingSend)} (z4 z6 : Usize)
    (rel : UdpSizeStateRel mem c₀ facts₀ n s l h q tagged) :
    UdpSizeStateRel mem c₀ facts₀ n { s with size4_max := z4, size6_max := z6 }
      (l ++ [.setSizes z4 z6]) h { q with appliedSizes := some (z4, z6) } tagged := by
  obtain ⟨run, kept⟩ := udpSizeForm_setSizes_step z4 z6 rel.run rel.kept
  have sized : cfgWithSizes c₀ (some (z4, z6)) = { cfgWithSizes c₀ q.appliedSizes with z4 := z4, z6 := z6 } := by
    cases q.appliedSizes <;> rfl
  exact ⟨run, kept, by rw [sized]; exact rel.body.with_sizes z4 z6⟩

/-- Exact `Udp.pull` step with pending IP SEND refusal
`s.send_error = some reason`: emits
`FromUdp.IpResult (some s.send_error_at) (.Refused reason)` matched with
`.deliverError` (+ optional `.refill`) under `effectiveFacts`,
strictly decreasing `2 * pending.length + errors.length`. -/
theorem UdpSizeStateRel.pull_ip_refusal_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List UdpSizeEvent} {h : List UdpPullHistoryItem}
    {q : RunWithSizes} {tagged : List (Usize × Udp.Host.PendingSend)}
    {now : U64} {p : layer.Pulled Ab} {reason : Nr}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (rel : UdpSizeStateRel mem c₀ facts₀ n s l h q tagged)
    (hErr : s.send_error = some reason)
    (run : (UdpTakes mem).pull s now = ok (p, s')) :
    p = .Up (.IpResult (some s.send_error_at) (.Refused reason)) ∧
    ∃ es q' tagged',
      UdpSizeStateRel mem c₀ facts₀ n s' (l ++ es)
        (h ++ [.above (.call (.inr ())), .up (.answer (.inr p))]) q' tagged' ∧
      q'.appliedSizes = q.appliedSizes ∧
      2 * q'.res.pending.length + q'.res.udp.errors.length <
        2 * q.res.pending.length + q.res.udp.errors.length ∧
      (s'.send_error = none → q'.res.ReportSlotSound) := by
  have body := rel.body
  let report : Ab := .IpResult (some s.send_error_at) (.Refused reason)
  have hEff := pull_ip_refusal_effect mem s now hErr
  rw [hEff] at run
  obtain ⟨uPost, hqf, hok⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
  obtain ⟨delivered, simCleared⟩ := deliver_pending_ip_refusal_sim mem body.sim hErr
  let c := cfgWithSizes c₀ q.appliedSizes
  let cleared : Udp.Host.RunWithResolution :=
    { q.res with udp := { q.res.udp with host := { q.res.udp.host with sent := q.res.udp.host.sent - 1 }, errors := [] } }
  let qMid : RunWithSizes := { res := cleared, appliedSizes := q.appliedSizes }
  let evDel : Udp.Host.ResolutionEvent Msg := .ordinary (.deliverError (ipSendRefusalOf reason))
  let evs1 : List UdpSizeEvent := [.pull (.reportPull none), .pull (.base evDel)]
  let h' : List UdpPullHistoryItem :=
    h ++ [.above (.call (.inr ())), .up (.answer (.inr (.Up report)))]
  have hStepRes : Udp.Host.ResolutionEvent.step (Message := Msg)
      (effectiveFacts facts₀ q.appliedSizes) q.res evDel cleared :=
    ⟨body.agrees, body.agrees, trivial, delivered, rfl⟩
  have hRun1 : Rfc.Runs (udpSizeInit facts₀) (UdpSizeEvent.step facts₀) (l ++ evs1) qMid := by
    simpa only [evs1, List.append_assoc, List.singleton_append] using
      Rfc.Runs.snoc (Rfc.Runs.snoc rel.run (show UdpSizeEvent.step facts₀ q (.pull (.reportPull none)) q from rfl))
        (show UdpSizeEvent.step facts₀ q (.pull (.base evDel)) qMid from ⟨rfl, hStepRes⟩)
  have hRead : udpPullReading.up (.answer (.inr (.Up report)))
      (.inl (.result (.sendError (.passedUp (ipSendRefusalOf reason))))) := by
    cases reason <;> rfl
  have hKept1 : Kept (udpSizeForm facts₀) udpPullReading (l ++ evs1) h' :=
    kept_append_size_events rel.kept ⟨_, hRun1⟩ rfl rfl (.cons hRead .nil) .nil
  have hUpsEq : ups (projectUdpHistory h') = ups (projectUdpHistory h) ++ [.record report] := by
    simp only [h', projectUdpHistory_append, projectUdpHistory_pull_call, ups_append]; rfl
  have bodyCleared : UdpSizeNormalBody mem c { s with send_error := none } cleared
      (ups (projectUdpHistory h')) n tagged := by
    refine ⟨by rw [hUpsEq]; exact simCleared, body.agrees, body.queueMap, body.heads,
      fun i sock hi hr => row_congr (body.fifo i sock hi hr) rfl (by rw [hUpsEq, handlePort_append]),
      body.tailsReady, body.tagPresent, body.emptyReady⟩
  obtain ⟨es2, qFinal, taggedFinal, _, hSzEq, hDelta, relFinal, hSlotFinal⟩ :=
    queue_failed_v6_step rows hRun1 hKept1 rfl bodyCleared hqf
  have hErrsOld : q.res.udp.errors = [ipSendRefusalOf reason] := by rw [body.sim.errs, hErr]
  have hRank : 2 * qFinal.res.pending.length + qFinal.res.udp.errors.length <
      2 * q.res.pending.length + q.res.udp.errors.length := by
    rcases hDelta with ⟨_, hLenEq, hErr0⟩ | ⟨hLenSucc, hErr1⟩
    · rw [hErr0, hErrsOld, hLenEq]; change 2 * q.res.pending.length + 0 < 2 * q.res.pending.length + 1; omega
    · rw [hErr1, hErrsOld]; change 2 * qFinal.res.pending.length + 1 < 2 * q.res.pending.length + 1
      change qFinal.res.pending.length + 1 = q.res.pending.length at hLenSucc; omega
  exact ⟨rfl, evs1 ++ es2, qFinal, taggedFinal, by simpa only [List.append_assoc] using relFinal,
    hSzEq, hRank, hSlotFinal⟩

end SizeRelation


#print axioms UdpSizeStateRel.count_eq
#print axioms UdpSizeStateRel.of_udpReportPullRel
#print axioms UdpSizeStateRel.set_sizes_step
#print axioms UdpSizeStateRel.pull_ip_refusal_step

end StackGlue.Poll
