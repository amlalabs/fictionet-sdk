import StackProofs.Top.Glue.PollEntryUdpSizeNative

/-! # Internal `UNFIT`-tracking dynamic-sizes UDP relation and step laws

Tracks the staged `UNFIT` refusal slot between `Udp.set_sizes` (`drop_unfit`)
and `set_sizes_loop1` (`Udp.pull`), exposing `UdpSizeStateRel` and exact step
theorems for `PollEntryUdpSizeReplay.lean`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section InternalUnfitRelation

variable {UM U P Rows Addr : Type}

local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- A queued datagram already popped from row `rowIdx` by `drop_unfit` and held
in the `send_error_at = UNFIT` slot until the next `Udp.pull` delivers
`FromUdp.Sent (.Refused .DoesNotFit)`. -/
structure StagedUnfit (c : Cfg) (q : Udp.Host.RunWithResolution)
    (tagged : List (Usize × Udp.Host.PendingSend)) where
  rowIdx : Usize
  packet : Udp.Host.PendingSend
  pre : List (Usize × Udp.Host.PendingSend)
  post : List (Usize × Udp.Host.PendingSend)
  tagged_eq : tagged = pre ++ (rowIdx, packet) :: post
  noEarlier : pendingAtRow rowIdx pre = []
  not_failed : packet.resolution.isFailed = false
  unfit : ¬ Udp.Host.SendFits
    (sendFactsOf c q.udp.host.ports q.udp.host.bootstrap packet.request) packet.request
  refusal : Nr

/-- The popped `RunWithResolution` obtained by removing `st.packet` from `q`. -/
def StagedUnfit.poppedRun {c : Cfg} {q : Udp.Host.RunWithResolution}
    {tagged : List (Usize × Udp.Host.PendingSend)} (st : StagedUnfit c q tagged) :
    Udp.Host.RunWithResolution :=
  { udp := { q.udp with sending := ((st.pre ++ st.post).map Prod.snd).map Udp.Host.PendingSend.requestAndSource }
    pending := (st.pre ++ st.post).map Prod.snd }


/-- Two-mode internal tracking of the `UNFIT` slot across `Udp.set_sizes` and
`set_sizes_loop1`. -/
inductive UdpSizeMode (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (s : UdpState) (q : Udp.Host.RunWithResolution)
    (ups : List Up') (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  | normal
      (notUnfit : s.send_error = none ∨ s.send_error_at ≠ UNFIT)
      (body : UdpSizeNormalBody mem c s q ups n tagged)
  | unfit (st : StagedUnfit c q tagged)
      (err : s.send_error = some st.refusal)
      (atUnfit : s.send_error_at = UNFIT)
      (noIpErr : q.udp.errors = [])
      (agrees : q.agrees)
      (queueMap : tagged.map Prod.snd = q.pending)
      (body : UdpSizeNormalBody mem c { s with send_error := none } st.poppedRun ups n (st.pre ++ st.post))

/-- Full dynamic-sizes UDP relation tracking `UNFIT` internally while preserving
all pre-sync history under its effective facts. -/
structure UdpSizeStateRel (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (s : UdpState)
    (l : List UdpSizeEvent) (h : List UdpPullHistoryItem)
    (q : RunWithSizes) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  run : Rfc.Runs (udpSizeInit facts₀) (UdpSizeEvent.step facts₀) l q
  kept : Kept (udpSizeForm facts₀) udpPullReading l h
  mode : UdpSizeMode mem (cfgWithSizes c₀ q.appliedSizes) s q.res (ups (projectUdpHistory h)) n tagged

theorem UdpSizeStateRel.count_eq {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpSizeEvent} {h : List UdpPullHistoryItem}
    {q : RunWithSizes} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rel : UdpSizeStateRel mem c₀ facts₀ n s l h q tagged) :
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n := by
  cases rel.mode with
  | normal _ body => exact body.sim.count
  | unfit _ _ _ _ _ _ body => exact body.sim.count


/-- Shared head-pop update for `UdpSizeNormalBody` (used by both `drop_unfit`
and `queue_failed_v6`). -/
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
    (hbound' : errs'.length ≤ sent') (hsea' : se' = none ∨ sea' ≠ UNFIT) :
    ∃ earlier packet later m, ∃ pay : Slice U8,
      tagged = earlier ++ (i, packet) :: later ∧
      pendingAtRow i earlier = [] ∧
      HeadResolution sock.wait_v6 packet.resolution ∧
      Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok (some m) ∧
      SendOf c pay.val m packet.requestAndSource ∧
      m.offset.val + m.len.val ≤ pay.length ∧
      let tagged' := earlier ++ later
      let q' : Udp.Host.RunWithResolution :=
        { udp := { q.udp with
            host := { q.udp.host with sent := sent' }
            sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.requestAndSource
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
        s.turn s.chosen se' sea' sent' errs' herrs' hbound' hsea'
    have pendingHead : pendingAtRow i tagged = packet :: pendingAtRow i later := by
      rw [split]; simp only [pendingAtRow, List.filterMap_append, List.filterMap_cons, ↓reduceIte]
      change pendingAtRow i earlier ++ packet :: pendingAtRow i later = _
      rw [noEarlier]; rfl
    have firstPair : (removed.req, removed.rep) = packet.requestAndSource := by
      rw [canonical i, pendingHead, List.map_cons] at first; exact (List.cons.inj first).1.symm
    have fifoTail : remaining = (pendingAtRow i later).map Udp.Host.PendingSend.requestAndSource := by
      rw [canonical i, pendingHead, List.map_cons] at first; exact (List.cons.inj first).2.symm
    let tagged' := earlier ++ later
    let q' : Udp.Host.RunWithResolution :=
      { udp := { q.udp with
          host := { q.udp.host with sent := sent' }
          sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.requestAndSource
          errors := errs' }
        pending := tagged'.map Prod.snd }
    have reordered : (removed.pre ++ removed.post).Perm q'.udp.sending := by
      apply (List.perm_cons (removed.req, removed.rep)).1
      have actual := List.perm_middle (a := (removed.req, removed.rep)) (l₁ := removed.pre) (l₂ := removed.post)
      have selected := List.perm_middle (a := packet.requestAndSource)
        (l₁ := (earlier.map Prod.snd).map Udp.Host.PendingSend.requestAndSource)
        (l₂ := (later.map Prod.snd).map Udp.Host.PendingSend.requestAndSource)
      rw [← readback.split] at actual; rw [← firstPair] at selected
      have current : q.udp.sending =
          (earlier.map Prod.snd).map Udp.Host.PendingSend.requestAndSource ++
            (removed.req, removed.rep) :: (later.map Prod.snd).map Udp.Host.PendingSend.requestAndSource := by
        rw [← b.agrees, ← b.queueMap, split, List.map_append, List.map_cons,
            List.map_append, List.map_cons, firstPair]
      rw [← current] at selected
      simpa only [q', tagged', List.map_append] using actual.symm.trans selected
    let newSock : Socket U P := { sock with tx := queue, wait_v6 := .None }
    have written := rows.law.write s.rows i sock back access.row_mut newSock
    have queues (j : Usize) := pendingAtRow_drop_head (j := j) split noEarlier
    have hfifo : ∀ j new, j.val < n.val →
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some newSock)) j = ok (some new) →
        Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          c q'.udp ups j new ((pendingAtRow j tagged').map Udp.Host.PendingSend.requestAndSource) := by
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
      by rw [← firstPair]; exact readback.send, hfitBuf, ?_⟩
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

private theorem notFits_of_unfit {c : Cfg} {pay : Slice U8} {m : Meta}
    {q : Udp.Host.Run} {p : Udp.Host.SendRequest × Option Udp.Host.Address}
    (hs : SendOf c pay.val m p) (hbuf : m.offset.val + m.len.val ≤ pay.length)
    (hunfit : fits_family m.remote m.len c.z4 c.z6 = ok false) :
    ¬ Udp.Host.SendFits (sendFactsOf c q.host.ports q.host.bootstrap p.1) p.1 := by
  obtain ⟨ob, hob⟩ := hs.outbound
  have hbuf' : m.offset.val + m.len.val ≤ pay.val.length := hbuf
  have hdatalen : p.1.data.length = m.len.val := by
    rw [← hs.data, octs_length, octetsOf, List.length_take, List.length_drop]; omega
  have hfam : p.1.destination.isV4 = (match m.remote with | .V4 _ => true | .V6 _ => false) := by
    rw [← hs.destination]; cases m.remote <;> rfl
  have hmms : (sendFactsOf c q.host.ports q.host.bootstrap p.1).mmsS =
      (match m.remote with | .V4 _ => c.z4.val | .V6 _ => c.z6.val) := by
    show (if p.1.destination.isV4 then c.z4.val else c.z6.val) = _
    rw [hfam]; cases m.remote <;> rfl
  exact not_fits_rfc m.remote m.len c.z4 c.z6 (by rw [hunfit]; simp) _ p.1
    hfam hdatalen hs.no_options.1 (by rw [← hob.src_port]; scalar_tac)
    (by rw [← hs.dst_port]; scalar_tac) rfl rfl hmms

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

/-- Upgrade any pre-sync `UdpReportPullRel` to `UdpSizeStateRel` in `.normal`
mode with `appliedSizes = none`, preserving `ReportSlotSound`. -/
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
    ⟨liftedRun, liftedKept, .normal rcr.sim.config.send_error
      ⟨rcr.sim, rcr.agrees, rcr.queueMap, rcr.heads, rcr.fifo,
       rcr.tailsReady, rcr.tagPresent, rcr.emptyReady⟩⟩,
    slotSound⟩

/-- Helper: running `drop_unfit` on a `UdpSizeNormalBody` with `send_error = none`
produces either `.normal` (all fronts fit) or `.unfit st` (first unfit front staged). -/
private theorem drop_unfit_mode {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s s' : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hNoErr : s.send_error = none)
    (b : UdpSizeNormalBody mem c s q ups n tagged)
    (run : Udp.drop_unfit mem s = ok s') :
    UdpSizeMode mem c s' q ups n tagged ∧
    (s'.send_error = none → AllFrontsFitBelow mem s'.rows s'.size4_max s'.size6_max n ∧ s' = s) := by
  cases drop_unfit_exact mem b.sim.count run with
  | none allFit heq =>
    subst heq
    exact ⟨.normal (Or.inl hNoErr) b, fun _ => ⟨allFit, rfl⟩⟩
  | dropped at_ sock m uRef lim lenLim within _ hunfit href _ _ hnextEq =>
    have hne : sock.tx.len ≠ 0#usize := by
      intro h0
      have hf := hunfit.front
      unfold Queue.front at hf
      simp only [h0, ↓reduceIte] at hf
      cases Library.ok_inj hf
    have hErrsNil : q.udp.errors = [] := by rw [b.sim.errs, hNoErr]
    obtain ⟨earlier, packet, later, m', pay, split, noEarlier, status, hfr', hSend, hbuf, body'⟩ :=
      b.pop_at_row rows within hunfit.row hne href none UNFIT q.udp.host.sent []
        rfl (Nat.zero_le _) (Or.inl rfl)
    have hmEq : m' = m := Option.some.inj (Library.ok_inj (hfr'.symm.trans hunfit.front))
    subst m'
    have hnotFailed : packet.resolution.isFailed = false := by
      generalize hre : packet.resolution = r at status ⊢
      cases hw : sock.wait_v6 with
      | Failed => exact (hunfit.notFailed hw).elim
      | None => rw [hw] at status; cases status; rfl
      | Resolving _ => rw [hw] at status; cases status; rfl
    have hUnfitRfc : ¬ Udp.Host.SendFits
        (sendFactsOf c q.udp.host.ports q.udp.host.bootstrap packet.request) packet.request := by
      have hfit' : fits_family m.remote m.len c.z4 c.z6 = ok false := by
        rw [← b.sim.config.size4_max, ← b.sim.config.size6_max]; exact hunfit.unfit
      exact notFits_of_unfit hSend hbuf hfit'
    let st : StagedUnfit c q tagged :=
      ⟨at_, packet, earlier, later, split, noEarlier, hnotFailed, hUnfitRfc, .TooLarge lenLim⟩
    refine ⟨?_, fun h0 => by rw [hnextEq] at h0; cases h0⟩
    let uNext : UdpState := { uRef with send_error := some (.TooLarge lenLim), send_error_at := UNFIT }
    change UdpSizeMode mem c s' q ups n tagged
    rw [hnextEq]
    have hClearEq : ({ uNext with send_error := none } : UdpState) =
        { uRef with send_error := none, send_error_at := UNFIT } := rfl
    have hPopEq : st.poppedRun =
        { udp := { q.udp with
            host := { q.udp.host with sent := q.udp.host.sent }
            sending := ((earlier ++ later).map Prod.snd).map Udp.Host.PendingSend.requestAndSource
            errors := [] }
          pending := (earlier ++ later).map Prod.snd } := by
      rcases q with ⟨⟨⟨_, _, _, _⟩, _, errs, _⟩, _⟩
      dsimp only at hErrsNil
      subst hErrsNil
      rfl
    exact .unfit st rfl rfl hErrsNil b.agrees b.queueMap (by rw [hClearEq, hPopEq]; exact body')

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
    simpa only [List.append_nil] using UdpSizeStateRel.mk hRun hKept (.normal (Or.inl hNoErr) b)
  | @queued i sock popped inside hrow hfail hne href =>
    obtain ⟨earlier, packet, later, _, _, split, noEarlier, status, _, _, _, body'⟩ :=
      b.pop_at_row rows inside hrow hne href (some .AddressUnreachable6) i
        (q.res.udp.host.sent + 1) [.addressUnreachable6] rfl (by simp) (Or.inr (ne_unfit inside))
    rw [hfail] at status
    obtain ⟨token, hdebt⟩ := status.failed_token
    let tagged' := earlier ++ later
    let qRes' : Udp.Host.RunWithResolution :=
      { udp := { q.res.udp with
          host := { q.res.udp.host with sent := q.res.udp.host.sent + 1 }
          sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.requestAndSource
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
          (earlier.map Prod.snd ++ packet :: later.map Prod.snd).map Udp.Host.PendingSend.requestAndSource := by
        rw [← b.agrees, hpend]
      simpa only [qRes', tagged', List.map_append] using
        Udp.Host.QueueResolutionError.queue q.res.udp packet (earlier.map Prod.snd)
          (later.map Prod.snd) token hdebt hErrsNil hsends
    have hRun' := Rfc.Runs.snoc hRun (show UdpSizeEvent.step facts₀ q (.pull (.base .refill)) q' from ⟨rfl, hstep⟩)
    have hKept' : Kept (udpSizeForm facts₀) udpPullReading (l ++ [.pull (.base .refill)]) h := by
      simpa only [List.append_nil] using
        kept_append_size_events (step := []) hKept ⟨_, hRun'⟩ rfl rfl .nil .nil
    refine ⟨[.pull (.base .refill)], q', tagged', Or.inr rfl, rfl, Or.inr ⟨hLen, rfl⟩,
      ⟨hRun', hKept', .normal (Or.inr (ne_unfit inside)) body'⟩, fun h0 => by cases h0⟩

/-- Exact `Udp.set_sizes` step on `UdpSizeStateRel` (from `.normal` mode):
appends `.setSizes z4 z6` on unchanged boundary history `h`, entering `.normal`
(when all fronts fit or `s.send_error ≠ none`) or `.unfit st` (when `drop_unfit`
popped the first unfit front). -/
theorem UdpSizeStateRel.set_sizes_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List UdpSizeEvent} {h : List UdpPullHistoryItem}
    {q : RunWithSizes} {tagged : List (Usize × Udp.Host.PendingSend)} (z4 z6 : Usize)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (rel : UdpSizeStateRel mem c₀ facts₀ n s l h q tagged)
    (notUnfit : s.send_error = none ∨ s.send_error_at ≠ UNFIT)
    (run : Udp.set_sizes mem s z4 z6 = ok s') :
    let q' : RunWithSizes := { q with appliedSizes := some (z4, z6) }
    UdpSizeStateRel mem c₀ facts₀ n s' (l ++ [.setSizes z4 z6]) h q' tagged ∧
    (s.send_error = none → s'.send_error = none →
      AllFrontsFitBelow mem s'.rows z4 z6 n ∧ s' = { s with size4_max := z4, size6_max := z6 }) := by
  intro q'
  have body : UdpSizeNormalBody mem (cfgWithSizes c₀ q.appliedSizes) s q.res (ups (projectUdpHistory h)) n tagged := by
    cases rel.mode with
    | normal _ b => exact b
    | unfit st err atUnfit _ _ _ _ =>
      rcases notUnfit with h0 | hne
      · rw [err] at h0; cases h0
      · exact (hne atUnfit).elim
  obtain ⟨hRun', hKept'⟩ := udpSizeForm_setSizes_step z4 z6 rel.run rel.kept
  have hCfgEq : cfgWithSizes c₀ q'.appliedSizes = { cfgWithSizes c₀ q.appliedSizes with z4 := z4, z6 := z6 } := by
    cases q.appliedSizes <;> rfl
  have body' : UdpSizeNormalBody mem (cfgWithSizes c₀ q'.appliedSizes)
      { s with size4_max := z4, size6_max := z6 } q.res (ups (projectUdpHistory h)) n tagged := by
    rw [hCfgEq]; exact body.with_sizes z4 z6
  unfold Udp.set_sizes at run
  cases hse : s.send_error with
  | none =>
    have hb : core.option.Option.is_none s.send_error = true := by simp [hse, core.option.Option.is_none]
    rw [hb] at run; simp only [↓reduceIte] at run
    have hse' : ({ s with size4_max := z4, size6_max := z6 } : UdpState).send_error = none := hse
    obtain ⟨mode', hfit⟩ := drop_unfit_mode rows hse' body' run
    refine ⟨⟨hRun', hKept', mode'⟩, fun _ h0 => ?_⟩
    obtain ⟨hAll, hs'Eq⟩ := hfit h0
    refine ⟨by rw [hs'Eq] at hAll ⊢; exact hAll, ?_⟩
    rw [hs'Eq, hse]
  | some why =>
    have hb : core.option.Option.is_none s.send_error = false := by simp [hse, core.option.Option.is_none]
    rw [hb] at run; simp only [Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run
    exact ⟨⟨hRun', hKept', .normal notUnfit body'⟩, fun h0 => by cases h0⟩

/-- Exact `Udp.pull` step from a staged `.unfit st` state: emits
`FromUdp.Sent (.Refused .DoesNotFit)` matched with `.failSend ... .doesNotFit`
under `effectiveFacts`, runs `drop_unfit` + `queue_failed_v6`, and strictly
decreases `q.res.pending.length`. -/
theorem UdpSizeStateRel.pull_unfit_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List UdpSizeEvent} {h : List UdpPullHistoryItem}
    {q : RunWithSizes} {tagged : List (Usize × Udp.Host.PendingSend)}
    {now : U64} {p : layer.Pulled Ab} {why : Nr}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (rel : UdpSizeStateRel mem c₀ facts₀ n s l h q tagged)
    (hErr : s.send_error = some why) (hUnfit : s.send_error_at = UNFIT)
    (run : (UdpTakes mem).pull s now = ok (p, s')) :
    p = .Up (.Sent (.Refused .DoesNotFit)) ∧
    ∃ es q' tagged',
      UdpSizeStateRel mem c₀ facts₀ n s' (l ++ es)
        (h ++ [.above (.call (.inr ())), .up (.answer (.inr p))]) q' tagged' ∧
      q'.appliedSizes = q.appliedSizes ∧
      q'.res.pending.length < q.res.pending.length ∧
      (s'.send_error = none →
        q'.res.ReportSlotSound ∧ AllFrontsFitBelow mem s'.rows s'.size4_max s'.size6_max n) := by
  cases hmode : rel.mode with
  | normal notUnfit _ =>
    rcases notUnfit with h0 | hne
    · rw [hErr] at h0; cases h0
    · exact (hne hUnfit).elim
  | unfit st _ _ hNoIpErr hAgrees hQMap bodyPopped =>
    obtain ⟨hp, uMid, hdropRun, _, hqf, hqfNoop⟩ :=
      pull_unfit_exact mem hErr hUnfit bodyPopped.sim.count run
    subst hp
    let c := cfgWithSizes c₀ q.appliedSizes
    let facts := effectiveFacts facts₀ q.appliedSizes
    let f := sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap st.packet.request
    let evFail : Udp.Host.ResolutionEvent Msg :=
      .ordinary (.failSend f st.packet.request st.packet.reportedSource .doesNotFit)
    let qMid : RunWithSizes := { res := st.poppedRun, appliedSizes := q.appliedSizes }
    have hpend : q.res.pending = st.pre.map Prod.snd ++ st.packet :: st.post.map Prod.snd := by
      rw [← hQMap]
      simpa only [List.map_append, List.map_cons] using congrArg (List.map Prod.snd) st.tagged_eq
    have hsendEq : q.res.udp.sending =
        (st.pre.map Prod.snd).map Udp.Host.PendingSend.requestAndSource ++
          st.packet.requestAndSource :: (st.post.map Prod.snd).map Udp.Host.PendingSend.requestAndSource := by
      rw [← hAgrees, hpend, List.map_append, List.map_cons]
    have hRunFail : Udp.Host.RunStep (Message := Msg) q.res.udp
        (.failSend f st.packet.request st.packet.reportedSource .doesNotFit) st.poppedRun.udp :=
      Udp.Host.runStep_failSend_iff.mpr
        { held := ⟨(st.pre.map Prod.snd).map Udp.Host.PendingSend.requestAndSource,
                   (st.post.map Prod.snd).map Udp.Host.PendingSend.requestAndSource,
                   hsendEq, by simp [StagedUnfit.poppedRun, List.map_append]⟩
          step := ⟨st.unfit, rfl⟩, errors := rfl, ephemeral_binds := rfl }
    have hPendStep : Udp.Host.pendingSendsStep (Message := Msg)
        (.failSend f st.packet.request st.packet.reportedSource .doesNotFit) q.res.pending st.poppedRun.pending :=
      ⟨st.pre.map Prod.snd, st.packet, st.post.map Prod.snd, hpend, rfl, st.not_failed,
        by simp [StagedUnfit.poppedRun, List.map_append]⟩
    have hFactual : Udp.Host.Ev.Factual (Message := Msg) facts q.res.udp
        (.failSend f st.packet.request st.packet.reportedSource .doesNotFit) := by
      change f = facts.sendFacts _ _ _
      rw [effectiveFacts_sendFacts q.appliedSizes hSendFacts]
    have hStepRes : Udp.Host.ResolutionEvent.step (Message := Msg) facts q.res evFail st.poppedRun :=
      ⟨hAgrees, bodyPopped.agrees, hFactual, hRunFail, hPendStep⟩
    let evs1 : List UdpSizeEvent := [.pull (.reportPull none), .pull (.base evFail)]
    let h' : List UdpPullHistoryItem :=
      h ++ [.above (.call (.inr ())), .up (.answer (.inr (.Up (.Sent (.Refused .DoesNotFit)))))]
    have hRun1 : Rfc.Runs (udpSizeInit facts₀) (UdpSizeEvent.step facts₀) (l ++ evs1) qMid := by
      simpa only [evs1, List.append_assoc, List.singleton_append] using
        Rfc.Runs.snoc (Rfc.Runs.snoc rel.run (show UdpSizeEvent.step facts₀ q (.pull (.reportPull none)) q from rfl))
          (show UdpSizeEvent.step facts₀ q (.pull (.base evFail)) qMid from ⟨rfl, hStepRes⟩)
    have hKept1 : Kept (udpSizeForm facts₀) udpPullReading (l ++ evs1) h' := by
      refine kept_append_size_events rel.kept ⟨_, hRun1⟩ rfl rfl ?_ .nil
      exact .cons rfl .nil
    have hUpsEq : ups (projectUdpHistory h') =
        ups (projectUdpHistory h) ++ [.record (.Sent (.Refused .DoesNotFit))] := by
      simp only [h', projectUdpHistory_append, projectUdpHistory_pull_call, ups_append]; rfl
    have bodyMid : UdpSizeNormalBody mem c { s with send_error := none } st.poppedRun
        (ups (projectUdpHistory h')) n (st.pre ++ st.post) :=
      bodyPopped.with_ups (fun hd => by rw [hUpsEq, handlePort_append])
    have hLenLt : st.poppedRun.pending.length < q.res.pending.length := by
      rw [hpend]; simp [StagedUnfit.poppedRun]
    obtain ⟨modeMid, hMidFit⟩ := drop_unfit_mode rows rfl bodyMid hdropRun
    cases hMidErr : uMid.send_error with
    | none =>
      have bodyUmid : UdpSizeNormalBody mem c uMid st.poppedRun (ups (projectUdpHistory h')) n (st.pre ++ st.post) := by
        cases modeMid with
        | normal _ b => exact b
        | unfit _ err _ _ _ _ _ => rw [hMidErr] at err; cases err
      obtain ⟨es2, qFinal, taggedFinal, _, hSzEq, hDelta, relFinal, hSlotFinal⟩ :=
        queue_failed_v6_step rows hRun1 hKept1 hMidErr bodyUmid hqf
      have hFinalLen : qFinal.res.pending.length < q.res.pending.length := by
        dsimp only [qMid] at hDelta
        rcases hDelta with ⟨_, hEq, _⟩ | ⟨hSucc, _⟩ <;> omega
      refine ⟨rfl, evs1 ++ es2, qFinal, taggedFinal, by simpa only [List.append_assoc] using relFinal,
        hSzEq, hFinalLen, fun h0 => ⟨hSlotFinal h0, ?_⟩⟩
      rcases hDelta with ⟨hSameS, _, _⟩ | ⟨_, hErrSome⟩
      · rw [hSameS]; exact (hMidFit hMidErr).1
      · cases hmodeF : relFinal.mode with
        | unfit _ err _ _ _ _ _ => rw [h0] at err; cases err
        | normal _ bodyF =>
          have hNil : qFinal.res.udp.errors = [] := by rw [bodyF.sim.errs, h0]
          rw [hErrSome] at hNil; cases hNil
    | some _ =>
      have hu'Eq : s' = uMid := hqfNoop (by rw [hMidErr]; simp)
      subst hu'Eq
      exact ⟨rfl, evs1, qMid, st.pre ++ st.post, ⟨hRun1, hKept1, modeMid⟩, rfl, hLenLt,
        fun h0 => by rw [hMidErr] at h0; cases h0⟩

/-- Exact `Udp.pull` step from a `.normal` state with pending IP SEND refusal
`s.send_error = some reason` (`s.send_error_at ≠ UNFIT`): emits
`FromUdp.IpResult (some s.send_error_at) (.Refused reason)` matched with
`.deliverError` (+ optional `.refill`) under `effectiveFacts`, preserving
`.normal` mode and strictly decreasing `2 * pending.length + errors.length`. -/
theorem UdpSizeStateRel.pull_ip_refusal_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List UdpSizeEvent} {h : List UdpPullHistoryItem}
    {q : RunWithSizes} {tagged : List (Usize × Udp.Host.PendingSend)}
    {now : U64} {p : layer.Pulled Ab} {reason : Nr}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (rel : UdpSizeStateRel mem c₀ facts₀ n s l h q tagged)
    (hErr : s.send_error = some reason) (hNotUnfit : s.send_error_at ≠ UNFIT)
    (run : (UdpTakes mem).pull s now = ok (p, s')) :
    p = .Up (.IpResult (some s.send_error_at) (.Refused reason)) ∧
    ∃ es q' tagged',
      UdpSizeStateRel mem c₀ facts₀ n s' (l ++ es)
        (h ++ [.above (.call (.inr ())), .up (.answer (.inr p))]) q' tagged' ∧
      q'.appliedSizes = q.appliedSizes ∧
      2 * q'.res.pending.length + q'.res.udp.errors.length <
        2 * q.res.pending.length + q.res.udp.errors.length ∧
      (s'.send_error = none → q'.res.ReportSlotSound) := by
  cases hmode : rel.mode with
  | unfit _ _ atUnfit _ _ _ _ => exact (hNotUnfit atUnfit).elim
  | normal _ body =>
    let report : Ab := .IpResult (some s.send_error_at) (.Refused reason)
    have hEff := pull_ip_refusal_effect mem s now hErr hNotUnfit
    rw [hEff] at run
    obtain ⟨uPost, hqf, hok⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
    obtain ⟨delivered, simCleared, _⟩ := deliver_pending_ip_refusal_sim mem body.sim hErr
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

end InternalUnfitRelation


#print axioms UdpSizeStateRel.count_eq
#print axioms UdpSizeStateRel.of_udpReportPullRel
#print axioms UdpSizeStateRel.set_sizes_step
#print axioms UdpSizeStateRel.pull_unfit_step
#print axioms UdpSizeStateRel.pull_ip_refusal_step

end StackGlue.Poll
