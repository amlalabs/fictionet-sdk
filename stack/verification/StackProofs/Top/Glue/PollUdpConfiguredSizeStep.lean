import StackProofs.Top.Glue.PollUdpConfiguredSyncSpec
import UdpLayer.Top.ResolutionDeferral

/-! Shared `UdpConfiguredRel` queue helpers and `UdpConfiguredRel.set_sizes_step`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredSizeStep

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

private abbrev uRows (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Construct `RowsOk` from `RowsLawful` for UDP socket tables. -/
theorem udpRowsOkOfLawful {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRows mem)) : RowsOk (uRows mem) :=
  ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨hRows.1, hRows.2.1⟩, hRows.2.2.1, hRows.2.2.2⟩

theorem kept_append_cfg_events {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {l events : List UdpConfiguredEvent} {h step : List UdpPullHistoryItem}
    (before : Kept (udpConfiguredForm facts₀ c₀) udpPullReading l h)
    (allowed : (udpConfiguredForm facts₀ c₀).Allowed (l ++ events))
    (below : events.flatMap (udpConfiguredForm facts₀ c₀).below = tookBelow udpPullReading h step)
    (above : events.flatMap (udpConfiguredForm facts₀ c₀).above = tookAbove udpPullReading h step)
    (up : List.Forall₂ udpPullReading.up (ups step) ((udpConfiguredForm facts₀ c₀).madeUp events))
    (down : List.Forall₂ udpPullReading.down (downs step) ((udpConfiguredForm facts₀ c₀).madeDown events)) :
    Kept (udpConfiguredForm facts₀ c₀) udpPullReading (l ++ events) (h ++ step) := by
  refine ⟨allowed, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, before.below, below]; simpa only [List.nil_append] using (tookBelow_append (rd := udpPullReading) [] h step).symm
  · rw [List.flatMap_append, before.above, above]; simpa only [List.nil_append] using (tookAbove_append (rd := udpPullReading) [] h step).symm
  · rw [Rfc.madeUp, List.flatMap_append, ups_append]; exact forall₂_append before.up up
  · rw [Rfc.madeDown, List.flatMap_append, downs_append]; exact forall₂_append before.down down

theorem cfg_pop_at_row {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s uRef : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n i : Usize}
    {sock : Socket U P} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rows : RowsOk (uRows mem)) (b : UdpSizeNormalBody mem c s q ups n tagged)
    (inside : i.val < n.val) (hrow : (uRows mem).row s.rows i = ok (some sock))
    (hne : sock.tx.len ≠ 0#usize) (href : Udp.refuse mem s i = ok uRef)
    (se' : Option Nr) (sea' : Usize) (sent' : Nat) (errs' : List StackBoundary.SendRefusal)
    (herrs' : errs' = match se' with | none => [] | some f => [ipSendRefusalOf f])
    (hbound' : errs'.length ≤ sent') :
    ∃ earlier packet later m, ∃ pay : Slice U8,
      tagged = earlier ++ (i, packet) :: later ∧ pendingAtRow i earlier = [] ∧
      HeadResolution sock.wait_v6 packet.resolution ∧
      Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok (some m) ∧
      SendOf c pay.val m packet.taken ∧ m.offset.val + m.len.val ≤ pay.length ∧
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
    have hfront := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst tx.view
    have hfitBuf : m.offset.val + m.len.val ≤ pay.length :=
      UdpRing.layout_bounds tx.view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
    obtain ⟨queue, pop, tail⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst tx.view
    obtain rfl := Library.ok_inj (href.symm.trans (refuse_spec mem s i sock back access.row_mut queue pop))
    obtain ⟨removed, remaining, first, readback, afterRows⟩ :=
      sim_tx_pop_from_rows mem rows b.sim rowView inside hrow access.row_mut tx.view tail
        s.turn s.chosen se' sea' sent' errs' herrs' hbound'
    have pendingHead : pendingAtRow i tagged = packet :: pendingAtRow i later := by
      rw [split]; simp only [pendingAtRow, List.filterMap_append, List.filterMap_cons, ↓reduceIte]
      change pendingAtRow i earlier ++ packet :: pendingAtRow i later = _; rw [noEarlier]; rfl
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
        (l₁ := (earlier.map Prod.snd).map Udp.Host.PendingSend.taken) (l₂ := (later.map Prod.snd).map Udp.Host.PendingSend.taken)
      rw [← readback.split] at actual; rw [← firstSend] at selected
      have current : q.udp.sending = (earlier.map Prod.snd).map Udp.Host.PendingSend.taken ++
          (⟨removed.req, removed.rep, removed.ended⟩ : Udp.Host.Taken) :: (later.map Prod.snd).map Udp.Host.PendingSend.taken := by
        rw [← b.agrees, ← b.queueMap, split, List.map_append, List.map_cons, List.map_append, List.map_cons, firstSend]
      rw [← current] at selected; simpa only [q', tagged', List.map_append] using actual.symm.trans selected
    let newSock : Socket U P := { sock with tx := queue, wait_v6 := .None }
    have written := rows.law.write s.rows i sock back access.row_mut newSock
    have queues (j : Usize) := pendingAtRow_drop_head (j := j) split noEarlier
    have hfifo : ∀ j new, j.val < n.val → (uRows mem).row (back (some newSock)) j = ok (some new) →
        Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          c q'.udp ups j new ((pendingAtRow j tagged').map Udp.Host.PendingSend.taken) := by
      intro j new hj hslot'; have queued := afterRows.1 j new hj hslot'
      by_cases selected : j = i
      · subst j; rw [queues, ite_eq_left rfl, pendingHead]
        simpa only [↓reduceIte, fifoTail, List.drop_succ_cons, List.drop_zero] using row_congr (q' := q'.udp) queued rfl rfl
      · have distinct : j.val ≠ i.val := fun eq => selected (UScalar.eq_of_val_eq eq)
        rw [queues, ite_eq_right selected, ← canonical]; simpa only [distinct, ↓reduceIte] using row_congr (q' := q'.udp) queued rfl rfl
    refine ⟨earlier, packet, later, m, pay, split, noEarlier, status, hfront, by rw [← firstSend]; exact readback.send, hfitBuf,
      sim_sending_perm readback.sim reordered, rfl, rfl, ?_, hfifo, ?_, ?_, ?_⟩
    · intro j new hj hslot' hne'; change ∃ entry, (pendingAtRow j tagged').head? = some entry ∧ HeadResolution new.wait_v6 entry.resolution
      by_cases selected : j = i
      · subst j; have queued := hfifo i new hj hslot'; rw [written.rows i, ite_eq_left rfl] at hslot'
        obtain rfl := (Option.some.inj (Library.ok_inj hslot')).symm
        cases atHead : pendingAtRow i tagged' with
        | nil => rw [atHead, List.map_nil] at queued; obtain ⟨_, _, _, tx'⟩ := queued.tx; cases tx'.sends; exact (hne' (UScalar.eq_of_val_eq tx'.view.len)).elim
        | cons fresh rest' =>
          have mem' : fresh ∈ (pendingAtRow i tagged).drop 1 := by rw [← (queues i).trans (ite_eq_left rfl), atHead]; exact List.mem_cons_self
          exact ⟨fresh, rfl, by rw [b.tailsReady i fresh mem']; exact HeadResolution.ready⟩
      · rw [written.rows j, ite_eq_right selected] at hslot'; rw [queues, ite_eq_right selected]; exact b.heads j new hj hslot' hne'
    · intro j p hp; rw [queues] at hp; split at hp
      · exact b.tailsReady j p (List.mem_of_mem_drop hp)
      · exact b.tailsReady j p hp
    · intro entry he
      have orig : entry ∈ tagged := by rw [split]; rcases List.mem_append.mp he with h1 | h2; exact List.mem_append_left _ h1; exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      obtain ⟨within, old, hro⟩ := b.tagPresent entry orig; refine ⟨within, ?_⟩; rw [written.rows entry.1]
      by_cases selected : entry.1 = i
      · rw [ite_eq_left selected]; exact ⟨_, rfl⟩
      · rw [ite_eq_right selected]; exact ⟨old, hro⟩
    · intro j new hj hslot' hempty; rw [written.rows j] at hslot'
      by_cases selected : j = i
      · rw [ite_eq_left selected] at hslot'; obtain rfl := (Option.some.inj (Library.ok_inj hslot')).symm; rfl
      · rw [ite_eq_right selected] at hslot'; exact b.emptyReady j new hj hslot' hempty

theorem cfg_queue_failed_v6_step {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s s' : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} (rows : RowsOk (uRows mem))
    (hRun : Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) l q)
    (hKept : Kept (udpConfiguredForm facts₀ c₀) udpPullReading l h) (hNoErr : s.send_error = none)
    (b : UdpSizeNormalBody mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged)
    (run : Udp.queue_failed_v6 mem s = ok s') :
    ∃ es q' tagged',
      q'.live = q.live ∧ (∀ x, x ∈ q'.res.udp.sending → x ∈ q.res.udp.sending) ∧
      ((s' = s ∧ q'.res.pending.length = q.res.pending.length ∧ q'.res.udp.errors = []) ∨
        (q'.res.pending.length + 1 = q.res.pending.length ∧ q'.res.udp.errors = [.addressUnreachable6])) ∧
      Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) (l ++ es) q' ∧
      Kept (udpConfiguredForm facts₀ c₀) udpPullReading (l ++ es) h ∧
      UdpSizeNormalBody mem (cfgWithLive c₀ q'.live) s' q'.res (ups (projectUdpHistory h)) n tagged' ∧
      (s'.send_error = none → q'.res.ReportSlotSound) := by
  have hrb := queue_failed_resolution_readback mem s s' n b.sim.count run
  have hErrsNil : q.res.udp.errors = [] := by rw [b.sim.errs, hNoErr]
  cases hrb.1 with
  | unchanged =>
    exact ⟨[], q, tagged, rfl, fun _ hx => hx, Or.inl ⟨rfl, rfl, hErrsNil⟩, by simpa using hRun,
      by simpa using hKept, b, fun h0 _ => b.no_debt (hrb.2 h0)⟩
  | @queued i sock popped inside hrow hfail hne href =>
    obtain ⟨earlier, packet, later, _, _, split, noEarlier, status, _, _, _, body'⟩ :=
      cfg_pop_at_row rows b inside hrow hne href (some .AddressUnreachable6) i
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
    have hSub : ∀ x, x ∈ q'.res.udp.sending → x ∈ q.res.udp.sending := by
      intro x hx; rw [← b.agrees, hpend, List.map_append, List.map_cons]
      simp only [q', qRes', tagged', List.map_append, List.mem_append] at hx ⊢
      rcases hx with h1 | h2; exact Or.inl h1; exact Or.inr (List.mem_cons_of_mem _ h2)
    have hstep : Udp.Host.ResolutionEvent.step (Message := Msg) (effectiveConfigFacts facts₀ c₀ q.live) q.res .refill qRes' := by
      refine ⟨b.agrees, rfl, ?_⟩
      change Udp.Host.QueueResolutionError q.res.udp q.res.pending qRes'.udp qRes'.pending; rw [hpend]
      have hsends : q.res.udp.sending = (earlier.map Prod.snd ++ packet :: later.map Prod.snd).map Udp.Host.PendingSend.taken := by
        rw [← b.agrees, hpend]
      simpa only [qRes', tagged', List.map_append] using
        Udp.Host.QueueResolutionError.queue q.res.udp packet (earlier.map Prod.snd) (later.map Prod.snd) token hdebt hErrsNil hsends
    have hRun' := Rfc.Runs.snoc hRun (show UdpConfiguredEvent.step facts₀ c₀ q (.pull (.base .refill)) q' from ⟨rfl, hstep⟩)
    have hKept' : Kept (udpConfiguredForm facts₀ c₀) udpPullReading (l ++ [.pull (.base .refill)]) h := by
      simpa only [List.append_nil] using kept_append_cfg_events (step := []) hKept ⟨_, hRun'⟩ rfl rfl .nil .nil
    exact ⟨[.pull (.base .refill)], q', tagged', rfl, hSub,
      Or.inr ⟨by rw [hpend]; simp [q', qRes', tagged']; omega, rfl⟩,
      hRun', hKept', body', fun h0 => by cases h0⟩

/-- Predicate witnessing that `s` carries staged pending source check `(raw4, raw6, targetAddrs)`. -/
def HasPendingSources (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (s : UdpState)
    (q : RunWithConfig) (ups : List Up') (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend))
    (raw4 : U32) (raw6 : U128) (targetAddrs : UdpEffect.AddressLists) : Prop :=
  ∃ p : PendingSourceCheck mem c₀ s q,
    p.raw4 = raw4 ∧ p.raw6 = raw6 ∧ p.targetAddrs = targetAddrs ∧
    UdpSizeNormalBody mem (cfgWithLive c₀ q.live)
      { s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs } q.res ups n tagged

/-- `Udp.set_sizes` configures the two sizes, whether or not the addresses are checked. Nothing leaves the
queue and nothing is reported. -/
theorem UdpConfiguredRel.set_sizes_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)} (z4 z6 : Usize)
    (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged) :
    let lv' := (UdpLiveCfg.ofCfg (cfgWithLive c₀ q.live)).withSizes z4 z6
    UdpConfiguredRel mem c₀ facts₀ n { s with size4_max := z4, size6_max := z6 }
      (l ++ [.configure lv']) h { q with live := some lv' } tagged ∧
    ∀ raw4 raw6 ta, HasPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 ta →
      HasPendingSources mem c₀ { s with size4_max := z4, size6_max := z6 } { q with live := some lv' }
        (ups (projectUdpHistory h)) n tagged raw4 raw6 ta := by
  intro lv'
  obtain ⟨hRun', hKept'⟩ := udpConfiguredForm_configure_step lv' rel.run rel.kept
  have hCfgEq : cfgWithLive c₀ (some lv') = { cfgWithLive c₀ q.live with z4 := z4, z6 := z6 } := by
    cases hql : q.live <;> simp only [lv', hql, cfgWithLive, UdpLiveCfg.ofCfg, UdpLiveCfg.withSizes]
  have sized : ∀ {u : UdpState},
      UdpSizeNormalBody mem (cfgWithLive c₀ q.live) u q.res (ups (projectUdpHistory h)) n tagged →
      UdpSizeNormalBody mem (cfgWithLive c₀ (some lv')) { u with size4_max := z4, size6_max := z6 }
        q.res (ups (projectUdpHistory h)) n tagged :=
    fun body => by rw [hCfgEq]; exact body.with_sizes z4 z6
  have keepPending : ∀ raw4 raw6 ta,
      HasPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 ta →
      HasPendingSources mem c₀ { s with size4_max := z4, size6_max := z6 } { q with live := some lv' }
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

end ConfiguredSizeStep

#print axioms udpRowsOkOfLawful
#print axioms kept_append_cfg_events
#print axioms cfg_pop_at_row
#print axioms cfg_queue_failed_v6_step
#print axioms UdpConfiguredRel.set_sizes_step

end StackGlue.Poll
