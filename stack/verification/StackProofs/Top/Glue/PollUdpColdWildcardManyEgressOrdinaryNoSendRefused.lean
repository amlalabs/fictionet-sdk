import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryNoSendNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryEmit
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressUnsent
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRun

/-! # IP refused an ordinary send, next to queued cold wildcards

Native `unsent` takes the chosen send off its row and the ordinary run, and the
report slot owes its refusal. Every tracked wildcard stays, in order; those on
that row move up one index. The next native pull hands the refusal up. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- IP is asked for `sent`, the ordinary send `packet`, and refuses it with `why`. -/
abbrev udpRefusedEvents (c₀ : Cfg) (q : RunWithConfig) (packet : Udp.Host.PendingSend)
    (src : Udp.Host.Address) (sent : Udp.Host.IpSend)
    (why : fictionet_interface_datagrams.SendRefusal) : List RetainedUdpEvent :=
  [.retainedSend (udpSendFactsAt c₀ q packet) packet.request src sent,
    .configured (.pull (.base (.ordinary (.takeError (ipSendRefusalOf why)))))]

/-- The run after that: `tagged'` is still queued, and the refusal is owed. -/
abbrev udpRunRefused (q : RunWithConfig) (tagged' : List (Usize × Udp.Host.PendingSend))
    (why : fictionet_interface_datagrams.SendRefusal) : RunWithConfig :=
  { res := coldWildcardRunWith q.res tagged' (q.res.udp.host.sent + 1) [ipSendRefusalOf why], live := q.live }

section ColdWildcardOrdinaryRefused

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

theorem coldWildcardMany_unsent_ordinary_state {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (st : ColdWildcardManyTableState mem c₀ facts₀ n s l h q tagged tracked refusal wcLog)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (ready : RetainedReady mem s n header) (ordinary : coldWildcardAt tracked s.chosen 0 = false)
    (run : udpUnsent mem s now why = ok s') :
    refusal = none ∧ (∀ t ∈ tracked, t.occ.slot = s.chosen → 0 < t.pos) ∧
    (∀ t ∈ tracked, t.KeptBehindHead mem s.rows s'.rows s.chosen) ∧
    UdpHeadUnsent mem s s' why ∧ NoFailedLookupBelow mem s'.rows n.val ∧
    ∃ earlier packet later src addrs sent,
      ColdWildcardOrdinarySelected mem c₀ s q tagged earlier later packet src addrs sent header ∧
      ColdWildcardManyTableState mem c₀ facts₀ n s' (l ++ udpRefusedEvents c₀ q packet src sent why)
        (h ++ [.down (.request header.requested), .unsent why])
        (udpRunRefused q (earlier ++ later) why) (earlier ++ later)
        (tracked.map (·.behindHead s.chosen)) none wcLog := by
  have b := st.body
  obtain ⟨rfl, earlier, packet, behind, src, addrs, sent, sel⟩ := st.ordinary_selected ready ordinary
  obtain ⟨sock, m, rest, met, pay, hRow, view, status, entry⟩ := sel.entry
  have noError := ready.ready.1
  have lt : s.chosen.val < n.val := (b.tagPresent _ (by
    rw [sel.split]; exact List.mem_append_right _ List.mem_cons_self)).1
  have refused := udp_unsent_head_of_run (udpRowsOkOfLawful storage.rows) hRow view run
  have noErrors : q.res.udp.errors = [] := by
    have := b.report; rw [ColdWildcardManyReport, noError] at this; exact this
  have behindHead : ∀ t ∈ tracked, t.occ.slot = s.chosen → 0 < t.pos := fun t ht hSlot =>
    Nat.pos_of_ne_zero fun hPos => by
      have found := coldWildcardAt_iff.mpr ⟨t, ht, hSlot, hPos⟩
      rw [ordinary] at found; cases found
  obtain ⟨es1, met1, pay1, tx⟩ := (b.fifo _ sock lt hRow).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det view tx.view
  obtain ⟨sock0, tx', m0, rest0, met0, pay0, hRow0, hAt, view0, view'⟩ := refused.row
  obtain rfl := Option.some.inj (Library.ok_inj (hRow0.symm.trans hRow))
  obtain ⟨sameEntries, rfl, rfl⟩ := view_det view0 view
  obtain ⟨rfl, rfl⟩ := List.cons.inj sameEntries
  have settled : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld := fun t ht => by
    have old := b.queuedPhase t ht
    unfold ColdWildcardTracked.QueuedPhase at old
    cases hP : t.phase with
    | unchecked => exact .inl rfl
    | syncedHeld => exact .inr rfl
    | prepared _ => rw [hP] at old; have := behindHead t ht old.2.1.symm; have := old.1; omega
    | pendingUnsentRefusal _ => rw [hP] at old; exact old.elim
  refine ⟨rfl, behindHead, fun t ht => ?_, refused, fun i sk hi hR hLen failed => ?_,
    earlier, packet, behind, src, addrs, sent, sel, ?_⟩
  · -- The wildcard is the same entry, one index nearer the front on that row.
    obtain ⟨ltT, old, hOld⟩ := b.present t ht
    obtain ⟨es, metT, payT, txT⟩ := (b.fifo _ old ltT hOld).tx
    obtain ⟨mT, check, at_, checked, entryT⟩ := txT.wildcards t ht rfl
    by_cases hSlot : t.occ.slot = s.chosen
    · obtain rfl := Option.some.inj (Library.ok_inj (hRow.symm.trans (hSlot ▸ hOld)))
      obtain ⟨rfl, rfl, rfl⟩ := view_det view txT.view
      refine ⟨_, _, _, _, _, mT, check, _, hOld, by rw [hSlot]; exact hAt, txT.view, view', at_, ?_, checked, entryT⟩
      unfold ColdWildcardTracked.behindHead
      rw [ite_eq_left hSlot]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (behindHead t ht hSlot))
      rw [hk] at at_ ⊢
      simpa using at_
    · refine ⟨old, old, es, es, metT, mT, check, payT, hOld, (refused.other _ hSlot).trans hOld, txT.view,
        txT.view, at_, ?_, checked, entryT⟩
      unfold ColdWildcardTracked.behindHead
      rw [ite_eq_right hSlot]; exact at_
  · -- No lookup had failed, and the row that lost its entry does not wait.
    by_cases h : i = s.chosen
    · subst h
      obtain rfl := Option.some.inj (Library.ok_inj (hAt.symm.trans hR))
      cases failed
    · exact b.not_failed noErrors st.slotSound hi ((refused.other i h).symm.trans hR) failed
  have left : UdpRefuseHead mem s { s with rows := s'.rows } s.chosen sock0 rest0 met0 pay0 tx' :=
    ⟨rfl, view', refused.count, hAt, refused.other⟩
  obtain ⟨earlier', packet', behind', split', first', _, _, taken⟩ :=
    b.pop_ordinary lt hRow tx ordinary left (some why) s.chosen (q.res.udp.host.sent + 1)
      [ipSendRefusalOf why] rfl (by simp) (Or.inr (ne_unfit lt)) (Or.inr settled)
  obtain ⟨rfl, rfl, rfl⟩ := udp_first_at_row_unique (split'.symm.trans sel.split) first' sel.first
  rw [coldWildcardAfterDrops_ordinary behindHead] at taken
  have phases : ∀ t ∈ tracked.map (·.behindHead s.chosen),
      t.QueuedPhase (cfgWithLive c₀ q.live) core.num.Usize.MAX (some why) := fun t ht => by
    have old := taken.queuedPhase t ht
    obtain ⟨t0, h0, rfl⟩ := List.mem_map.mp ht
    have samePhase : (t0.behindHead s.chosen).phase = t0.phase := by
      unfold ColdWildcardTracked.behindHead; split <;> rfl
    unfold ColdWildcardTracked.QueuedPhase at old ⊢
    rw [samePhase] at old ⊢
    rcases settled t0 h0 with hP | hP <;> rw [hP] at old ⊢ <;> exact old
  -- IP is asked for the send, and its answer is owed.
  let mid := udpRunSent q (earlier' ++ behind')
  have asked : RetainedUdpEvent.step facts₀ c₀ q
      (.retainedSend (udpSendFactsAt c₀ q packet') packet'.request src sent) mid :=
    ⟨rfl, b.agrees, rfl, by rw [effectiveConfigFacts_sendFacts q.live sendFacts],
      earlier'.map Prod.snd, packet', behind'.map Prod.snd,
      by rw [← b.queueMap, sel.split, List.map_append, List.map_cons],
      sel.source, sel.live, sel.notFailed, sel.allowed, List.map_append,
      by simp [mid, noErrors]⟩
  have owes : RetainedUdpEvent.step facts₀ c₀ mid
      (.configured (.pull (.base (.ordinary (.takeError (ipSendRefusalOf why))))))
      (udpRunRefused q (earlier' ++ behind') why) :=
    ⟨rfl, rfl, rfl, trivial, Udp.Host.runStep_takeError_iff.mpr
      ⟨by simp [mid], rfl, rfl, by simp [mid], rfl⟩, rfl⟩
  have run' : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
      (l ++ udpRefusedEvents c₀ q packet' src sent why) (udpRunRefused q (earlier' ++ behind') why) := by
    simpa only [List.append_assoc, List.singleton_append] using Rfc.Runs.snoc (Rfc.Runs.snoc st.run asked) owes
  refine ⟨run', kept_append_retained_events st.kept ⟨_, run'⟩
    (by
      change [Sum.inl (belowOf (.never why))] =
        [Sum.inl (Udp.Host.udpReading.below (downs (h ++ [.down (.request header.requested)])) (.never why))]
      rw [udpReading_below_eq])
    rfl .nil (.cons ((udpReading_down_iff (.request header.requested) (.send sent)).2 sel.request) .nil),
    ?_, ?_, fun empty => by cases empty⟩
  · rw [refused.frame]; exact Or.inr (ne_unfit lt)
  · rw [refused.frame]
    refine (taken.with_selection (turn := s'.turn) (List.forall₂_same.mpr fun t _ => .refl t) phases).with_ups
      fun i => ?_
    rw [projectUdpHistory_append, ups_append]
    change handlePort (ups (projectUdpHistory h) ++ []) _ = _
    rw [List.append_nil]

/-- The native pull of a refusal the ordinary run owes, when no lookup has failed:
the report goes up for its row, and nothing else changes. -/
theorem coldWildcardMany_pull_ordinary_refusal {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {wcLog : List ColdWildcardEvent} {now : U64} {p : layer.Pulled Ab}
    {why : fictionet_interface_datagrams.SendRefusal}
    (st : ColdWildcardManyTableState mem c₀ facts₀ n s l h q tagged tracked none wcLog)
    (owed : s.send_error = some why) (noneFailed : NoFailedLookupBelow mem s.rows n.val)
    (run : udpPull mem s now = ok (p, s')) :
    p = .Up (.IpResult (some s.send_error_at) (.Refused why)) ∧ s' = { s with send_error := none } ∧
    ColdWildcardOwedOrigin c₀ facts₀ l q (ipSendRefusalOf why) ∧
    ColdWildcardManyTableState mem c₀ facts₀ n s' (l ++ [coldWildcardDeliverEvent (ipSendRefusalOf why)])
      (h ++ pulled p) (coldWildcardDelivered q) tagged tracked none wcLog := by
  have atRow : s.send_error_at ≠ UNFIT := st.notUnfit.resolve_left (by rw [owed]; simp)
  obtain ⟨answer, _, l₁, h₁, q₁, wcLog₁, taken, refill⟩ :=
    st.body.pull_send_error (udpRowsOkOfLawful storage.rows) wcLog st.run st.kept atRow owed run
  cases taken with
  | ordinary _ origin =>
    cases refill with
    | empty _ frame state => exact ⟨answer, frame, origin, state⟩
    | lookupFailed d packet token earlier later inside first gone noWildcard report behind split head failed entry =>
      -- A lookup would have had to fail for the first packet of that row.
      obtain ⟨sock, es, met, pay, hRow, view, _⟩ := entry
      have queued : sock.tx.len ≠ 0#usize := fun h0 => by have := view.len; rw [h0] at this; simp at this
      have top : coldWildcardAt tracked d.slot 0 = false := Bool.eq_false_iff.mpr fun at_ => by
        obtain ⟨t, ht, hSlot, hPos⟩ := coldWildcardAt_iff.mp at_
        have := behind t ht hSlot; omega
      have status := st.body.heads d.slot sock inside hRow queued
      rw [ite_eq_right (by simp [top])] at status
      obtain ⟨first', hFirst, status⟩ := status
      have same_ : (pendingAtRow d.slot tagged).head? = some packet := by
        rw [split]; unfold pendingAtRow at head ⊢
        rw [List.filterMap_append, head, List.filterMap_cons]; simp
      obtain rfl := Option.some.inj (same_.symm.trans hFirst)
      rw [failed] at status
      refine (noneFailed d.slot sock inside hRow queued ?_).elim
      generalize sock.wait_v6 = w at status ⊢
      cases status; rfl

end ColdWildcardOrdinaryRefused

#print axioms coldWildcardMany_unsent_ordinary_state
#print axioms coldWildcardMany_pull_ordinary_refusal

end StackGlue.Poll
