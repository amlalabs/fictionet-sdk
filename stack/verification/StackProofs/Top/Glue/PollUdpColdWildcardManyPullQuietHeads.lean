import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietFrame
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietHead
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietTracked

/-! # `Udp.pull` on the chosen head, with any number of queued cold wildcards

`pull_ordinary_head` is an ordinary head and `pull_tracked_head` a tracked one.
Each gives the native verdict on the head and, when native code may not leave
it, the outcome. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyPullHeads

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsMh (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The state after a write that changes deferral marks and the sender selection alone. -/
theorem ColdWildcardManyTableState.with_deferrals {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsMh mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {wcLog : List ColdWildcardEvent}
    (st : ColdWildcardManyTableState mem c₀ facts₀ n u l h q tagged tracked none wcLog)
    (frame : UdpPullFrame u u') (count : (uRowsMh mem).count u'.rows = ok n)
    (rows : ∀ i, i.val < n.val → UdpRowKept mem u.rows u'.rows i) :
    ColdWildcardManyTableState mem c₀ facts₀ n u' l h q tagged (tracked.map (·.settled)) none wcLog := by
  have body := st.body.settled.with_deferrals (deferredAt := u'.deferred_at) (turn := u'.turn)
    (chosen := u'.chosen) laws count rows
  have notUnfit := st.notUnfit
  rw [frame]
  exact ⟨st.run, st.kept, notUnfit, body, st.slotSound⟩

/-- The drop of a chosen head, read from the state before the selection. -/
theorem UdpHeadTaken.dropped {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsMh mem))
    {c : Cfg} {u s1 u' : UdpState} {n i : Usize} {now : U64} {sock sock' : Socket U P} {m : Meta}
    {rest rest' : List Meta} {met met' : Slice Meta} {pay : Slice U8} {head : List U8 → Meta → Prop}
    (select : UdpSelectRun mem n u now s1 (some i)) (inside : i.val < n.val)
    (row : (uRowsMh mem).row s1.rows i = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: rest) met pay)
    (taken : UdpHeadTaken mem c.s4 c.s6 c.addrs s1 u' i sock sock' rest rest' met' pay)
    (is : head pay.val m) : ColdWildcardHeadDropped mem c u u' n i head := by
  have frame : UdpPullFrame s1 u' := by
    have h := taken.frame; unfold UdpPullFrame; rw [h]
  obtain ⟨o, _, acc⟩ := laws.law.agree u.rows i
  have kept := select.rows i inside
  cases o with
  | none => have gone := kept.1 acc.row; rw [row] at gone; cases Library.ok_inj gone
  | some old =>
    obtain ⟨d, hd⟩ := kept.2 old acc.row
    obtain rfl := Option.some.inj (Library.ok_inj (row.symm.trans hd))
    refine ⟨select.frame.trans frame, inside, fun j hj hne => (select.rows j hj).trans ?_,
      old, sock', m, rest, rest', met, met', pay, acc.row, taken.row, view, taken.view, is, taken.checked,
      strictRechecked_octets _ taken.checked,
      ⟨taken.binding.port, taken.binding.bootstrap, taken.binding.address, taken.binding.remote⟩,
      taken.rx, taken.wait⟩
    have keep := taken.other j hne
    exact ⟨fun h0 => keep.trans h0, fun sk h0 => ⟨sk.deferred, keep.trans h0⟩⟩

/-- The chosen head is ordinary: native code leaves it, or drops and reports it. -/
theorem ColdWildcardManyTableState.pull_ordinary_head {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk (uRowsMh mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) {n i : Usize} {u s1 : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {wcLog : List ColdWildcardEvent} {now : U64} {sock : Socket U P} {m : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8}
    (st : ColdWildcardManyTableState mem c₀ facts₀ n s1 l h q tagged tracked none wcLog)
    (noError : s1.send_error = none) (select : UdpSelectRun mem n u now s1 (some i))
    (inside : i.val < n.val) (row : (uRowsMh mem).row s1.rows i = ok (some sock))
    (queued : sock.tx.len ≠ 0#usize)
    (queue : ColdWildcardManyTxQueue mem (cfgWithLive c₀ q.live) q.res.udp.host.ports
      q.res.udp.host.bootstrap tracked i sock.tx (pendingAtRow i tagged) (m :: rest) met pay)
    (first : Udp.first mem s1 i = ok (some m)) (top : coldWildcardAt tracked i 0 = false) :
    ∃ b, udpHeadSendable mem s1 m = ok b ∧
      (b = false → ∃ p u', Udp.unsendable mem s1 i now = ok (p, u') ∧
        ColdWildcardManyPullOutcome mem c₀ facts₀ n u u' l h q tagged tracked wcLog now p) := by
  have config := st.body.config
  have noErrors : q.res.udp.errors = [] := by
    have errs := st.body.report; unfold ColdWildcardManyReport at errs; rw [noError] at errs; exact errs
  have headOf := st.body.heads i sock inside row queued
  rw [top] at headOf
  obtain ⟨packet, headEq, _⟩ := headOf
  obtain ⟨earlier, later, split, noEarlier, _⟩ := pendingAtRow_head_position headEq
  obtain ⟨more, pendingEq⟩ : ∃ more, pendingAtRow i tagged = packet :: more :=
    List.head?_eq_some_iff.mp headEq
  have send : RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap
      pay.val m packet := by
    have sends := queue.ordinary
    rw [coldWildcardOrdinaryFrom_first, top, pendingEq] at sends
    simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append] at sends
    cases sends with
    | cons one _ => exact one
  have bound : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds queue.view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  obtain ⟨b, check, refused⟩ := send.head_verdict laws config st.body.bootstrapMode st.body.boot
    st.body.count first bound
  refine ⟨b, check, fun hb => ?_⟩
  obtain ⟨notLocal, why, verdict, reason, allowed⟩ := refused hb
  obtain ⟨u', sock', rest', met', taken⟩ := udp_head_taken hM laws config.addresses row queue.view
  rw [config.source4, config.source6] at taken
  have behind : ∀ t ∈ tracked, t.occ.slot = i → 0 < t.pos := fun t ht hSlot =>
    Nat.pos_of_ne_zero fun h0 => by
      rw [coldWildcardAt_iff.mpr ⟨t, ht, hSlot, h0⟩] at top; cases top
  let tagged' := earlier ++ later
  let q' : RunWithConfig :=
    { res := { udp := { q.res.udp with sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken, errors := [] }
               pending := tagged'.map Prod.snd }
      live := q.live }
  have allPending : q.res.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
    rw [← st.body.queueMap, split, List.map_append, List.map_cons]
  have notFailed : packet.resolution.isFailed = false :=
    st.slotSound noErrors packet (by rw [allPending]; simp)
  have step : RetainedUdpEvent.step facts₀ c₀ q (coldWildcardOrdinaryRefusal c₀ q packet why) q' := by
    refine ⟨rfl, st.body.agrees, rfl, (by rw [effectiveConfigFacts_sendFacts q.live hSendFacts]),
      earlier.map Prod.snd, packet, later.map Prod.snd, allPending, rfl, rfl, notFailed, allowed,
      (by simp [q', tagged']), ?_⟩
    dsimp only [q', tagged']
    rw [← noErrors, List.map_append]
  obtain ⟨ab, answerEq, reading, answer⟩ : ∃ ab, answerOf false notLocal = .Up ab ∧
      udpPullReading.up (.record ab) (.inl (.result (.send (.refused why)))) ∧
      ((.Up ab = (.Up (.Sent (.Refused .DoesNotFit)) : layer.Pulled Ab) ∧ why = .doesNotFit) ∨
       (.Up ab = (.Up (.Sent (.Refused .SourceNotLocal)) : layer.Pulled Ab) ∧ why = .sourceNotLocal)) := by
    rcases reason with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
  have run' := Rfc.Runs.snoc st.run step
  have kept' : Kept (retainedUdpForm facts₀ c₀) udpPullReading
      (l ++ [coldWildcardOrdinaryRefusal c₀ q packet why]) (h ++ pulled (.Up ab)) :=
    kept_append_retained_events st.kept ⟨q', run'⟩ rfl rfl (.cons reading .nil) .nil
  have body := st.body.drop_head (ups' := ups (projectUdpHistory (h ++ pulled (.Up ab))))
    noError inside row queue taken ⟨.refl _, fun t ht => .inl ht, behind⟩
    (tagged' := tagged')
    (fun e he => by
      rw [split]
      rcases List.mem_append.mp he with hl | hr
      · exact List.mem_append_left _ hl
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr))
    (fun j => by
      rw [pendingAtRow_drop_head split noEarlier, top]
      by_cases e : j = i
      · subst e; rfl
      · rw [ite_eq_right e, ite_eq_right e])
    (fun j => by rw [projectUdpHistory_append, ups_append]; exact handlePort_append _ _ _)
  refine ⟨.Up ab, u', answerEq ▸ taken.refused _ now verdict,
    .ordinaryRefused i s1 earlier later packet why q' answer select split noEarlier behind
      (taken.dropped laws select inside row queue.view send) rfl rfl
      ⟨run', kept', Or.inl ?_, body, fun _ p hp => st.slotSound noErrors p ?_⟩⟩
  · rw [taken.frame]; exact noError
  · rw [allPending]
    rw [show q'.res.pending = earlier.map Prod.snd ++ later.map Prod.snd by simp [q', tagged']] at hp
    rcases List.mem_append.mp hp with hl | hr
    · exact List.mem_append_left _ hl
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)

/-- The native verdict on a wildcard at the head of its row: it goes to `prepare`,
waits for a source while it fits, or does not fit. -/
theorem ColdWildcardEntryMatch.head_verdict {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : UdpState} {i : Usize} {m : Meta} {occ : ColdWildcardOccurrence} {check : SourceCheck}
    {pay : List U8} (entry : ColdWildcardEntryMatch occ check pay m)
    (hCheck : check = .Unchecked ∨ check = .Held)
    (config : SimConfig mem c s.source4 s.source6 s.size4_max s.size6_max s.addresses s.send_error s.send_error_at)
    (first : Udp.first mem s i = ok (some m)) :
    ∃ b, udpHeadSendable mem s m = ok b ∧ (b = false →
      (check = .Unchecked ∧ coldWildcardNoSource occ.family s.source4 s.source6 ∧
        ∃ notLocal, Verdict mem s i false true notLocal) ∨
      (fits_family m.remote m.len s.size4_max s.size6_max = ok false ∧
        Verdict mem s i false false false)) := by
  have copied := (first_copy_ok mem _ _ _).mpr first
  have named := coldWildcard_not_bootstrap_unspecified (mem := mem) s.bootstrap entry hCheck
  have family : coldWildcardFamilyMatches occ.family m.remote := entry.remoteEq ▸ occ.remoteOk
  have sourceOk : source_ok m.local m.remote s.source4 s.source6 =
      ok (coldWildcardFallbackOk occ.family s.source4 s.source6) := by
    rw [entry.localEq]; exact coldWildcard_source_ok family _ _
  obtain ⟨b, sendable, sendableIff⟩ := sendable_spec mem s m
  refine ⟨b, by simp [udpHeadSendable, named, sendable], ?_⟩
  rintro rfl
  obtain ⟨fit, fits, _⟩ := fits_family_ok m.remote m.len s.size4_max s.size6_max
  obtain ⟨waits, awaits, unfitWaits, noSourceWaits⟩ :=
    coldWildcard_awaits_source mem s entry.localEq family fits
  cases fit with
  | true =>
    have noFallback : coldWildcardFallbackOk occ.family s.source4 s.source6 = false := by
      by_contra yes
      exact Bool.false_ne_true (sendableIff.mpr ⟨Or.inr (by rw [sourceOk, Bool.not_eq_false _ |>.mp yes]), fits⟩)
    have unchecked : check = .Unchecked := by
      rcases hCheck with e | rfl
      · exact e
      · exact (Bool.false_ne_true (sendableIff.mpr ⟨Or.inl (by simp [entry.entryEq, checkedOf]), fits⟩)).elim
    have noSource : coldWildcardNoSource occ.family s.source4 s.source6 := by
      rw [config.source4, config.source6] at noFallback ⊢
      exact coldWildcardNoSource_of_no_fallback config.cfg_ok noFallback
    obtain rfl := noSourceWaits noSource
    have held : Udp.held_source mem s m = ok false := by
      unfold Udp.held_source
      rw [entry.localEq, entry.remoteEq, coldWildcard_same_family occ.remoteOk, bind_ok,
        UdpEffect.check_eq config.addresses, coldWildcard_checkOf_eq, noFallback, bind_ok,
        ← entry.remoteEq, fits]
      simp
    exact .inl ⟨unchecked, noSource, _, .specified copied named held awaits fits⟩
  | false =>
    obtain rfl := unfitWaits rfl
    have held := held_source_false_of_unfit mem s m _ config.addresses fits
    exact .inr ⟨fits, by simpa using Verdict.specified copied named held awaits fits⟩

/-- The chosen head is a tracked wildcard: native code leaves it, defers its row,
or drops and reports it. -/
theorem ColdWildcardManyTableState.pull_tracked_head {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk (uRowsMh mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n i : Usize} {u s1 : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {wcLog : List ColdWildcardEvent} {now : U64} {sock : Socket U P} {m : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8}
    (st : ColdWildcardManyTableState mem c₀ facts₀ n s1 l h q tagged (tracked.map (·.settled)) none wcLog)
    (noError : s1.send_error = none) (select : UdpSelectRun mem n u now s1 (some i))
    (row : (uRowsMh mem).row s1.rows i = ok (some sock))
    (queue : ColdWildcardManyTxQueue mem (cfgWithLive c₀ q.live) q.res.udp.host.ports
      q.res.udp.host.bootstrap (tracked.map (·.settled)) i sock.tx (pendingAtRow i tagged) (m :: rest) met pay)
    (first : Udp.first mem s1 i = ok (some m)) (top : coldWildcardAt (tracked.map (·.settled)) i 0 = true) :
    ∃ b, udpHeadSendable mem s1 m = ok b ∧
      (b = false → ∃ p u', Udp.unsendable mem s1 i now = ok (p, u') ∧
        ColdWildcardManyPullOutcome mem c₀ facts₀ n u u' l h q tagged (tracked.map (·.settled)) wcLog now p) := by
  have config := st.body.config
  have e4 : s1.source4 = u.source4 := by rw [select.frame]
  have e6 : s1.source6 = u.source6 := by rw [select.frame]
  have z4 : s1.size4_max = u.size4_max := by rw [select.frame]
  have z6 : s1.size6_max = u.size6_max := by rw [select.frame]
  obtain ⟨t, ht, rfl, head⟩ := coldWildcardAt_iff.mp top
  obtain ⟨inside, _⟩ := st.body.present t ht
  obtain ⟨m', check, hGet, hCheck, entry⟩ := queue.wildcards t ht rfl
  rw [head, List.getElem?_cons_zero] at hGet
  obtain rfl := Option.some.inj hGet
  obtain ⟨b, sendable, refused⟩ :=
    entry.head_verdict (ColdWildcardPhase.queuedCheck_cases hCheck) config first
  refine ⟨b, sendable, fun hb => ?_⟩
  rcases refused hb with ⟨rfl, noSource, _, verdict⟩ | ⟨unfit, verdict⟩
  · have unchecked : t.phase = .unchecked := by
      cases hp : t.phase <;> simp_all [ColdWildcardPhase.queuedCheck]
    obtain ⟨u', defer, frame, count, rows, chosen, deferral⟩ :=
      udp_deferred_chosen_run laws st.body.count inside row now
    have st' := st.with_deferrals laws frame count rows
    have twice : (tracked.map (·.settled)).map (·.settled) = tracked.map (·.settled) := by
      rw [List.map_map]
      refine List.map_congr_left fun w _ => ?_
      obtain ⟨_, _, phase⟩ := w
      cases phase <;> rfl
    rw [twice] at st'
    exact ⟨.Nothing, u', unsendable_of_run mem (.deferred verdict defer),
      .waiting t s1 rfl select ht head unchecked (e4 ▸ e6 ▸ noSource) (select.frame.trans frame) chosen
        deferral (fun j hj => (select.rows j hj).trans (rows j hj)) st'⟩
  · obtain ⟨before, after, split⟩ := List.append_of_mem ht
    have ordered := st.body.ordered
    rw [split] at ordered
    obtain ⟨_, orderedTail, across⟩ := List.pairwise_append.mp ordered
    have others : ∀ w ∈ before, w.occ.slot ≠ t.occ.slot := fun w hw e => by
      have := across w hw t List.mem_cons_self e; omega
    have behind : ∀ w ∈ after, w.occ.slot = t.occ.slot → 0 < w.pos := fun w hw e => by
      have := (List.pairwise_cons.mp orderedTail).1 w hw e.symm; omega
    obtain ⟨u', sock', rest', met', taken⟩ := udp_head_taken hM laws config.addresses row queue.view
    rw [config.source4, config.source6] at taken
    have left : ColdWildcardLeft (tracked.map (·.settled)) (before ++ after) t.occ.slot := by
      rw [split]
      refine ⟨List.Sublist.append_left (List.sublist_cons_self _ _) _, fun w hw => ?_, fun w hw e => ?_⟩
      · rcases List.mem_append.mp hw with hl | hr
        · exact .inl (List.mem_append_left _ hl)
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact .inr ⟨rfl, head⟩
          · exact .inl (List.mem_append_right _ hr)
      · rcases List.mem_append.mp hw with hl | hr
        · exact (others w hl e).elim
        · exact behind w hr e
    have body := st.body.drop_head (ups' := ups (projectUdpHistory h)) noError inside row queue taken left
      (tagged' := tagged) (fun _ he => he)
      (fun j => by
        rw [top]
        by_cases e : j = t.occ.slot
        · subst e; simp
        · rw [ite_eq_right e])
      (fun _ => rfl)
    -- The ordinary run is the same: nothing of it was dropped.
    let sending := (tagged.map Prod.snd).map Udp.Host.PendingSend.taken
    let udp : Udp.Host.Run := { q.res.udp with sending := sending, errors := [] }
    have sameRun : (⟨udp, tagged.map Prod.snd⟩ : Udp.Host.RunWithResolution) = q.res := by
      have errs : q.res.udp.errors = [] := by
        have errs := st.body.report; unfold ColdWildcardManyReport at errs; rw [noError] at errs; exact errs
      have agrees : q.res.pending.map Udp.Host.PendingSend.taken = q.res.udp.sending := st.body.agrees
      dsimp only [udp, sending]
      rw [st.body.queueMap, agrees, ← errs]
    rw [sameRun] at body
    refine ⟨.Up (.Sent (.Refused .DoesNotFit)), u', taken.refused _ now verdict,
      .wildcardRefused t s1 before after rfl select split head others behind (fun len lenEq => ?_)
        (taken.dropped laws select inside row queue.view ⟨check, hCheck, entry⟩)
        ⟨st.run, st.kept, Or.inl ?_, body, st.slotSound⟩⟩
    · rw [← z4, ← z6, ← entry.remoteEq,
        show len = m.len from UScalar.eq_of_val_eq (lenEq.trans entry.lenEq.symm)]
      exact unfit
    · rw [taken.frame]; exact noError

end ColdWildcardManyPullHeads

#print axioms ColdWildcardManyTableState.with_deferrals
#print axioms UdpHeadTaken.dropped
#print axioms ColdWildcardManyTableState.pull_ordinary_head
#print axioms ColdWildcardEntryMatch.head_verdict
#print axioms ColdWildcardManyTableState.pull_tracked_head

end StackGlue.Poll
