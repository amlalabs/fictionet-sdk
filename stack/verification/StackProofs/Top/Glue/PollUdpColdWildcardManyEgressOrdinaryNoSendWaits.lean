import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryNoSendMark
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinarySelected
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendWait
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendNative

/-! # An ordinary IPv6 send waits for its next hop, next to queued cold wildcards

Native `waiting_for_v6` stores the lookup on the chosen row, and `deferred` then
puts the row off. The ordinary run records that the packet waits for that lookup.
The packet stays first on its row, and every tracked wildcard keeps its index. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The ordinary run starts to wait for the lookup `hop`. -/
abbrev udpWaitingEvent (hop : U64) : RetainedUdpEvent :=
  .configured (.pull (.base (.notice (.waiting hop.val))))

/-- The run with the packets `tagged'` queued, one of them now waiting. -/
abbrev udpRunWaiting (q : RunWithConfig) (tagged' : List (Usize × Udp.Host.PendingSend)) : RunWithConfig :=
  { res := { q.res with pending := tagged'.map Prod.snd }, live := q.live }

section ColdWildcardOrdinaryWaits

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsOw (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- A queued wildcard whose row keeps its native send queue: it is still the entry
at its index, with the same fields and octets. Its row may have started to wait. -/
def ColdWildcardTracked.KeptQueued (mem : memory.Memory UM U P Rows Addr) (before after : Rows)
    (t : ColdWildcardTracked) : Prop :=
  ∃ old new es met m check, ∃ pay : Slice U8,
    (uRowsOw mem).row before t.occ.slot = ok (some old) ∧
    (uRowsOw mem).row after t.occ.slot = ok (some new) ∧ new.tx = old.tx ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      new.tx es met pay ∧
    es[t.pos]? = some m ∧ t.phase.queuedCheck = some check ∧ ColdWildcardEntryMatch t.occ check pay.val m

theorem coldWildcardMany_waits_ordinary_state {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s marked s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now hop : U64}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (st : ColdWildcardManyTableState mem c₀ facts₀ n s l h q tagged tracked refusal wcLog)
    (ready : RetainedReady mem s n header) (ordinary : coldWildcardAt tracked s.chosen 0 = false)
    (ipv6 : ∃ address, header.requested.destination = .V6 address)
    (waiting : udpWaitingV6 mem s hop = ok marked) (deferred : udpDeferred mem marked now = ok s') :
    refusal = none ∧ (∀ t ∈ tracked, t.KeptQueued mem s.rows s'.rows) ∧
    (∃ sock d, (uRowsOw mem).row s.rows s.chosen = ok (some sock) ∧
      (uRowsOw mem).row s'.rows s.chosen =
        ok (some { sock with wait_v6 := .Resolving hop, deferred := d })) ∧
    ∃ earlier packet later src addrs sent,
      ColdWildcardOrdinarySelected mem c₀ s q tagged earlier later packet src addrs sent header ∧
      ColdWildcardManyTableState mem c₀ facts₀ n s' (l ++ [udpWaitingEvent hop])
        (h ++ [.waiting hop.val, .deferred (callTime now)])
        (udpRunWaiting q (earlier ++ (s.chosen, udpPacketWaiting packet hop) :: later))
        (earlier ++ (s.chosen, udpPacketWaiting packet hop) :: later) (tracked.map (·.settled)) none wcLog := by
  have laws := udpRowsOkOfLawful storage.rows
  have b := st.body
  obtain ⟨rfl, earlier, packet, later, src, addrs, sent, sel⟩ := st.ordinary_selected ready ordinary
  obtain ⟨sock, m, rest, met, pay, hRow, view, _, entry⟩ := sel.entry
  have noError := ready.ready.1
  have inside : s.chosen.val < n.val := (b.tagPresent _ (by
    rw [sel.split]; exact List.mem_append_right _ List.mem_cons_self)).1
  have queued : sock.tx.len ≠ 0#usize := fun h0 => by have := view.len; rw [h0] at this; simp at this
  -- The packet goes to an IPv6 address.
  have family : packet.request.destination.isV4 = false := by
    obtain ⟨_, i, sock', _, _, m', _, _, _, hChosen, _, hRow', view', _, _, hRequest, _⟩ := ready.ready
    subst hChosen
    obtain rfl := Option.some.inj (Library.ok_inj (hRow.symm.trans hRow'))
    obtain ⟨sameEntries, rfl, rfl⟩ := view_det view view'
    obtain ⟨rfl, rfl⟩ := List.cons.inj sameEntries
    obtain ⟨address, destination⟩ := ipv6
    rw [← entry.destination, ← (send_of_addresses hRequest).2, destination]; rfl
  obtain ⟨_, again, effect⟩ := waiting_for_v6_effect mem laws s hop
  rw [Library.ok_inj (again.symm.trans waiting)] at effect
  obtain ⟨_, absent⟩ | ⟨sock', hRow', fields, count, reads⟩ := effect
  · rw [hRow] at absent; cases Library.ok_inj absent
  obtain rfl := Option.some.inj (Library.ok_inj (hRow.symm.trans hRow'))
  have atRow : (uRowsOw mem).row marked.rows s.chosen = ok (some { sock with wait_v6 := .Resolving hop }) := by
    rw [reads, ite_eq_left rfl, ite_eq_right queued]
  have other : ∀ j, j ≠ s.chosen → (uRowsOw mem).row marked.rows j = (uRowsOw mem).row s.rows j :=
    fun j hj => by rw [reads, ite_eq_right hj]
  have sameChosen : marked.chosen = s.chosen := by rw [fields]
  have step : RetainedUdpEvent.step facts₀ c₀ q (udpWaitingEvent hop)
      (udpRunWaiting q (earlier ++ (s.chosen, udpPacketWaiting packet hop) :: later)) := by
    have recorded : Udp.Host.ResolutionStep q.res.pending (.waiting hop.val)
        ((earlier ++ (s.chosen, udpPacketWaiting packet hop) :: later).map Prod.snd) := by
      rw [← b.queueMap, sel.split, List.map_append, List.map_append, List.map_cons, List.map_cons]
      exact .waiting (.wait _ _ packet family)
    exact ⟨rfl, b.agrees, recorded.keeps_taken.trans b.agrees, rfl, recorded⟩
  have run' := Rfc.Runs.snoc st.run step
  have body := b
  rw [sel.split] at body
  have marks := body.mark_waiting (hop := hop) sel.first ordinary hRow queued count atRow other
  rw [← fields] at marks
  have next : ColdWildcardManyTableState mem c₀ facts₀ n marked (l ++ [udpWaitingEvent hop])
      (h ++ [.waiting hop.val]) (udpRunWaiting q (earlier ++ (s.chosen, udpPacketWaiting packet hop) :: later))
      (earlier ++ (s.chosen, udpPacketWaiting packet hop) :: later) tracked none wcLog := by
    refine ⟨run', kept_append_retained_base_events (events := [.notice (.waiting hop.val)]) st.kept
      ⟨_, run'⟩ rfl rfl .nil .nil, by rw [fields]; exact Or.inl noError, marks.with_ups fun i => ?_,
      st.slotSound.waiting step.2⟩
    rw [projectUdpHistory_append, ups_append]
    change handlePort (ups (projectUdpHistory h) ++ []) _ = _
    rw [List.append_nil]
  -- `deferred` marks the row and forgets the choice.
  have put := udp_deferred_row_of_run laws next.body.count (by rw [sameChosen]; exact inside) deferred
  rw [sameChosen] at put
  have rows : ∀ j, ∃ d : Socket U P → Bool, ∀ sk, (uRowsOw mem).row marked.rows j = ok (some sk) →
      (uRowsOw mem).row s'.rows j = ok (some { sk with deferred := d sk }) := fun j => by
    by_cases hj : j = s.chosen
    · subst hj
      by_cases early : now < core.num.U64.MAX
      · exact ⟨fun _ => true, fun sk h => (put.marked early).2.2 sk h⟩
      · rw [put.idle early]; exact ⟨fun sk => sk.deferred, fun _ h => h⟩
    · exact ⟨fun sk => sk.deferred, fun _ h => (put.other j hj).trans h⟩
  have frame : UdpPullFrame marked s' := by
    unfold UdpPullFrame
    by_cases early : now < core.num.U64.MAX
    · have f := (put.marked early).1
      generalize s'.rows = r at f ⊢
      generalize s'.turn = t at f ⊢
      subst f; rfl
    · rw [put.idle early]
  have final := next.with_deferrals laws frame put.count fun j _ =>
    ⟨fun absent => by
      by_cases hj : j = s.chosen
      · subst hj; rw [atRow] at absent; cases Library.ok_inj absent
      · exact (put.other j hj).trans absent,
     fun sk h => let ⟨d, hd⟩ := rows j; ⟨d sk, hd sk h⟩⟩
  refine ⟨rfl, fun t ht => ?_, ?_, earlier, packet, later, src, addrs, sent, sel, final.run, ?_,
    final.notUnfit, final.body.with_ups fun i => ?_, final.slotSound⟩
  · obtain ⟨ltT, old, hOld⟩ := b.present t ht
    obtain ⟨es, metT, payT, txT⟩ := (b.fifo _ old ltT hOld).tx
    obtain ⟨mT, check, at_, checked, entryT⟩ := txT.wildcards t ht rfl
    obtain ⟨d, hd⟩ := rows t.occ.slot
    by_cases hSlot : t.occ.slot = s.chosen
    · obtain rfl := Option.some.inj (Library.ok_inj (hRow.symm.trans (hSlot ▸ hOld)))
      exact ⟨_, _, es, metT, mT, check, payT, hOld,
        hd { sock with wait_v6 := .Resolving hop } (by rw [hSlot]; exact atRow), rfl, txT.view, at_, checked, entryT⟩
    · exact ⟨_, _, es, metT, mT, check, payT, hOld, hd _ ((other _ hSlot).trans hOld), rfl, txT.view, at_,
        checked, entryT⟩
  · obtain ⟨d, hd⟩ := rows s.chosen
    exact ⟨sock, _, hRow, hd _ atRow⟩
  · have allowed : (retainedUdpForm facts₀ c₀).Allowed ((l ++ [udpWaitingEvent hop]) ++ []) := by
      simpa only [List.append_nil] using next.kept.allowed
    simpa only [List.append_nil, List.append_assoc, List.singleton_append] using
      kept_append_retained_events (step := [.deferred (callTime now)]) (events := []) next.kept allowed
        rfl rfl .nil .nil
  · rw [show h ++ [.waiting hop.val, .deferred (callTime now)] =
      (h ++ [.waiting hop.val]) ++ [.deferred (callTime now)] by simp, projectUdpHistory_append, ups_append]
    change handlePort (ups (projectUdpHistory (h ++ [.waiting hop.val])) ++ []) _ = _
    rw [List.append_nil]

end ColdWildcardOrdinaryWaits

#print axioms coldWildcardMany_waits_ordinary_state

end StackGlue.Poll
