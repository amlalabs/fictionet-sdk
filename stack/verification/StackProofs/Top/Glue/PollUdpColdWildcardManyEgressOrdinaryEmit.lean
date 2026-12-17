import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryEmitNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinarySelected
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressState
import StackProofs.Top.Glue.PollUdpRetainedBundleSelect

/-! # Native `emit` of an ordinary send, next to queued cold wildcards

The chosen send leaves its row and the ordinary run. Every tracked wildcard stays,
in order; those on that row move up one index. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The first packet of a row splits the list in one way. -/
private theorem first_at_row_unique {i : Usize} {packet packet' : Udp.Host.PendingSend}
    {earlier earlier' later later' : List (Usize × Udp.Host.PendingSend)}
    (same_ : earlier ++ (i, packet) :: later = earlier' ++ (i, packet') :: later')
    (first : pendingAtRow i earlier = []) (first' : pendingAtRow i earlier' = []) :
    earlier = earlier' ∧ packet = packet' ∧ later = later' := by
  induction earlier generalizing earlier' with
  | nil =>
    cases earlier' with
    | nil => simpa using same_
    | cons e es =>
      obtain ⟨rfl, _⟩ := List.cons.inj same_
      simp [pendingAtRow] at first'
  | cons e es ih =>
    cases earlier' with
    | nil =>
      obtain ⟨rfl, _⟩ := List.cons.inj same_
      simp [pendingAtRow] at first
    | cons e' es' =>
      obtain ⟨rfl, rest⟩ := List.cons.inj same_
      have tail : ∀ {xs : List (Usize × Udp.Host.PendingSend)}, pendingAtRow i (e :: xs) = [] →
          pendingAtRow i xs = [] := by
        intro xs h
        unfold pendingAtRow at h ⊢
        rw [List.filterMap_cons] at h
        split at h
        · exact h
        · cases h
      obtain ⟨rfl, same2⟩ := ih rest (tail first) (tail first')
      exact ⟨rfl, same2⟩

/-- The tracked list after an ordinary first entry left row `i`: nothing goes. -/
theorem coldWildcardAfterDrops_ordinary {i : Usize} {tracked : List ColdWildcardTracked}
    (behind : ∀ t ∈ tracked, t.occ.slot = i → 0 < t.pos) :
    coldWildcardAfterDrops (coldWildcardOneGone i) tracked = tracked.map (·.behindHead i) := by
  unfold coldWildcardAfterDrops
  rw [← List.filterMap_eq_map]
  refine List.filterMap_congr fun t ht => ?_
  unfold ColdWildcardTracked.behindHead coldWildcardOneGone
  by_cases h : t.occ.slot = i
  · have := behind t ht h
    simp [h, show ¬ t.pos < 1 by omega]
  · simp [h]

section ColdWildcardOrdinaryEmit

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The run after one ordinary send left: `tagged'` is still queued. -/
abbrev udpRunSent (q : RunWithConfig) (tagged' : List (Usize × Udp.Host.PendingSend)) : RunWithConfig :=
  { res := coldWildcardRunWith q.res tagged' (q.res.udp.host.sent + 1) [], live := q.live }

theorem coldWildcardMany_emit_ordinary_state {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {out wire : Slice U8}
    (st : ColdWildcardManyTableState mem c₀ facts₀ n s l h q tagged tracked refusal wcLog)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (ready : RetainedReady mem s n header) (ordinary : coldWildcardAt tracked s.chosen 0 = false)
    (size : out.length = header.len.val) (run : udpEmit mem s now out = ok (s', wire)) :
    refusal = none ∧ (∀ t ∈ tracked, t.occ.slot = s.chosen → 0 < t.pos) ∧
    ∃ earlier packet later src addrs sent,
      ColdWildcardOrdinarySelected mem c₀ s q tagged earlier later packet src addrs sent header ∧
      UdpHeadEmitted mem s s' (udpDatagramOf packet) addrs wire ∧
      downRel (.unit header.requested wire.val) (.send sent) ∧
      ColdWildcardManyTableState mem c₀ facts₀ n s'
        (l ++ [.retainedSend (udpSendFactsAt c₀ q packet) packet.request src sent])
        (h ++ [.down (.unit header.requested wire.val)])
        (udpRunSent q (earlier ++ later)) (earlier ++ later)
        (tracked.map (·.behindHead s.chosen)) none wcLog := by
  have b := st.body
  obtain ⟨rfl, earlier, packet, behind, src, addrs, sent, sel⟩ := st.ordinary_selected ready ordinary
  obtain ⟨sock, m, rest, met, pay, hRow, view, status, entry⟩ := sel.entry
  obtain ⟨o, hEntry, hPort, _⟩ := entry.outbound
  have noError := ready.ready.1
  have lt : s.chosen.val < n.val := (b.tagPresent _ (by
    rw [sel.split]; exact List.mem_append_right _ List.mem_cons_self)).1
  have queued : packet ∈ q.res.pending := by
    rw [← b.queueMap, sel.split, List.map_append, List.map_cons]
    exact List.mem_append_right _ List.mem_cons_self
  have wait : ∀ a, m.remote = .V4 a → sock.wait_v6 = .None := by
    intro a hRemote
    have isV4 : packet.request.destination.isV4 = true := by rw [← entry.destination, hRemote]; rfl
    rw [ipv4SendsReady_of_retained_run st.run packet queued isV4] at status
    generalize sock.wait_v6 = w at status ⊢
    cases status; rfl
  obtain ⟨_, _, hEmit, emitted⟩ := udp_emit_head (now := now) storage.rows b.count b.boot.mode b.bootstrapMode
    ready.ready hRow view hEntry wait sel.sameIp size
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (run.symm.trans hEmit))
  rw [show (⟨o.srcPort.val, m.port.val, octs (octetsOf pay.val m)⟩ : Udp.Datagram) = udpDatagramOf packet by
    rw [hPort, entry.dst_port, entry.data]] at emitted
  have down := sel.unit wire.val emitted.layout
  have behindHead : ∀ t ∈ tracked, t.occ.slot = s.chosen → 0 < t.pos := fun t ht hSlot =>
    Nat.pos_of_ne_zero fun hPos => by
      have found := coldWildcardAt_iff.mpr ⟨t, ht, hSlot, hPos⟩
      rw [ordinary] at found; cases found
  refine ⟨rfl, behindHead, earlier, packet, behind, src, addrs, sent, sel, emitted, down, ?_⟩
  -- The table without the entry that left.
  obtain ⟨es1, met1, pay1, tx⟩ := (b.fifo _ sock lt hRow).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det view tx.view
  obtain ⟨sock0, tx', m0, rest0, met0, pay0, hRow0, hAt, view0, _, view'⟩ := emitted.row
  obtain rfl := Option.some.inj (Library.ok_inj (hRow0.symm.trans hRow))
  obtain ⟨sameEntries, rfl, rfl⟩ := view_det view0 view
  obtain ⟨rfl, rfl⟩ := List.cons.inj sameEntries
  have left : UdpRefuseHead mem s { s with rows := s'.rows } s.chosen sock0 rest0 met0 pay0 tx' :=
    ⟨rfl, view', emitted.count, hAt, emitted.other⟩
  obtain ⟨earlier', packet', behind', split', first', _, _, taken⟩ :=
    b.pop_ordinary lt hRow tx ordinary left none s.send_error_at (q.res.udp.host.sent + 1) [] rfl
      (Nat.zero_le _) (Or.inl rfl) (Or.inl noError.symm)
  obtain ⟨rfl, rfl, rfl⟩ := first_at_row_unique (split'.symm.trans sel.split) first' sel.first
  rw [coldWildcardAfterDrops_ordinary behindHead] at taken
  have sameState : ({ s with rows := s'.rows, send_error := none } : Udp UM U P Rows Addr) =
      { s with rows := s'.rows } := by rw [← noError]
  dsimp only at taken
  rw [sameState] at taken
  have phases : ∀ t ∈ tracked.map (·.behindHead s.chosen),
      t.QueuedPhase (cfgWithLive c₀ q.live) core.num.Usize.MAX s.send_error := fun t ht => by
    have old := taken.queuedPhase t ht
    obtain ⟨t0, h0, rfl⟩ := List.mem_map.mp ht
    have samePhase : (t0.behindHead s.chosen).phase = t0.phase := by
      unfold ColdWildcardTracked.behindHead; split <;> rfl
    have prior := b.queuedPhase t0 h0
    unfold ColdWildcardTracked.QueuedPhase at old prior ⊢
    rw [samePhase] at old ⊢
    cases hP : t0.phase with
    | prepared _ =>
      rw [hP] at prior
      have := behindHead t0 h0 prior.2.1.symm
      omega
    | _ => rw [hP] at old; exact old
  have same_ : ∀ ts : List ColdWildcardTracked, List.Forall₂ ColdWildcardTracked.SameEntry ts ts := fun ts => by
    induction ts with
    | nil => exact .nil
    | cons t ts ih => exact .cons (.refl t) ih
  have noErrors : q.res.udp.errors = [] := by
    have := b.report; rw [ColdWildcardManyReport, noError] at this; exact this
  have step : RetainedUdpEvent.step facts₀ c₀ q
      (.retainedSend (udpSendFactsAt c₀ q packet') packet'.request src sent)
      (udpRunSent q (earlier' ++ behind')) :=
    ⟨rfl, b.agrees, rfl, by rw [effectiveConfigFacts_sendFacts q.live sendFacts],
      earlier'.map Prod.snd, packet', behind'.map Prod.snd,
      by rw [← b.queueMap, sel.split, List.map_append, List.map_cons],
      sel.source, sel.live, sel.notFailed, sel.allowed, List.map_append,
      by simp [noErrors]⟩
  have run' := Rfc.Runs.snoc st.run step
  refine ⟨run', kept_append_retained_events st.kept ⟨_, run'⟩ rfl rfl .nil
    (.cons ((udpReading_down_iff (.unit header.requested wire.val) (.send sent)).2 down) .nil), ?_, ?_, ?_⟩
  · rw [emitted.frame]; exact Or.inl noError
  · rw [emitted.frame]
    refine (taken.with_selection (same_ _) phases).with_ups fun i => ?_
    rw [projectUdpHistory_append, ups_append]
    change handlePort (ups (projectUdpHistory h) ++ []) _ = _
    rw [List.append_nil]
  · intro _ p hp
    refine st.slotSound noErrors p ?_
    rw [← b.queueMap, sel.split]
    change p ∈ (earlier' ++ behind').map Prod.snd at hp
    rw [List.map_append] at hp
    rw [List.map_append, List.map_cons]
    exact (List.mem_append.mp hp).elim (List.mem_append_left _)
      fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)

end ColdWildcardOrdinaryEmit

#print axioms coldWildcardAfterDrops_ordinary
#print axioms coldWildcardMany_emit_ordinary_state

end StackGlue.Poll
