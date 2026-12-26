import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedMark

/-! # Frame: the first ordinary packet of one row starts to wait for an IPv6 lookup

Row `i` stores the lookup, and its first ordinary packet is waiting for it in the
run. Every queue stays, and so does every tracked wildcard. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardOrdinaryMark

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsOm (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `packet` waiting for the lookup `hop`. -/
abbrev udpPacketWaiting (packet : Udp.Host.PendingSend) (hop : U128) : Udp.Host.PendingSend :=
  { packet with resolution := .waiting hop.val }

theorem ColdWildcardManyBody.mark_waiting {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n i : Usize}
    {earlier later : List (Usize × Udp.Host.PendingSend)} {packet : Udp.Host.PendingSend}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {sock : Socket U P} {rows' : Rows} {hop : U128}
    (b : ColdWildcardManyBody mem c s q ups n (earlier ++ (i, packet) :: later) tracked refusal)
    (first : pendingAtRow i earlier = []) (ordinary : coldWildcardAt tracked i 0 = false)
    (hRow : (uRowsOm mem).row s.rows i = ok (some sock)) (queued : sock.tx.len ≠ 0#usize)
    (hCount : (uRowsOm mem).count rows' = (uRowsOm mem).count s.rows)
    (hAt : (uRowsOm mem).row rows' i = ok (some { sock with wait_v6 := .Resolving hop }))
    (hOther : ∀ j, j ≠ i → (uRowsOm mem).row rows' j = (uRowsOm mem).row s.rows j) :
    ColdWildcardManyBody mem c { s with rows := rows' }
      { q with pending := (earlier ++ (i, udpPacketWaiting packet hop) :: later).map Prod.snd } ups n
      (earlier ++ (i, udpPacketWaiting packet hop) :: later) tracked refusal := by
  let waiting : Socket U P := { sock with wait_v6 := .Resolving hop }
  have inside : i.val < n.val := (b.tagPresent _ (List.mem_append_right _ List.mem_cons_self)).1
  have hCount' : (uRowsOm mem).count rows' = ok n := hCount.trans b.count
  have hRows : ∀ j, (uRowsOm mem).row rows' j =
      if j = i then ok (some waiting) else (uRowsOm mem).row s.rows j := fun j => by
    by_cases h : j = i
    · subst h; simpa using hAt
    · simpa [h] using hOther j h
  have hCases : ∀ {j sk}, (uRowsOm mem).row rows' j = ok (some sk) →
      (j = i ∧ sk = waiting) ∨ (j ≠ i ∧ (uRowsOm mem).row s.rows j = ok (some sk)) := by
    intro j sk hR
    rw [hRows] at hR
    by_cases h : j = i
    · rw [ite_eq_left h] at hR; exact Or.inl ⟨h, (Option.some.inj (Library.ok_inj hR)).symm⟩
    · rw [ite_eq_right h] at hR; exact Or.inr ⟨h, hR⟩
  have hLive : ∀ {j}, (∃ sk, (uRowsOm mem).row s.rows j = ok (some sk)) →
      ∃ sk, (uRowsOm mem).row rows' j = ok (some sk) := by
    intro j old
    rw [hRows]; split
    · exact ⟨_, rfl⟩
    · exact old
  have atRow : pendingAtRow i (earlier ++ (i, udpPacketWaiting packet hop) :: later) =
      udpPacketWaiting packet hop :: pendingAtRow i later := by
    unfold pendingAtRow at first ⊢
    rw [List.filterMap_append, first, List.filterMap_cons]; simp
  have atRowOld : pendingAtRow i (earlier ++ (i, packet) :: later) = packet :: pendingAtRow i later := by
    unfold pendingAtRow at first ⊢
    rw [List.filterMap_append, first, List.filterMap_cons]; simp
  have atOther : ∀ {j}, j ≠ i → pendingAtRow j (earlier ++ (i, udpPacketWaiting packet hop) :: later) =
      pendingAtRow j (earlier ++ (i, packet) :: later) := fun h => by
    simp [pendingAtRow, List.filterMap_append, Ne.symm h]
  have tags : ∀ e ∈ earlier ++ (i, udpPacketWaiting packet hop) :: later, e.1.val < n.val ∧
      ∃ sk, (uRowsOm mem).row rows' e.1 = ok (some sk) := by
    intro e he
    have old : e.1.val < n.val ∧ ∃ sk, (uRowsOm mem).row s.rows e.1 = ok (some sk) := by
      rcases List.mem_append.mp he with h | h
      · exact b.tagPresent e (List.mem_append_left _ h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨inside, sock, hRow⟩
        · exact b.tagPresent e (List.mem_append_right _ (List.mem_cons_of_mem _ h))
    exact ⟨old.1, hLive old.2⟩
  have agrees : ((earlier ++ (i, udpPacketWaiting packet hop) :: later).map Prod.snd).map
      Udp.Host.PendingSend.taken = q.udp.sending := by
    refine Eq.trans ?_ b.agrees
    rw [← b.queueMap]
    simp [Udp.Host.PendingSend.taken]
  exact
    { b with
      count := hCount'
      slots := (udpSlotCount_replace (uRowsOm mem) b.count hCount' fun j _ => by
        rw [hRows]; split
        · rename_i h; subst h; exact ⟨fun _ => ⟨sock, hRow⟩, fun _ => ⟨_, rfl⟩⟩
        · exact Iff.rfl).trans b.slots
      ports := fun p => by
        rw [b.ports p]
        constructor
        · rintro ⟨j, sj, hb, rfl⟩
          by_cases h : j = i
          · subst h
            obtain rfl := Option.some.inj (Library.ok_inj (hb.row.symm.trans hRow))
            exact ⟨j, waiting, ⟨hb.lt, hAt, hb.bound⟩, rfl⟩
          · exact ⟨j, sj, { hb with row := (hOther j h).trans hb.row }, rfl⟩
        · rintro ⟨j, sj, hb, rfl⟩
          rcases hCases hb.row with ⟨rfl, rfl⟩ | ⟨_, old⟩
          · exact ⟨j, sock, ⟨hb.lt, hRow, hb.bound⟩, rfl⟩
          · exact ⟨j, sj, { hb with row := old }, rfl⟩
      apart := fun j k sj sk hj hk hRj hRk hPj hPk hNe => by
        rcases hCases hRj with ⟨rfl, rfl⟩ | ⟨_, oldJ⟩ <;> rcases hCases hRk with ⟨hK, rfl⟩ | ⟨_, oldK⟩
        · exact (hNe hK.symm).elim
        · exact b.apart j k sock sk hj hk hRow oldK hPj hPk hNe
        · subst hK; exact b.apart j k sj sock hj hk oldJ hRow hPj hPk hNe
        · exact b.apart j k sj sk hj hk oldJ oldK hPj hPk hNe
      report := by
        have old := b.report
        cases refusal with
        | none => exact old
        | some r => exact ⟨old.1, old.2.1, old.2.2.1, old.2.2.2.1, hLive old.2.2.2.2⟩
      perm := by
        have sorted := flatMap_filterMap_perm_map (n := n) fun e he => (tags e he).1
        rw [agrees] at sorted; exact sorted
      boot := boot_replace b.boot rfl i sock waiting hRow hRows rfl rfl rfl rfl
      agrees := agrees
      queueMap := rfl
      present := fun t ht => ⟨(b.present t ht).1, hLive (b.present t ht).2⟩
      heads := fun j sk hj hR hLen => by
        rcases hCases hR with ⟨rfl, rfl⟩ | ⟨h, old⟩
        · rw [ite_eq_right (by simp [ordinary]), atRow]
          exact ⟨_, rfl, .waiting hop⟩
        · rw [atOther h]; exact b.heads j sk hj old hLen
      emptyRow := fun j hj hR => by
        rw [hRows] at hR
        by_cases h : j = i
        · rw [ite_eq_left h] at hR; cases Library.ok_inj hR
        · rw [ite_eq_right h] at hR
          rw [atOther h]; exact b.emptyRow j hj hR
      fifo := fun j sk hj hR => by
        rcases hCases hR with ⟨rfl, rfl⟩ | ⟨h, old⟩
        · obtain ⟨handle, rx, es, met, pay, tx⟩ := b.fifo j sock hj hRow
          refine ⟨handle, RxQueue.socket rx rfl rfl rfl rfl, es, met, pay, tx.view, tx.cap, tx.wildcards, ?_⟩
          have sends := tx.ordinary
          rw [atRowOld] at sends
          rw [atRow]
          generalize coldWildcardOrdinaryFrom tracked j 0 es = entries at sends ⊢
          cases sends with | cons top rest => exact .cons (top.with_resolution _) rest
        · rw [atOther h]; exact b.fifo j sk hj old
      tailsReady := fun j p hp => by
        by_cases h : j = i
        · subst h
          refine b.tailsReady j p ?_
          rw [atRow, ordinary] at hp
          rw [atRowOld, ordinary]
          exact hp
        · rw [atOther h] at hp; exact b.tailsReady j p hp
      tagPresent := tags
      emptyReady := fun j sk hj hR hLen => by
        rcases hCases hR with ⟨rfl, rfl⟩ | ⟨_, old⟩
        · exact (queued hLen).elim
        · exact b.emptyReady j sk hj old hLen }

end ColdWildcardOrdinaryMark

#print axioms ColdWildcardManyBody.mark_waiting

end StackGlue.Poll
