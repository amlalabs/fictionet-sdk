import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietQueue
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietNative
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietFrame

/-! # Table frames for a pull with any number of queued cold wildcards

- `ColdWildcardManyBody.settled`: a source chosen by an earlier `prepare` may be
  forgotten;
- `ColdWildcardManyBody.with_deferrals`: a write of deferral marks and of the
  sender selection;
- `ColdWildcardManyBody.drop_head`: one row loses its first entry, ordinary or
  tracked, and has its sources checked again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyPullQuietFrame

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsMf (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem ColdWildcardManyBody.settled {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal) :
    ColdWildcardManyBody mem c s q ups n tagged (tracked.map (·.settled)) refusal := by
  have at_ := coldWildcardAt_map (f := (·.settled)) ColdWildcardTracked.settled_same tracked
  exact { b with
    ordered := List.pairwise_map.mpr b.ordered
    queuedPhase := fun t' ht' => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
      have old := b.queuedPhase t ht
      obtain ⟨occ, pos, phase⟩ := t
      cases phase with
      | prepared _ => exact old.2.2.2.1
      | _ => exact old
    present := fun t' ht' => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'; exact b.present t ht
    heads := fun i sock hi hR hLen => by rw [at_]; exact b.heads i sock hi hR hLen
    fifo := fun i sock hi hR => by
      obtain ⟨handle, rx, es, met, pay, tx⟩ := b.fifo i sock hi hR
      refine ⟨handle, rx, es, met, pay, tx.view, tx.cap, fun t' ht' hSlot => ?_, ?_⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
        rw [t.settled_check]; exact tx.wildcards t ht hSlot
      · rw [coldWildcardOrdinaryFrom_congr fun j _ _ => at_ i j]; exact tx.ordinary
    tailsReady := fun i p hp => b.tailsReady i p (by rwa [at_] at hp) }

/-- The table after a write that changes deferral marks and the sender selection
alone. No tracked wildcard is in phase `.prepared`, which reads the selection. -/
theorem ColdWildcardManyBody.with_deferrals {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {rows' : Rows} {deferredAt : U64} {turn chosen : Usize}
    (laws : RowsOk (uRowsMf mem))
    (b : ColdWildcardManyBody mem c s q ups n tagged (tracked.map (·.settled)) none)
    (count : (uRowsMf mem).count rows' = ok n)
    (kept : ∀ i, i.val < n.val → UdpRowKept mem s.rows rows' i) :
    ColdWildcardManyBody mem c
      { s with rows := rows', deferred_at := deferredAt, turn := turn, chosen := chosen }
      q ups n tagged (tracked.map (·.settled)) none := by
  -- A row read back is an old one with some deferral mark.
  have back : ∀ {i s1}, i.val < n.val → (uRowsMf mem).row rows' i = ok (some s1) →
      ∃ s0 d, (uRowsMf mem).row s.rows i = ok (some s0) ∧ s1 = { s0 with deferred := d } := by
    intro i s1 hi h1
    obtain ⟨o, _, acc⟩ := laws.law.agree s.rows i
    cases o with
    | none => rw [(kept i hi).1 acc.row] at h1; cases Library.ok_inj h1
    | some s0 =>
      obtain ⟨d, hd⟩ := (kept i hi).2 s0 acc.row
      exact ⟨s0, d, acc.row, Option.some.inj (Library.ok_inj (h1.symm.trans hd))⟩
  have live : ∀ {i}, i.val < n.val → (∃ s0, (uRowsMf mem).row s.rows i = ok (some s0)) →
      ∃ s1, (uRowsMf mem).row rows' i = ok (some s1) :=
    fun hi ⟨s0, h0⟩ => let ⟨_, hd⟩ := (kept _ hi).2 s0 h0; ⟨_, hd⟩
  have hKept : UdpRowsKept mem n s.rows rows' := fun i hi => ⟨(kept i hi).1, fun s0 h0 =>
    let ⟨d, hd⟩ := (kept i hi).2 s0 h0; ⟨_, hd, .deferral s0 d⟩⟩
  refine
    { b with
      count := count
      slots := (udpSlotCount_replace (uRowsMf mem) b.count count fun i hi =>
        ⟨fun ⟨_, h1⟩ => let ⟨s0, _, h0, _⟩ := back hi h1; ⟨s0, h0⟩, live hi⟩).trans b.slots
      ports := fun p => (b.ports p).trans ⟨?_, ?_⟩
      apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => ?_
      report := b.report
      boot := boot_congr b.boot rfl
        (fun i s0 hi h0 => let ⟨s1, h1, k⟩ := (hKept i hi).2 s0 h0; ⟨s1, h1, k.binding⟩)
        (fun i s1 hi h1 => let ⟨s0, h0, k⟩ := (hKept.back laws hi).2 s1 h1; ⟨s0, h0, k.binding⟩)
      queuedPhase := fun t' ht' => ?_
      present := fun t ht => let ⟨hi, old⟩ := b.present t ht; ⟨hi, live hi old⟩
      heads := fun i s1 hi h1 hLen => ?_
      emptyRow := fun i hi h => b.emptyRow i hi ((hKept.back laws hi).1 h)
      fifo := fun i s1 hi h1 => ?_
      tagPresent := fun e he => let ⟨hi, old⟩ := b.tagPresent e he; ⟨hi, live hi old⟩
      emptyReady := fun i s1 hi h1 hEmpty => ?_ }
  · rintro ⟨i, s0, hb, rfl⟩
    obtain ⟨d, hd⟩ := (kept i hb.lt).2 s0 hb.row
    exact ⟨i, _, ⟨hb.lt, hd, hb.bound⟩, rfl⟩
  · rintro ⟨i, s1, hb, rfl⟩
    obtain ⟨s0, d, h0, rfl⟩ := back hb.lt hb.row
    exact ⟨i, s0, ⟨hb.lt, h0, hb.bound⟩, rfl⟩
  · obtain ⟨si0, _, hi0, rfl⟩ := back hi hRi
    obtain ⟨sj0, _, hj0, rfl⟩ := back hj hRj
    exact b.apart i j si0 sj0 hi hj hi0 hj0 hPi hPj hNe
  · have old := b.queuedPhase t' ht'
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨occ, pos, phase⟩ := t
    cases phase <;> exact old
  · obtain ⟨s0, _, h0, rfl⟩ := back hi h1
    exact b.heads i s0 hi h0 hLen
  · obtain ⟨s0, _, h0, rfl⟩ := back hi h1
    have old := b.fifo i s0 hi h0
    exact ⟨old.handle, RxQueue.socket old.rx rfl rfl rfl rfl, old.tx⟩
  · obtain ⟨s0, _, h0, rfl⟩ := back hi h1
    exact b.emptyReady i s0 hi h0 hEmpty

/-- The table after native code dropped the first entry of row `i` and checked
the row's sources again. `left` are the wildcards not dropped, and `tagged'` the
ordinary packets not dropped. -/
theorem ColdWildcardManyBody.drop_head {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {u u' : UdpState}
    {q : Udp.Host.RunWithResolution} {ups ups' : List Up'} {n i : Usize}
    {tagged tagged' : List (Usize × Udp.Host.PendingSend)} {tracked left : List ColdWildcardTracked}
    {sock sock' : Socket U P} {m : Meta} {rest rest' : List Meta} {met met' : Slice Meta} {pay : Slice U8}
    (b : ColdWildcardManyBody mem c u q ups n tagged tracked none) (noError : u.send_error = none)
    (inside : i.val < n.val) (row : (uRowsMf mem).row u.rows i = ok (some sock))
    (queue : ColdWildcardManyTxQueue mem c q.udp.host.ports q.udp.host.bootstrap tracked i sock.tx
      (pendingAtRow i tagged) (m :: rest) met pay)
    (taken : UdpHeadTaken mem c.s4 c.s6 c.addrs u u' i sock sock' rest rest' met' pay)
    (w : ColdWildcardLeft tracked left i)
    (sub : ∀ e ∈ tagged', e ∈ tagged)
    (pending : ∀ j, pendingAtRow j tagged' = if j = i then
      (pendingAtRow i tagged).drop (if coldWildcardAt tracked i 0 then 0 else 1) else pendingAtRow j tagged)
    (sameHandles : ∀ j : Usize, handlePort ups' j = handlePort ups j) :
    ColdWildcardManyBody mem c u'
      { udp := { q.udp with sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken, errors := [] }
        pending := tagged'.map Prod.snd }
      ups' n tagged' (left.map (·.afterHead c i)) none := by
  have pendingOther : ∀ {j}, j ≠ i → pendingAtRow j tagged' = pendingAtRow j tagged :=
    fun {j} hj => by rw [pending, ite_eq_right hj]
  have pendingAt := pending i
  rw [ite_eq_left rfl] at pendingAt
  have ready : ∀ p ∈ pendingAtRow i tagged', p.resolution = .ready := fun p hp =>
    b.tailsReady i p (pendingAt ▸ hp)
  have newQueue := queue.drop_head b.config.cfg_ok w taken.view taken.checked
  rw [← pendingAt] at newQueue
  have hCases : ∀ {j sk}, (uRowsMf mem).row u'.rows j = ok (some sk) →
      (j = i ∧ sk = sock') ∨ (j ≠ i ∧ (uRowsMf mem).row u.rows j = ok (some sk)) := by
    intro j sk hR
    by_cases h : j = i
    · subst h; exact Or.inl ⟨rfl, (Option.some.inj (Library.ok_inj (taken.row.symm.trans hR))).symm⟩
    · exact Or.inr ⟨h, (taken.other j h).symm.trans hR⟩
  have live : ∀ {j}, (∃ sk, (uRowsMf mem).row u.rows j = ok (some sk)) →
      ∃ sk, (uRowsMf mem).row u'.rows j = ok (some sk) := by
    intro j old
    by_cases h : j = i
    · subst h; exact ⟨_, taken.row⟩
    · rw [taken.other j h]; exact old
  have count' : (uRowsMf mem).count u'.rows = ok n := taken.count.trans b.count
  have samePort : portOfSock sock' = portOfSock sock := taken.binding.portOfSock
  have afterPhase : ∀ t ∈ left, (t.afterHead c i).QueuedPhase c u.chosen u.send_error := by
    intro t ht
    unfold ColdWildcardTracked.afterHead
    split
    · by_cases f : coldWildcardFallbackOk t.occ.family c.s4 c.s6 = true <;>
        simp [ColdWildcardTracked.QueuedPhase, ColdWildcardOccurrence.recheckedPhase, f]
    · exact b.queuedPhase t (w.sub.subset ht)
  have frame := taken.frame
  generalize u'.rows = rows' at *
  subst frame
  refine
    { b with
      count := count'
      slots := (udpSlotCount_replace (uRowsMf mem) b.count count' fun j _ => by
        by_cases h : j = i
        · subst h; exact ⟨fun _ => ⟨sock, row⟩, fun _ => ⟨_, taken.row⟩⟩
        · rw [taken.other j h]).trans b.slots
      ports := fun p => (b.ports p).trans ⟨?_, ?_⟩
      apart := fun j k sj sk hj hk hRj hRk hPj hPk hNe => ?_
      report := by simp [ColdWildcardManyReport, noError]
      sentBound := Nat.zero_le _
      perm := flatMap_filterMap_perm_map fun e he => (b.tagPresent e (sub e he)).1
      far := fun j hj => (sameHandles j).trans (b.far j hj)
      boot := boot_replace b.boot rfl i sock sock' row
        (fun j => by by_cases h : j = i
                     · subst h; simpa using taken.row
                     · simpa [h] using taken.other j h)
        taken.binding.port taken.binding.bootstrap taken.binding.address taken.binding.remote
      agrees := rfl
      queueMap := rfl
      ordered := List.pairwise_map.mpr ((b.ordered.sublist w.sub).imp_of_mem fun {x y} hx hy lt hSlot => ?_)
      queuedPhase := fun t' ht' => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'; exact afterPhase t ht
      present := fun t' ht' => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
        rw [t.afterHead_occ]
        exact (b.present t (w.sub.subset ht)).imp id live
      heads := fun j sk hj hR hLen => ?_
      emptyRow := fun j hj hR => ?_
      fifo := fun j sk hj hR => ?_
      tailsReady := fun j p hp => ?_
      tagPresent := fun e he => (b.tagPresent e (sub e he)).imp id live
      emptyReady := fun j sk hj hR h0 => ?_ }
  · rintro ⟨j, sk, hb, rfl⟩
    by_cases h : j = i
    · subst h
      obtain rfl := Option.some.inj (Library.ok_inj (hb.row.symm.trans row))
      exact ⟨j, sock', ⟨hb.lt, taken.row, by rw [taken.binding.port]; exact hb.bound⟩, samePort.symm⟩
    · exact ⟨j, sk, ⟨hb.lt, (taken.other j h).trans hb.row, hb.bound⟩, rfl⟩
  · rintro ⟨j, sk, hb, rfl⟩
    rcases hCases hb.row with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · exact ⟨j, sock, ⟨hb.lt, row, by rw [← taken.binding.port]; exact hb.bound⟩, samePort⟩
    · exact ⟨j, sk, ⟨hb.lt, old, hb.bound⟩, rfl⟩
  · rcases hCases hRj with ⟨hJ, rfl⟩ | ⟨_, oldJ⟩ <;> rcases hCases hRk with ⟨hK, rfl⟩ | ⟨_, oldK⟩
    · exact (hNe (hJ.trans hK.symm)).elim
    · subst hJ; rw [samePort]
      exact b.apart j k sock sk hj hk row oldK (taken.binding.port ▸ hPj) hPk hNe
    · subst hK; rw [samePort]
      exact b.apart j k sj sock hj hk oldJ row hPj (taken.binding.port ▸ hPk) hNe
    · exact b.apart j k sj sk hj hk oldJ oldK hPj hPk hNe
  · rw [x.afterHead_occ, y.afterHead_occ] at hSlot
    have less := lt hSlot
    unfold ColdWildcardTracked.afterHead
    by_cases h : x.occ.slot = i
    · have := w.behind x hx h
      have h' := hSlot ▸ h
      simp only [h, h', ↓reduceIte]; omega
    · have h' := hSlot ▸ h
      simpa only [h, h', ↓reduceIte] using less
  · rcases hCases hR with ⟨rfl, rfl⟩ | ⟨h, old⟩
    · split
      · exact taken.wait
      · rename_i top
        -- The first entry left is ordinary, so a ready packet stands for it.
        rw [taken.wait]
        have sends := newQueue.ordinary
        cases rest' with
        | nil => exact (hLen (UScalar.eq_of_val_eq (by simpa using taken.view.len))).elim
        | cons e es =>
          rw [coldWildcardOrdinaryFrom_first, ite_eq_right top] at sends
          cases hP : pendingAtRow j tagged' with
          | nil => rw [hP] at sends; cases sends
          | cons p _ => exact ⟨p, rfl, by rw [ready p (by simp [hP])]; exact .ready⟩
    · rw [w.at_other c h, pendingOther h]; exact b.heads j sk hj old hLen
  · have h : j ≠ i := by rintro rfl; rw [taken.row] at hR; cases Library.ok_inj hR
    rw [pendingOther h, sameHandles]
    exact b.emptyRow j hj ((taken.other j h).symm.trans hR)
  · rcases hCases hR with ⟨rfl, rfl⟩ | ⟨h, old⟩
    · have prior := b.fifo j sock hj row
      refine ⟨?_, RxQueue.socket prior.rx taken.rx taken.binding.port taken.binding.address
        taken.binding.remote, rest', met', pay, newQueue⟩
      rw [sameHandles, prior.handle, samePort, taken.binding.port]
    · obtain ⟨handle, rx, es, met, pay, tx⟩ := b.fifo j sk hj old
      rw [pendingOther h]
      refine ⟨(sameHandles j).trans handle, rx, es, met, pay, tx.view, tx.cap, fun t' ht' hSlot => ?_, ?_⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
        rw [t.afterHead_occ] at hSlot
        rw [ColdWildcardTracked.afterHead, ite_eq_right (hSlot ▸ h)]
        exact tx.wildcards t (w.sub.subset ht) hSlot
      · rw [coldWildcardOrdinaryFrom_congr fun k _ _ => w.at_other c h k]; exact tx.ordinary
  · by_cases h : j = i
    · subst h; exact ready p (List.mem_of_mem_drop hp)
    · rw [w.at_other c h, pendingOther h] at hp; exact b.tailsReady j p hp
  · rcases hCases hR with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · exact taken.wait
    · exact b.emptyReady j sk hj old h0

end ColdWildcardManyPullQuietFrame

#print axioms ColdWildcardManyBody.settled
#print axioms ColdWildcardManyBody.with_deferrals
#print axioms ColdWildcardManyBody.drop_head

end StackGlue.Poll
