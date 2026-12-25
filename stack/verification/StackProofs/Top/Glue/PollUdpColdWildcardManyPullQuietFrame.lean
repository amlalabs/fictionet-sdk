import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietQueue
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

end ColdWildcardManyPullQuietFrame

#print axioms ColdWildcardManyBody.settled
#print axioms ColdWildcardManyBody.with_deferrals
end StackGlue.Poll
