import UdpLayer.Inv.CallRel

/-! Removing the selected socket's head preserves every other queue and
promotes the next packet, if present, with a clean resolution marker. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

theorem pendingAtRow_drop_head {i j : Usize} {tagged earlier later : List (Usize × PendingSend)}
    {packet : PendingSend} (split : tagged = earlier ++ (i, packet) :: later)
    (noEarlier : pendingAtRow i earlier = []) :
    pendingAtRow j (earlier ++ later) =
      if j = i then (pendingAtRow j tagged).drop 1 else pendingAtRow j tagged := by
  by_cases selected : j = i
  · subst j
    simp only [split, pendingAtRow, List.filterMap_append, List.filterMap_cons, ↓reduceIte]
    change pendingAtRow i earlier ++ pendingAtRow i later =
      (pendingAtRow i earlier ++ packet :: pendingAtRow i later).drop 1
    rw [noEarlier]
    rfl
  · simp [split, pendingAtRow, List.filterMap_append, selected, Ne.symm selected]

theorem ResolutionCallRel.remove_head {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {n : Usize}
    {s next : Udp X M P R AD} {l h q tagged} {l' h' after}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    {i : Usize} {socket : Socket M P} {earlier later : List (Usize × PendingSend)}
    {packet : PendingSend}
    (split : tagged = earlier ++ (i, packet) :: later)
    (noEarlier : pendingAtRow i earlier = [])
    (read : ∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows j =
      if j = i then ok (some socket) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j)
    (reset : socket.wait_v6 = .None)
    (run : Rfc.Runs (fun state : RunWithResolution =>
      facts.Coherent ∧ state = { udp := { host := { ports := [] } } })
      (ResolutionEvent.step facts) l' after)
    (kept : Kept (formWithResolution Msg facts) udpResolutionReading l' h')
    (sim : Sim mem c next after.udp (ups h') n)
    (agrees : after.agrees) (pending : (earlier ++ later).map Prod.snd = after.pending)
    (fifo : ∀ j new, j.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows j = ok (some new) →
      Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        c after.udp (ups h') j new ((pendingAtRow j (earlier ++ later)).map PendingSend.requestAndSource)) :
    ResolutionCallRel mem c facts n next l' h' after (earlier ++ later) := by
  have queues (j : Usize) := pendingAtRow_drop_head (j := j) split noEarlier
  refine ⟨run, kept, sim, agrees, pending, ?_, fifo, ?_, ?_, ?_⟩
  · intro j new within slot nonempty
    change ∃ entry, (pendingAtRow j (earlier ++ later)).head? = some entry ∧
      HeadResolution new.wait_v6 entry.resolution
    by_cases selected : j = i
    · subst j
      have queued := fifo i new within slot
      rw [read i, ite_eq_left rfl] at slot
      obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
      cases atHead : pendingAtRow i (earlier ++ later) with
      | nil =>
        rw [atHead, List.map_nil] at queued
        obtain ⟨_, _, _, tx⟩ := queued.tx
        cases tx.sends
        exact (nonempty (UScalar.eq_of_val_eq tx.view.len)).elim
      | cons fresh rest =>
        have member : fresh ∈ (pendingAtRow i tagged).drop 1 := by
          rw [← (queues i).trans (ite_eq_left rfl), atHead]
          exact List.mem_cons_self
        exact ⟨fresh, rfl, by rw [reset, related.tailsReady i fresh member]; exact HeadResolution.ready⟩
    · rw [read j, ite_eq_right selected] at slot
      rw [queues, ite_eq_right selected]
      exact related.heads j new within slot nonempty
  · intro j p member
    rw [queues] at member
    split at member
    · exact related.tailsReady j p (List.mem_of_mem_drop member)
    · exact related.tailsReady j p member
  · intro entry member
    have original : entry ∈ tagged := by
      rw [split]
      rcases List.mem_append.mp member with before | after
      · exact List.mem_append_left _ before
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ after)
    obtain ⟨within, old, slot⟩ := related.tagPresent entry original
    refine ⟨within, ?_⟩
    rw [read entry.1]
    by_cases selected : entry.1 = i
    · rw [ite_eq_left selected]
      exact ⟨_, rfl⟩
    · rw [ite_eq_right selected]
      exact ⟨old, slot⟩
  · intro j new within slot empty
    rw [read j] at slot
    by_cases selected : j = i
    · rw [ite_eq_left selected] at slot
      obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
      exact reset
    · rw [ite_eq_right selected] at slot
      exact related.emptyReady j new within slot empty

#print axioms ResolutionCallRel.remove_head

end UdpLayerTop
