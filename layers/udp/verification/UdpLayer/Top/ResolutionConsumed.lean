import UdpLayer.Top.ResolutionRemove

/-! Match an actual native dequeue to the tagged occurrence and retain all
other FIFO entries. The unannotated simulation may have selected an equal
occurrence in another socket. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

theorem ResolutionCallRel.consumed_send {c : Cfg} {facts : Facts} {n : Usize}
    {s next : Udp X M P R AD} {l h q tagged} {udp : Run}
    {request : SendRequest} {source : Option Address} {update : WaitV6 → WaitV6}
    {g : Nat → List (SendRequest × Option Address)}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (canonical : ∀ i : Usize, g i.val = (pendingAtRow i tagged).map PendingSend.requestAndSource)
    (consumed : ConsumedSend mem c s next q.udp udp (ups h) n g request source update)
    (sim : Sim mem c next udp (ups h) n)
    (reset : ∀ i sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      g i.val = (request, source) :: (g i.val).drop 1 → update sock.wait_v6 = .None) :
    ∃ earlier packet later,
      q.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd ∧
      packet.requestAndSource = (request, source) ∧
      let tagged' := earlier ++ later
      let after : RunWithResolution :=
        { udp := { udp with sending := (tagged'.map Prod.snd).map PendingSend.requestAndSource }
          pending := tagged'.map Prod.snd }
      ∀ l' h', (∀ i, handlePort (ups h') i = handlePort (ups h) i) →
        Rfc.Runs (fun state : RunWithResolution =>
          facts.Coherent ∧ state = { udp := { host := { ports := [] } } })
          (ResolutionEvent.step facts) l' after →
        Kept (formWithResolution Msg facts) udpResolutionReading l' h' →
        ResolutionCallRel mem c facts n next l' h' after tagged' := by
  obtain ⟨i, old, new, remain, pre, post, inside, row, read, wait, first, beforeSends, afterSends, rowView⟩ :=
    consumed
  have physical : pendingAtRow i tagged ≠ [] := by
    intro empty
    rw [canonical i, empty, List.map_nil] at first
    cases first
  obtain ⟨packet, head⟩ : ∃ packet, (pendingAtRow i tagged).head? = some packet := by
    cases queue : pendingAtRow i tagged with
    | nil => exact (physical queue).elim
    | cons hd tl => exact ⟨hd, rfl⟩
  obtain ⟨earlier, later, split, noEarlier, _⟩ := pendingAtRow_head_position head
  have pending : q.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
    rw [← related.queueMap, split, List.map_append, List.map_cons]
  have actualHead : pendingAtRow i tagged = packet :: pendingAtRow i later := by
    rw [split]
    simp only [pendingAtRow, List.filterMap_append, List.filterMap_cons, ↓reduceIte]
    change pendingAtRow i earlier ++ packet :: pendingAtRow i later = _
    rw [noEarlier]
    rfl
  have identified := first
  rw [canonical i, actualHead, List.map_cons] at identified
  have pair : packet.requestAndSource = (request, source) := (List.cons.inj identified).1
  have tail : (pendingAtRow i later).map PendingSend.requestAndSource = remain :=
    (List.cons.inj identified).2
  refine ⟨earlier, packet, later, pending, pair, ?_⟩
  intro tagged' after l' h' up run kept
  have permutation : udp.sending.Perm after.udp.sending := by
    rw [afterSends]
    apply (List.perm_cons (request, source)).1
    have actual := List.perm_middle (a := (request, source)) (l₁ := pre) (l₂ := post)
    have exactPosition := List.perm_middle (a := packet.requestAndSource)
      (l₁ := (earlier.map Prod.snd).map PendingSend.requestAndSource)
      (l₂ := (later.map Prod.snd).map PendingSend.requestAndSource)
    rw [← beforeSends] at actual
    rw [pair] at exactPosition
    have atPosition : q.udp.sending =
        (earlier.map Prod.snd).map PendingSend.requestAndSource ++
          (request, source) :: (later.map Prod.snd).map PendingSend.requestAndSource := by
      rw [← related.agrees, pending, List.map_append, List.map_cons, pair]
    rw [← atPosition] at exactPosition
    simpa only [after, tagged', List.map_append] using actual.symm.trans exactPosition
  have clean : new.wait_v6 = .None := by
    rw [wait]
    apply reset i old inside row
    rw [first]; rfl
  have nextSim : Sim mem c next after.udp (ups h') n :=
    sim_ups (sim_sending_perm sim permutation) up
  refine related.remove_head split noEarlier read clean run kept nextSim rfl rfl ?_
  intro j sock within slot
  have row := rowView.1 j sock within slot
  rw [pendingAtRow_drop_head split noEarlier]
  by_cases selected : j = i
  · subst j
    rw [ite_eq_left rfl, actualHead]
    simpa only [↓reduceIte, List.drop_succ_cons, List.drop_zero, tail] using
      row_congr (q' := after.udp) row rfl (up i)
  · have distinct : j.val ≠ i.val := fun eq => selected (UScalar.eq_of_val_eq eq)
    rw [ite_eq_right selected, ← canonical]
    simpa only [ite_eq_right distinct] using row_congr (q' := after.udp) row rfl (up j)

#print axioms ResolutionCallRel.consumed_send

end UdpLayerTop
