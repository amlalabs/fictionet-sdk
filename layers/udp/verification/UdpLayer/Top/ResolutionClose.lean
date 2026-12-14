import UdpLayer.Inv.CallRel
import UdpLayer.Lemmas.Bridge
import UdpLayer.Step.Close

/-! Closing a receive handle leaves its pending sends and resolution state intact. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

private def SameSendQueues (mem : memory.Memory X M P R AD) (before after : R) : Prop :=
  ∀ i, (mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok none ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok none) ∨
    ∃ old new, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok (some old) ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some new) ∧
      new.tx = old.tx ∧ new.wait_v6 = old.wait_v6

private theorem SameSendQueues.refl (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (table : R) : SameSendQueues mem table table := by
  intro i
  obtain ⟨slot, _, read⟩ := rows.law.agree table i
  cases slot with
  | none => exact Or.inl ⟨read.row, read.row⟩
  | some sock => exact Or.inr ⟨sock, sock, read.row, read.row, rfl, rfl⟩

private theorem close_keeps_send_queues
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s next : Udp X M P R AD} {now : U64} {hd : Usize} {out : Slice U8}
    {x : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg)}
    (run : Udp.call mem s now (.Close hd) out = ok (x, next, out)) :
    SameSendQueues mem s.rows next.rows := by
  obtain ⟨slot, put, access⟩ := rows.law.agree s.rows hd
  cases slot with
  | none =>
    have noWrite := rows.none_back s.rows hd put access.row_mut
    simp only [Udp.call, access.row_mut, bind_ok, uncurry_apply_pair, noWrite] at run
    have matching := (Prod.mk.inj (Library.ok_inj run)).2
    have nextEq := (Prod.mk.inj matching).1
    subst next
    exact SameSendQueues.refl rows s.rows
  | some sock =>
    simp only [Udp.call, access.row_mut, UdpQueue.close_eq, bind_ok, uncurry_apply_pair] at run
    have matching := (Prod.mk.inj (Library.ok_inj run)).2
    have nextEq := (Prod.mk.inj matching).1
    subst next
    have read := (rows.law.write s.rows hd sock put access.row_mut (UdpQueue.closed sock)).2
    intro i
    by_cases selected : i = hd
    · subst i
      exact Or.inr ⟨sock, UdpQueue.closed sock, access.row, by rw [read, ite_eq_left rfl], rfl, rfl⟩
    · have kept := (SameSendQueues.refl rows s.rows) i
      rcases kept with ⟨before, after⟩ | ⟨before, after, readBefore, readAfter, tx, wait⟩
      · exact Or.inl ⟨before, by rw [read, ite_eq_right selected, after]⟩
      · exact Or.inr ⟨before, after, readBefore,
          by rw [read, ite_eq_right selected, readAfter], tx, wait⟩

/-- A receive-only update can use the new receive simulation together with the
old socket-indexed SEND witness. Equal request metadata is irrelevant. -/
private theorem ResolutionCallRel.same_send_queues {c : Cfg} {facts : Facts} {n : Usize}
    {s next : Udp X M P R AD} {l h q tagged} {l' h' q'}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (queues : SameSendQueues mem s.rows next.rows)
    (run : Rfc.Runs (fun state : RunWithResolution =>
      facts.Coherent ∧ state = { udp := { host := { ports := [] } } })
      (ResolutionEvent.step facts) l' q')
    (kept : Kept (formWithResolution Msg facts) udpResolutionReading l' h')
    (sim : Sim mem c next q'.udp (ups h') n)
    (agrees : q'.agrees) (pending : q'.pending = q.pending) :
    ResolutionCallRel mem c facts n next l' h' q' tagged := by
  have rowBefore {i sock} (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows i =
      ok (some sock)) :
      ∃ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some old) ∧
        sock.tx = old.tx ∧ sock.wait_v6 = old.wait_v6 := by
    rcases queues i with ⟨_, absent⟩ | ⟨old, new, oldRead, newRead, tx, wait⟩
    · rw [absent] at read
      cases Library.ok_inj read
    · obtain rfl := Option.some.inj (Library.ok_inj (newRead.symm.trans read))
      exact ⟨old, oldRead, tx, wait⟩
  obtain ⟨_, seen, _, _⟩ := sim.rows
  refine ⟨run, kept, sim, agrees, related.queueMap.trans pending.symm, ?_, ?_,
    related.tailsReady, ?_⟩
  · intro i sock inside read nonempty
    obtain ⟨old, oldRead, tx, wait⟩ := rowBefore read
    rw [tx] at nonempty
    rw [wait]
    exact related.heads i old inside oldRead nonempty
  · intro i sock inside read
    obtain ⟨old, oldRead, tx, _⟩ := rowBefore read
    have recv := seen i sock inside read
    refine ⟨recv.handle, recv.rx, ?_⟩
    rw [tx]
    exact (related.fifo i old inside oldRead).tx
  · intro entry member
    obtain ⟨inside, old, read⟩ := related.tagPresent entry member
    rcases queues entry.1 with ⟨absent, _⟩ | ⟨_, sock, _, newRead, _, _⟩
    · rw [absent] at read
      cases Library.ok_inj read
    · exact ⟨inside, sock, newRead⟩

theorem ResolutionCallRel.close {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next after events,
      Udp.call mem s now (.Close hd) out = ok (x, next, out) ∧
      ResolutionCallRel mem c facts n next (l ++ events)
        (h ++ [.above (.call (.Close hd, out)), .up (.answer (x, out))]) after tagged := by
  obtain ⟨x, next, native⟩ := close_sim mem rows related.sim now hd out
  obtain ⟨host', effect⟩ := native.after
  let ev : Ev Msg := .step (.close (handlePort (ups h) hd)) .closed
  let after : RunWithResolution := { q with udp := { q.udp with host := host' } }
  have ordinary : RunStep (Message := Msg) q.udp ev after.udp :=
    runStep_step_iff.mpr
      { send_error_room := fun _ h => by cases h
        unreachable := fun _ _ _ h => by cases h
        step := effect.step
        sending := rfl
        errors := rfl
        ephemeral_binds := rfl }
  have step : ResolutionEvent.step facts q (.ordinary ev) after :=
    ⟨related.agrees, related.agrees, trivial, ordinary, rfl⟩
  have run := Rfc.Runs.snoc related.run step
  have kept := extend_kept related.kept ⟨after, run⟩
    (xs := [.above (.call (.Close hd, out)), .up (.answer (x, out))]) rfl
    (by rfl)
    (.cons ((udpReading_up_iff _ _).2 effect.answer) .nil) .nil
  refine ⟨x, next, after, [.ordinary ev], native.returns, related.same_send_queues
    (close_keeps_send_queues rows native.returns) run kept ?_ related.agrees rfl⟩
  rw [ups_append]
  exact effect.sim

#print axioms ResolutionCallRel.close

end UdpLayerTop
