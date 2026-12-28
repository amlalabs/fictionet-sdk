import UdpLayer.Inv.CallRel
import UdpLayer.Inv.SendQueues
import UdpLayer.Lemmas.Sim.Deferred

/-! A step that keeps every send queue keeps the call relation. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- A receive-only update can use the new receive simulation together with the
old socket-indexed SEND witness. Equal request metadata is irrelevant. -/
theorem ResolutionCallRel.same_send_queues {c : Cfg} {facts : Facts} {n : Usize}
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
      ∃ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some old) ∧ sock.tx = old.tx := by
    rcases queues i with ⟨_, absent⟩ | ⟨old, new, oldRead, newRead, tx⟩
    · rw [absent] at read
      cases Library.ok_inj read
    · obtain rfl := Option.some.inj (Library.ok_inj (newRead.symm.trans read))
      exact ⟨old, oldRead, tx⟩
  obtain ⟨_, seen, _, _⟩ := sim.rows
  refine { run, kept, sim, agrees, queueMap := related.queueMap.trans pending.symm, fifo := ?_, waits := ?_, tagPresent := ?_ }
  · intro i sock inside read
    obtain ⟨old, oldRead, tx⟩ := rowBefore read
    have recv := seen i sock inside read
    exact ⟨recv.handle, recv.rx, tx ▸ (related.fifo i old inside oldRead).tx⟩
  · intro i sock inside read
    obtain ⟨old, oldRead, tx⟩ := rowBefore read
    exact tx ▸ related.waits i old inside oldRead
  · intro entry member
    obtain ⟨inside, old, read⟩ := related.tagPresent entry member
    rcases queues entry.1 with ⟨absent, _⟩ | ⟨_, sock, _, newRead, _⟩
    · rw [absent] at read
      cases Library.ok_inj read
    · exact ⟨inside, sock, newRead⟩

/-- So does one that changes only which datagrams wait. -/
theorem ResolutionCallRel.rewaits {c : Cfg} {facts : Facts} {n : Usize} {s next : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (each : EachSocket mem Rewaits s.rows next.rows n) (sim : Sim mem c next q.udp (ups h) n) :
    ResolutionCallRel mem c facts n next l h q tagged :=
  related.same_send_queues (each.sendQueues rows related.sim.count fun _ _ h => h.tx) related.run related.kept sim
    related.agrees rfl

end UdpLayerTop
