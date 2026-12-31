import UdpLayer.Inv.CallRel
import UdpLayer.Top.RowsOk
import UdpLayer.Top.SocketsRead
import UdpLayer.Top.Tied

/-! # A layer that stands for a run is tied to it -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {ledger : Ledger facts}
  {n : Usize} {s : Udp X M P R AD} {l h q tagged}

/-- As many sends of the run are of a slot as wait in the socket there. -/
private theorem ResolutionCallRel.sends_of (related : ResolutionCallRel mem c ledger n s l h q tagged) (i : Usize) :
    q.udp.sending.countP (·.slot = i.val) = (pendingAtRow i tagged).length := by
  have agrees : q.pending.map PendingSend.taken = q.udp.sending := related.agrees
  rw [← agrees, ← related.queueMap, List.map_map, List.countP_map, pendingAtRow, List.length_filterMap_eq_countP]
  refine List.countP_congr fun ⟨j, packet⟩ mem_ => ?_
  obtain ⟨inside, sock, read⟩ := related.tagPresent _ mem_
  have slot := (related.fifo j sock inside read).slot _ (List.mem_map_of_mem (mem_pendingAtRow.mpr mem_))
  by_cases here : j = i
  · simp [slot, here]
  · have apart : j.val ≠ i.val := fun same_ => here (UScalar.eq_of_val_eq same_)
    simp [slot, here, apart]

theorem ResolutionCallRel.tied (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) : Tied mem s.rows q.udp where
  socket {i sock} read := by
    obtain ⟨_, _, _, queue⟩ := (related.fifo i sock (rows.inside related.sim.count read) read).tx
    refine ⟨related.sim.sockets.at_row read, ?_⟩
    rw [related.sends_of, queue.view.len, queue.sends.length_eq, List.length_map]
  none := related.sim.sockets.none

end UdpLayerTop
