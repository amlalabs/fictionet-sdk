import StackProofs.Top.Accept.CrossedUdp
import StackProofs.Top.Accept.ReceiveWaits
import StackProofs.Top.Glue.PollPublicReachedSettingsRows
import StackProofs.Top.Glue.PollUdpPublicSourceQueues

/-! # A datagram that a RECEIVE may give is in the queue the socket reports

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Calls UdpLayerTop UdpLayerSim UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {n : Nat} {r : Records} {m : PublicModel p} {s : Settings}

/-- If a RECEIVE on `slot` may give `held`, the slot's queue is not empty, and it holds as many octets at least. -/
theorem receive_queued (reached : PublicReached p before m) (records : RecordsOf n m r)
    (facts : s.udpFacts = m.base.udpFacts) (start : s.udpStart = m.base.udpCfg) {steps : List RetainedUdpEvent}
    {slot : Usize} {out out' : Slice U8} {held : fictionet_interface_datagrams_with_ports.Held Usize}
    {row : Socket p.U p.P} {queued : List Meta} {metas : Slice Meta} {octets : Slice U8}
    (at_ : p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      before.sockets.udp.udp.rows slot = ok (some row))
    (rx : View p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst row.rx queued metas octets)
    (may : Kept (udpRules s) udpReading (r.udpRun ++ steps) (ordinaryIn r.udpLog ++
      [.above (.call (.inl (.inl (.Receive slot, out)))),
        .up (.answer (.inl (.inl (some (.Received slot (some held)), out'))))])) :
    row.rx.len > 0#usize ∧ (out'.val.take held.datagram.data.val).length ≤ (queued.map (·.len.val)).sum := by
  obtain ⟨q, _, state, _⟩ := reached.udp.aligned
  have past := crossed_udp reached records facts start
  have waits := receive_waits (q := q) (by rw [facts, start, records.udpRun]; exact state.run) past may
  rw [records.udpLog.ordinary_eq] at waits
  obtain ⟨count, total, run, sum⟩ := receive_queue_counts state.body.port_queues
    (udp_row_inside p.storage.udpLayer.rows state.body.count at_) at_
  obtain ⟨total', run', sum'⟩ := octets_view rx
  obtain rfl := Library.ok_inj (run.symm.trans run')
  constructor
  · have := List.length_pos_of_mem waits
    scalar_tac
  · have most := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := octetsHeld) waits)
    rw [← sum, sum'] at most
    refine le_trans ?_ most
    simp [octetsHeld, heldOf]

#print axioms receive_queued

end StackAccept
