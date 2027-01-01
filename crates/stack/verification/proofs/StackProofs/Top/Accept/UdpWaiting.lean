import StackProofs.Acceptance.Refused
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Glue.PollPublicReachedSettingsSource
import StackProofs.Top.Glue.PollUdpPublicSourceQueuedOctets

/-! # The datagrams that wait in a UDP socket's send queue

While no report is owed, an accepted datagram has not ended exactly when it is still queued. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpQueue

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {n : Nat} {r : Records} {m : PublicModel p}

/-- The datagrams of a slot that wait are its accepted ones that are still queued, in order. -/
theorem waiting_queued (reached : PublicUdpReached p before.sockets m) (records : RecordsOf n m r)
    (unowed : before.sockets.udp.udp.send_error = none) (slot : Usize) :
    (waiting r slot).map Prod.snd =
      (m.accepted.filter fun e => e.accepted.slot = slot ∧ e.queued.isSome).map fun e => datagramOf e.accepted := by
  obtain ⟨_, _, state, aligned⟩ := reached.aligned
  obtain ⟨owing, ledger, owes, _⟩ := reached.ledger
  have refused : m.udp.refusal = none := by
    have report := state.body.report
    cases h : m.udp.refusal with
    | none => rfl
    | some _ => rw [h] at report; cases unowed.symm.trans report.1
  obtain rfl : owing = none := by simpa [unowed] using owes.slot
  have owed : ∀ e ∈ m.accepted, e.reportOwed = none :=
    List.filterMap_eq_nil_iff.mp (aligned.owed.trans (by rw [refused]; rfl))
  have waits : ∀ x ∈ m.accepted.zipIdx, x.2 ∉ m.ended.map Prod.fst ↔ x.1.queued.isSome := by
    rintro ⟨e, id⟩ here
    have at_ : m.accepted[id]? = some e := List.mem_zipIdx_iff_getElem?.mp here
    constructor
    · intro open_
      rcases ledger.stays id e at_ with ⟨queued, _⟩ | ⟨_, owes⟩ | ⟨_, _, ⟨_, ended⟩ | no⟩
      · exact queued
      · rw [owed e (List.mem_of_getElem? at_)] at owes; cases owes
      · exact (open_ (List.mem_map_of_mem ended)).elim
      · cases no
    · intro queued over
      obtain ⟨⟨_, _⟩, there, number⟩ := List.mem_map.mp over
      obtain rfl : _ = id := number
      obtain ⟨_, same_, none_, _⟩ := ledger.ends _ _ there
      obtain rfl := Option.some.inj (same_.symm.trans at_)
      rw [none_] at queued; cases queued
  have numbers : r.ended.map Prod.fst = m.ended.map Prod.fst := by rw [records.ended, List.map_map]; rfl
  unfold waiting
  rw [records.udpLog.accepted_eq, ← aligned.sends, numbers]
  conv_rhs => rw [← List.zipIdx_map_fst 0 m.accepted]
  simp only [List.zipIdx_map, List.map_map, List.filter_map]
  exact congrArg _ (List.filter_congr fun x here => decide_eq_decide.mpr (and_congr_right fun _ => waits x here))

private theorem datagram_length (sent : PublicUdpSend) :
    (datagramOf sent).options.length + (datagramOf sent).data.length = sent.payload.length := by
  rw [← List.length_append]
  exact congrArg List.length (List.take_append_drop ..)

/-- The entries of the send queue of a slot have the lengths of the datagrams that wait there. -/
theorem waiting_sum (f : Nat → Nat) (reached : PublicReached p before m) (records : RecordsOf n m r)
    (unowed : before.sockets.udp.udp.send_error = none) {slot : Usize} {row : Socket p.U p.P} {sent : List Meta}
    {metas : Slice Meta} {octets : Slice U8}
    (at_ : p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      before.sockets.udp.udp.rows slot = ok (some row))
    (tx : View p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst row.tx sent metas octets) :
    (sent.map (f ·.len.val)).sum = ((waiting r slot).map fun x => f (x.2.options.length + x.2.data.length)).sum := by
  obtain ⟨_, _, state, aligned⟩ := reached.udp.aligned
  obtain ⟨_, ledger, _⟩ := reached.udp.ledger
  obtain ⟨_, _, _, queue⟩ :=
    (state.body.fifo slot row (udp_row_inside p.storage.udpLayer.rows state.body.count at_) at_).tx
  obtain ⟨rfl, -, -⟩ := UdpLayerSim.view_det queue.view tx
  have waits := congrArg (List.map fun d => f (d.options.length + d.data.length)) (waiting_queued reached.udp records unowed slot)
  simp only [List.map_map, Function.comp_def, datagram_length] at waits
  rw [queue.sum f state.body.ordered state.body.queuedPhase, ← aligned.sources, ← aligned.ordinary,
    ledger.holds.sum f]
  exact congrArg List.sum waits.symm

/-- And there are as many. -/
theorem waiting_length (reached : PublicReached p before m) (records : RecordsOf n m r)
    (unowed : before.sockets.udp.udp.send_error = none) {slot : Usize} {row : Socket p.U p.P} {sent : List Meta}
    {metas : Slice Meta} {octets : Slice U8}
    (at_ : p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      before.sockets.udp.udp.rows slot = ok (some row))
    (tx : View p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst row.tx sent metas octets) :
    row.tx.len.val = (waiting r slot).length := by
  simpa [← tx.len] using waiting_sum (fun _ => 1) reached records unowed at_ tx

#print axioms waiting_queued
#print axioms waiting_sum

end StackAccept
