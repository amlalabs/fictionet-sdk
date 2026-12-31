import StackProofs.Effect.Sockets.UdpQueueLengths
import StackProofs.Top.Accept.ReadsUdpStatusQueued
import StackProofs.Top.Accept.ReadsUdpStatusReady

/-! # The whole-stack statement, `CallShows.reads`: the status of a UDP socket

The fields `canSend` and `capacity` of `UdpStatusOf`, each in the text of the field, and then the arm `udpStatus` of
`ReadsTrue` for a status that is answered. ReadsUdpRefused.lean has the refusal.

An arm of the clause, not the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle} {status : sockets.udp.UdpStatus}

theorem udpStatusOf_canSend (stands : StandsWith o s n before m g r)
    (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok (.Ok status)) :
    status.can_send = true ↔ ∀ slot port, g.port handle = some (slot, port) →
      (waiting r slot).length < (g.udpQueues handle).entries.val := by
  have isOpen := udpStatusOf_isOpen stands.reached stands.program stands.names minted ran
  cases UdpStatusObserved.of_run p.storage.udpEntries p.storage.udpLayer stands.reached.udpQueuesRead ran with
  | missing _ selected noRow => exact (udp_row_there stands.reached selected noRow).elim
  | socket _ _ row _ _ _ _ _ _ _ _ at_ _ tx =>
    have count := waiting_length stands.reached stands.records stands.unowed at_.rowAt tx
    have mine := stands.program.udp_held minted at_
    have size := ((stands.sizes.udpSockets handle mine _ _ at_.place at_.rowAt).lengths (by simp) tx.hmeta tx.hpay).1
    simp only [decide_eq_true_eq, UScalar.lt_equiv, UdpLayerRfc.slice_len_val, size]
    cases bound : g.port handle with
    | none =>
      have unbound : row.port = 0#u16 := by simpa [bound] using isOpen
      obtain ⟨entries, read, here⟩ := at_.entryAt
      have empty := (stands.idle entries read _ _ _ here at_.rowAt unbound).resolve_left
        (by simp [(stands.program.udp handle _ (at_.named minted)).named])
      simpa [empty] using (stands.sizes.udpRoom handle mine).1
    | some place =>
      obtain ⟨slot, port⟩ := place
      obtain rfl := stands.program.udp_slot minted at_ bound
      simp [count]

theorem udpStatusOf_capacity (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok (.Ok status)) :
    status.packet_recv_capacity = (g.udpQueues handle).entries ∧ status.packet_send_capacity = (g.udpQueues handle).entries ∧
      status.payload_recv_capacity = (g.udpQueues handle).payload_bytes ∧
      status.payload_send_capacity = (g.udpQueues handle).payload_bytes := by
  cases UdpStatusObserved.of_run p.storage.udpEntries p.storage.udpLayer stands.reached.udpQueuesRead ran with
  | missing _ selected noRow => exact (udp_row_there stands.reached selected noRow).elim
  | socket _ _ _ _ _ _ _ _ _ _ _ at_ rx tx =>
    have sizes := stands.sizes.udpSockets handle (stands.program.udp_held minted at_) _ _ at_.place at_.rowAt
    have received := sizes.lengths (by simp) rx.hmeta rx.hpay
    have sent := sizes.lengths (by simp) tx.hmeta tx.hpay
    simp only [UScalar.eq_equiv, UdpLayerRfc.slice_len_val]
    exact ⟨received.1, sent.1, received.2, sent.2⟩

theorem readsTrue_udpStatus (stands : StandsWith o s n before m g r)
    (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok (.Ok status)) (step : Step) :
    ReadsTrue o s r g step (.udpStatus handle (.Ok status)) := by
  constructor
  · cases UdpStatusObserved.of_run p.storage.udpEntries p.storage.udpLayer stands.reached.udpQueuesRead ran with
    | missing _ selected noRow => exact (udp_row_there stands.reached selected noRow).elim
    | socket _ _ _ _ _ _ _ _ _ _ _ at_ => exact stands.program.udp_held minted at_
  · exact {
      endpoint := udpStatusOf_endpoint stands.reached stands.program stands.names minted ran
      isOpen := udpStatusOf_isOpen stands.reached stands.program stands.names minted ran
      ready := udpStatusOf_ready stands minted ran
      readable := udpStatusOf_readable stands minted ran
      canSend := udpStatusOf_canSend stands minted ran
      queued := udpStatusOf_queued stands.reached stands.records stands.program stands.names stands.unowed minted ran
      capacity := udpStatusOf_capacity stands minted ran }

#print axioms udpStatusOf_canSend
#print axioms udpStatusOf_capacity
#print axioms readsTrue_udpStatus

end StackAccept
