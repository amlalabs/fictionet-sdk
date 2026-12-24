import StackProofs.Top.Accept.ReadsUdpStatusQueued
import StackProofs.Top.Accept.ReadsUdpStatusReady
import StackProofs.Top.Accept.SizesHeld
import StackProofs.Top.Accept.UdpUnboundIdleHeld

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

theorem udpStatusOf_canSend (stands : StandsWith o s n before m g r) (names : UdpNamesHeld before g)
    (idle : UdpUnboundIdle p.udp before.sockets.udp) (sizes : SizesHeld s before) (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok (.Ok status)) :
    status.can_send = true ↔ ∀ slot port, g.port handle = some (slot, port) →
      (waiting r slot).length < s.udp.entries.val := by
  have isOpen := udpStatusOf_isOpen stands.reached stands.program names minted ran
  cases UdpStatusObserved.of_run p.storage.udpEntries p.storage.udpLayer stands.reached.udpQueuesRead ran with
  | missing _ selected noRow => exact (udp_row_there stands.reached stands.holds selected noRow).elim
  | socket _ _ row _ _ _ _ _ _ _ _ at_ _ tx =>
    have count := waiting_length stands.reached stands.records stands.unowed at_.rowAt tx
    simp only [sizes.udpEntries, decide_eq_true_eq, UScalar.lt_equiv]
    cases bound : g.port handle with
    | none =>
      have unbound : row.port = 0#u16 := by simpa [bound] using isOpen
      obtain ⟨entries, read, here⟩ := at_.entryAt
      have empty := (idle entries read _ _ _ here at_.rowAt unbound).resolve_left
        (by simp [(stands.program.udp handle _ (at_.named minted)).named])
      have room := sizes.udpRoom
      simp only [empty, reduceCtorEq, IsEmpty.forall_iff, implies_true, iff_true]
      scalar_tac
    | some place =>
      obtain ⟨slot, port⟩ := place
      obtain rfl := stands.program.udp_slot minted at_ bound
      simp [count]

theorem udpStatusOf_capacity (stands : StandsWith o s n before m g r) (sizes : SizesHeld s before)
    (ran : sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok (.Ok status)) :
    status.packet_recv_capacity = s.udp.entries ∧ status.packet_send_capacity = s.udp.entries ∧
      status.payload_recv_capacity = s.udp.payload_bytes ∧ status.payload_send_capacity = s.udp.payload_bytes := by
  cases UdpStatusObserved.of_run p.storage.udpEntries p.storage.udpLayer stands.reached.udpQueuesRead ran with
  | missing _ selected noRow => exact (udp_row_there stands.reached stands.holds selected noRow).elim
  | socket => exact ⟨sizes.udpEntries, sizes.udpEntries, sizes.udpOctets, sizes.udpOctets⟩

theorem readsTrue_udpStatus (stands : StandsWith o s n before m g r) (names : UdpNamesHeld before g)
    (idle : UdpUnboundIdle p.udp before.sockets.udp) (sizes : SizesHeld s before) (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok (.Ok status)) (step : Step) :
    ReadsTrue o s r g step (.udpStatus handle (.Ok status)) := by
  constructor
  · cases UdpStatusObserved.of_run p.storage.udpEntries p.storage.udpLayer stands.reached.udpQueuesRead ran with
    | missing _ selected noRow => exact (udp_row_there stands.reached stands.holds selected noRow).elim
    | socket _ _ _ _ _ _ _ _ _ _ _ at_ => exact stands.program.udp_held minted at_
  · exact {
      endpoint := udpStatusOf_endpoint stands.reached stands.program names minted ran
      isOpen := udpStatusOf_isOpen stands.reached stands.program names minted ran
      ready := udpStatusOf_ready stands names minted ran
      readable := udpStatusOf_readable stands names minted ran
      canSend := udpStatusOf_canSend stands names idle sizes minted ran
      queued := udpStatusOf_queued stands.reached stands.records stands.program names stands.unowed minted ran
      capacity := udpStatusOf_capacity stands sizes ran }

#print axioms udpStatusOf_canSend
#print axioms udpStatusOf_capacity
#print axioms readsTrue_udpStatus

end StackAccept
