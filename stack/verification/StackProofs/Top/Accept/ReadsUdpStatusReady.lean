import StackProofs.Top.Accept.ReadsUdpStatusName
import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.UdpReceiveQueue

/-! # The status of a UDP socket: what waits to be read

`udpStatusOf_waits` gives the field `readable` of `UdpStatusOf`, and of `ready` that a datagram a RECEIVE may give shows.
NOT proved: the other half of `ready`, that where `can_recv` shows there is one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle} {status : sockets.udp.UdpStatus}

theorem udpStatusOf_waits (stands : StandsWith o s n before m g r) (names : UdpNamesHeld before g)
    (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok (.Ok status)) {slot : Usize} {port : U16}
    (bound : g.port handle = some (slot, port)) {octets : List U8} {from_ : sockets.udp.UdpTo}
    (may : ReceivableDatagram s r slot octets from_) :
    status.can_recv = true ∧ octets.length ≤ status.recv_queue.val := by
  have isOpen := udpStatusOf_isOpen stands.reached stands.program names minted ran
  cases UdpStatusObserved.of_run p.storage.udpEntries p.storage.udpLayer stands.reached.udpQueuesRead ran with
  | missing => simp [bound] at isOpen
  | socket _ _ _ _ _ _ _ _ _ _ _ at_ rx _ count =>
    obtain rfl := stands.program.udp_slot minted at_ bound
    obtain ⟨some_, most⟩ := may.queued stands.reached stands.records stands.holds at_.rowAt rx
    exact ⟨decide_eq_true some_, count ▸ most⟩

#print axioms udpStatusOf_waits

end StackAccept
