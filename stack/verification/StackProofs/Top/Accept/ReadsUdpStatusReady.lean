import StackProofs.Top.Accept.UdpReceiveHead
import StackProofs.Top.Accept.UdpReceiveQueue

/-! # The status of a UDP socket: what waits to be read

The fields `ready` and `readable` of `UdpStatusOf`, each in the text of the field. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle} {status : sockets.udp.UdpStatus}

private theorem waits (stands : StandsWith o s n before m g r) (names : UdpNamesHeld before g)
    (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok (.Ok status))
    {slot : Usize} {port : U16}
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

theorem udpStatusOf_ready (stands : StandsWith o s n before m g r) (names : UdpNamesHeld before g)
    (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok (.Ok status)) :
    status.can_recv = true ↔ ∃ slot port octets from_, g.port handle = some (slot, port) ∧
      ReceivableDatagram s r slot octets from_ := by
  refine ⟨fun shows => ?_, fun ⟨_, _, _, _, bound, may⟩ => (waits stands names minted ran bound may).1⟩
  cases UdpStatusObserved.of_run p.storage.udpEntries p.storage.udpLayer stands.reached.udpQueuesRead ran with
  | missing => cases shows
  | socket _ _ row _ _ _ _ _ _ _ _ at_ =>
    have some_ : row.rx.len > 0#usize := of_decide_eq_true shows
    obtain ⟨_, _, _, _, _, head⟩ := udp_head_found stands.reached at_ (by scalar_tac)
    obtain ⟨port, bound⟩ := udp_head_bound stands names minted head
    exact ⟨_, port, _, _, bound, receivable_head stands minted head⟩

theorem udpStatusOf_readable (stands : StandsWith o s n before m g r) (names : UdpNamesHeld before g)
    (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok (.Ok status)) (slot : Usize)
    (port : U16) (octets : List U8) (from_ : sockets.udp.UdpTo) (bound : g.port handle = some (slot, port))
    (may : ReceivableDatagram s r slot octets from_) : octets.length ≤ status.recv_queue.val :=
  (waits stands names minted ran bound may).2

#print axioms udpStatusOf_ready
#print axioms udpStatusOf_readable

end StackAccept
