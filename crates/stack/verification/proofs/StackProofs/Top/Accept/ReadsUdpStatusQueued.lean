import StackProofs.Top.Accept.ReadsUdpStatusName
import StackProofs.Top.Accept.UdpSocketThere
import StackProofs.Top.Accept.UdpWaiting

/-! # The status of a UDP socket: the octets queued to send

The field `queued` of `UdpStatusOf` in the text of the field, of a state that owes no report of a send. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle} {status : sockets.udp.UdpStatus}

theorem udpStatusOf_queued (reached : PublicReached p before m) (records : RecordsOf n m r)
    (program : ProgramOf o s before g r) (names : UdpNamesHeld before g)
    (unowed : before.sockets.udp.udp.send_error = none) (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok (.Ok status))
    (slot : Usize) (port : U16) (bound : g.port handle = some (slot, port)) :
    status.send_queue.val = ((waiting r slot).map fun x => x.2.options.length + x.2.data.length).sum := by
  have isOpen := udpStatusOf_isOpen reached program names minted ran
  cases UdpStatusObserved.of_run p.storage.udpEntries p.storage.udpLayer reached.udpQueuesRead ran with
  | missing => simp [bound] at isOpen
  | socket _ _ _ _ _ _ _ _ _ _ _ at_ _ tx _ count =>
    obtain rfl := program.udp_slot minted at_ bound
    exact count.trans (waiting_sum id reached records unowed at_.rowAt tx)

#print axioms udpStatusOf_queued

end StackAccept
