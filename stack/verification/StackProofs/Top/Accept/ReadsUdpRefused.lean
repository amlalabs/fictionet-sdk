import StackProofs.Top.Accept.ReadsOptions
import StackProofs.Top.Glue.PollReturnsUdpReceive

/-! # The whole-stack statement, `CallShows.reads`: a refused status of a UDP socket

One arm of `ReadsTrue`: `udpStatus` refuses only a handle the program does not hold. The arm for the
status it answers (`UdpStatusOf`) is NOT here.

An arm of the clause, not the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}

theorem readsTrue_udpStatus_refused {m : PublicModel p} (reached : PublicReached p before m)
    (program : ProgramOf o s before g r) {handle : sockets.UdpHandle} {e : sockets.InvalidHandle}
    (ran : sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok (.Err e)) (r' : Records)
    (step : Step) : ReadsTrue o s r' g step (.udpStatus handle (.Err e)) := by
  have seen := UdpStatusObserved.of_run p.storage.udpEntries p.storage.udpLayer reached.udpQueuesRead ran
  cases seen with
  | stale refused =>
    intro held
    obtain ⟨entry, -, ⟨es, read, here⟩, tag⟩ := (program.udps handle).mp held
    exact udp_named_not_refused read here tag refused

#print axioms readsTrue_udpStatus_refused

end StackAccept
