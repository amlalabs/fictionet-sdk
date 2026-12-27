import StackProofs.Top.Accept.UdpNamesHeld
import StackProofs.Top.Glue.PollReturnsUdpReceive

/-! # The status of a UDP socket: what it is bound to

The fields `endpoint` and `isOpen` of `UdpStatusOf`, each in the text of the field, of a state in which the
rows are bound to what the program knows (`UdpNamesHeld`).

`queued` is in ReadsUdpStatusQueued.lean, `ready` and `readable` in ReadsUdpStatusReady.lean, `canSend`, `capacity` and
the arm of the clause in ReadsUdpStatus.lean. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle} {status : sockets.udp.UdpStatus}

theorem udpStatusOf_endpoint (reached : PublicReached p before m) (program : ProgramOf o s before g r)
    (names : UdpNamesHeld before g) (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok (.Ok status)) :
    status.endpoint = { address := g.bound handle, port := (g.port handle).elim 0#u16 Prod.snd } := by
  cases UdpStatusObserved.of_run p.storage.udpEntries p.storage.udpLayer reached.udpQueuesRead ran with
  | missing slot selected noRow =>
    have bound := names.selected program minted selected
    simp only [udpNames, udpNameAt, noRow, Std.bind_ok, Option.elim_none, ok.injEq, Prod.mk.injEq] at bound
    rw [← bound.1, ← bound.2]
  | socket slot _ row _ _ _ _ _ _ _ _ at_ =>
    have bound := names.selected program minted at_.selected
    simp only [udpNames, udpNameAt, at_.rowAt, Std.bind_ok, Option.elim_some, ok.injEq, Prod.mk.injEq] at bound
    rw [← bound.1, ← bound.2]

theorem udpStatusOf_isOpen (reached : PublicReached p before m) (program : ProgramOf o s before g r)
    (names : UdpNamesHeld before g) (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok (.Ok status)) :
    status.is_open = (g.port handle).isSome := by
  have port := congrArg (·.port) (udpStatusOf_endpoint reached program names minted ran)
  have opened : status.is_open = (status.endpoint.port != 0#u16) := by
    cases UdpStatusObserved.of_run p.storage.udpEntries p.storage.udpLayer reached.udpQueuesRead ran <;> rfl
  rw [opened, port]
  cases known : g.port handle with
  | none => rfl
  | some at_ => simpa using names.nonzero handle at_.1 at_.2 known

#print axioms udpStatusOf_endpoint
#print axioms udpStatusOf_isOpen

end StackAccept
