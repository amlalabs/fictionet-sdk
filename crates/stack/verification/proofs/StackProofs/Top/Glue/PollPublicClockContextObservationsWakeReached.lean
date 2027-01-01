import FictionetStack.Groups.iface_InterfaceOf_poll_delay
import StackProofs.Effect.Stack.LastNow
import StackProofs.Top.Glue.PollPublicClockContextObservationsSequence

/-! # What both public wake reads answer -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Both public wake reads answer from one deadline at every timestamp, the least of the four layers, and return the
interface they were called on. -/
theorem public_wake_observed {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : ifaceOn! lm im} {ss : Socks} (ready : PublicWakeReady tcp udp ss) {lower tcpWake udpWake : U64}
    (lowerRead : Stack.lower_wake lm.mem im.mem s.stack = ok lower)
    (tcpRead : tcpHostWake tcp ss = ok tcpWake) (udpRead : udpLayerWake udp ss = ok udpWake) :
    ∃ wake, PublicWakeSelected tcp udp s ss wake ∧ ∀ timestamp, PublicWakeReads tcp udp s ss timestamp wake := by
  have upperRead := socket_wake ready tcpRead udpRead
  generalize upperIs : (if tcpWake < udpWake then tcpWake else udpWake) = upper at upperRead
  obtain ⟨wake, wakeIs⟩ : ∃ wake, (if lower < upper then lower else upper) = wake := ⟨_, rfl⟩
  have least : upper.val = min tcpWake.val udpWake.val := upperIs ▸ wake_min_val _ _
  refine ⟨wake, ⟨lower, tcpWake, udpWake, upper, lowerRead, tcpRead, udpRead, upperRead, least, ?_⟩, fun timestamp => ?_⟩
  · rw [← wakeIs, wake_min_val, least]
  have atEq := poll_at_eq lowerRead upperRead wakeIs timestamp
  obtain ⟨raw, rawRun, rawVal⟩ := Machines.as_millis_spec timestamp
  obtain ⟨base, at_, delay, baseRun, atRun, delayRun, answer⟩ :=
    public_wake_answer_of_formula s.stack.last_now timestamp wake (StackEffect.clampedNow s.stack raw) (by
      unfold StackEffect.clampedNow
      split <;> scalar_tac)
  rw [baseRun, rawRun, Std.bind_ok, Std.bind_ok, atRun] at atEq
  refine ⟨⟨at_, delay, atEq, ?_, answer⟩⟩
  unfold iface.InterfaceOf.poll_delay
  simp only [StackEffect.last_now_eq, Machines.as_micros_eq, Std.bind_ok, baseRun, atEq]
  cases at_ <;> exact delayRun

#print axioms public_wake_observed

end StackGlue.Poll
