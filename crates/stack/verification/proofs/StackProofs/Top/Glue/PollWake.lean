import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Facade.Clock
import TcpLayer.Top.Wake.Reads
import StackProofs.Top.Glue.PollRelation
import FictionetStack.Groups.Stack_lower_wake
import FictionetStack.Groups.sockets_tcp_TcpSockets_live
import Library
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Effect.Stack.LastNow
import Millis
import FictionetStack.Groups.Stack_next_poll_ms
import FictionetStack.Groups.iface_InterfaceOf_poll_at
import FictionetStack.Groups.sockets_upper_SocketSet_wake

/-! Public wake readback (`poll_at`) against the deadlines of the layers. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

variable {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed} {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
  {s : ifaceOn! lm im} {socketSet : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
  {lowerWake upperWake wake : U64}

/-- Public `poll_at` reads the least deadline and answers no earlier than the time it counts from. -/
theorem poll_at_eq
    (hLower : Stack.lower_wake lm.mem im.mem s.stack = ok lowerWake)
    (hSocketWake : sockets.upper.SocketSet.wake tcpMem udpMem socketSet = ok upperWake)
    (wakeIs : (if lowerWake < upperWake then lowerWake else upperWake) = wake) (timestamp : fictionet_core.Time) :
    iface.InterfaceOf.poll_at lm.mem im.mem tcpMem udpMem s timestamp socketSet = (do
      let base ← facade.effective s.stack.last_now timestamp
      let raw ← fictionet_core.Time.as_millis timestamp
      facade.poll_at base
        (if wake = core.num.U64.MAX then none
          else if wake < StackEffect.clampedNow s.stack raw then some (StackEffect.clampedNow s.stack raw)
          else some wake)) := by
  have least : (if lowerWake < upperWake then ok lowerWake else ok upperWake : Result U64) = ok wake := by
    rw [← wakeIs]
    split <;> rfl
  unfold iface.InterfaceOf.poll_at Stack.next_poll_ms
  simp only [StackEffect.last_now_eq, StackEffect.clamped_now_eq, hSocketWake, hLower, least, Std.bind_ok]
  by_cases never : wake = core.num.U64.MAX
  · simp only [ite_eq_left never, Std.bind_ok]
  · simp only [ite_eq_right never, ← apply_ite (Result.ok (α := Option U64)), Std.bind_ok]

#print axioms poll_at_eq

end StackGlue.Poll
