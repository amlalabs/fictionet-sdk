import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.TcpOnClock
import StackProofs.Top.Glue.PollNetTraceTurnStarts

/-! # The clock of the stack at a step of a call is the time of the call -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

theorem CallRan.turn_time (c : CallRan o s n call m next seen entries calls items g r step) {turn : p.TransportTurn} {dev : p.D}
    {at_ : PublicModel p} (starts : TurnStarts after.ifaceState turn)
    (reached : PublicReached p ⟨turn.iface, dev, turn.sockets⟩ at_) :
    Machines.callTime turn.iface.stack.last_now = msOf step.now := by
  rw [StackAcceptJoin.callTime_now reached, show turn.iface.now = after.ifaceState.now from congrArg (·.2.2) starts.apart,
    c.ran.shown.clock_after]

end StackAccept
