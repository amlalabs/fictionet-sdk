import StackProofs.Top.Glue.PollNetTraceWriteProducer

/-! # The calls of IP listed for a step of one transport -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- The calls of IP listed for a step of this transport. -/
def turnStepCalls (p : PublicProfile) (turn : layer.Turn) (isIp : Bool) (now : fictionet_core.Time) (before : p.State) :
    Result (List (IpCallAt p.ip)) :=
  match turn with
  | .First => tcpStepCalls p.driver p.tcp p.udp isIp now before.ifaceState before.dev before.sockets
  | .Second => udpStepCalls p.driver p.tcp p.udp isIp now before.ifaceState before.dev before.sockets

end StackGlue.Poll
