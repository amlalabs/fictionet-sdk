import StackProofs.Top.Glue.PollNetTraceWriteProducer

/-! # The calls of IP listed for a step of one transport -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- The calls of IP listed for a step of this transport. -/
def turnStepCalls (p : PublicProfile) (turn : layer.Turn) (isIp : Bool) (now : time.Instant) (before : p.State) :
    Result (List (IpCallAt p.R p.MB)) :=
  match turn with
  | .First => tcpStepCalls p.driver p.tcp isIp now before.ifaceState.stack before.dev before.sockets.tcp.host
  | .Second => udpStepCalls p.driver p.udp isIp now before.ifaceState.stack before.dev before.sockets.udp.udp

end StackGlue.Poll
