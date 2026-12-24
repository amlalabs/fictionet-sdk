import StackProofs.Acceptance.PublicCall
import StackProofs.Top.Glue.PollTcpTableRanConsume
import StackProofs.Top.Glue.PollEgressState

/-! # The host calls of a public call on the TCP table

`PublicCall.TcpCallsOf call calls`: the native code of `call` made the host calls `calls` on TCP, in
order, each with the answer TCP gave. For each call it is the function its own file names from the
path the code took (`tcpConsumeCalls`, PollTcpTableRanConsume.lean), so the list is one
(`PublicCall.TcpCallsOf.unique`).

STATED SO FAR: `tcpConsume`. For every other call it is `False`: nothing is said of them here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The host calls the native code of the call made on TCP. -/
def PublicCall.TcpCallsOf {before after : p.State} :
    PublicCall p before after → List (TcpSettleCall × TcpSettleAnswer) → Prop
  | .tcpConsume handle _ count _ _ _, calls => tcpConsumeCalls p.tcp before.sockets.tcp handle count = ok calls
  | _, _ => False

/-- The host calls of a call are one list. -/
theorem PublicCall.TcpCallsOf.unique {before after : p.State} {call : PublicCall p before after}
    {one two : List (TcpSettleCall × TcpSettleAnswer)} (first : call.TcpCallsOf one) (second : call.TcpCallsOf two) :
    one = two := by
  cases call <;> first
    | exact first.elim
    | exact Library.ok_inj (first.symm.trans second)

#print axioms PublicCall.TcpCallsOf.unique

end StackGlue.Poll
