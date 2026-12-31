import StackProofs.Acceptance.PublicCall
import StackProofs.Top.Glue.PollTcpTableRanConsume
import StackProofs.Top.Glue.PollEgressState
import StackProofs.Top.Glue.PollTcpTableRanClose
import StackProofs.Top.Glue.PollTcpTableRanSettings
import StackProofs.Top.Glue.PollTcpTableRanRecvSlice
import StackProofs.Top.Glue.PollTcpTableRanSendSlice
import StackProofs.Top.Glue.PollTcpTableRanSendWritten
import StackProofs.Top.Glue.PollTcpTableRanOpen
import StackProofs.Top.Glue.PollTcpTableRanConnect
import StackProofs.Top.Glue.PollTcpTableRanAdd

/-! # The host calls of a public call on the TCP table

`PublicCall.TcpCallsOf call calls`: the native code of `call` made the host calls `calls` on TCP, in
order, each with the answer TCP gave. For each call it is the function its own file names from the
path the code took (`tcpConsumeCalls`, PollTcpTableRanConsume.lean), so the list is one
(`PublicCall.TcpCallsOf.unique`).

STATED SO FAR: `tcpConsume`, `abortTcp`, `closeTcp`, `tcpSendRoom` (which makes no host call: it lends the
free room of the row), `setTcpOptions`, `tcpRecvSlice`, `tcpSendSlice`, `removeTcp`, `releaseTcp`, `listen`,
`connect`, `addTcp` and `tcpSendWritten`. For every other call it is `False`: nothing is said of them here. A call on a
listener is made of these (PollPublicListenerSteps.lean).

NO HOST CALL: `connect` sets the host's device MTU before its OPEN, and `addTcp` may make the table one row
longer. Neither is a call of TCP's host interface, so neither stands in the list.

THE PULL THAT GAVE NOTHING. `pull_reports` asks the host for a report until it gives none. Each ask is a
host call and stands in the list (`tcpPullCalls`, PollTcpTableRanPull.lean), the last one too, which
answers "nothing"; so a call that runs `pull_reports` on a host with no report owed has one pull in its
list, not none.

A PLACE WITH NO ROW is named by one function, `tcpPlaceName`, at every such site (`abort`, `close`, and
the ABORT of `remove` and of `listen` after a TIME-WAIT).

A NAME THE CODE DID NOT USE. `abort` calls TCP's ABORT "at a place", not the host interface's ABORT of a
name, and `close` its CLOSE the same way. Where the place holds no row, or a closed or orphaned one,
  TCP refuses and no name was in play.
TCP's history has only ABORT of a name, so the call stands there as ABORT of a name no row at the place
has, answered "connection does not exist" (`tcpPlaceName`, PollPublicTcpLifecycleStreamRows.lean:
generation 0, or 1 where the row's is 0). The generation is fixed by that definition, not by the run:
any generation other than the row's gives the same host run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The host calls the native code of the call made on TCP. -/
def PublicCall.TcpCallsOf {before after : p.State} :
    PublicCall p before after → List (TcpSettleCall × TcpSettleAnswer) → Prop
  | .tcpConsume handle _ count _ _ _, calls => tcpConsumeCalls p.tcp before.sockets.tcp handle count = ok calls
  | .abortTcp handle _ _ _ _, calls => tcpAbortCalls p.tcp before.sockets.tcp handle = ok calls
  | .closeTcp handle _ _ _ _, calls => tcpCloseCalls p.tcp before.sockets.tcp handle = ok calls
  | .tcpSendRoom .., calls => calls = []
  | .setTcpOptions handle _ options _ _ _, calls => tcpSetOptionsCalls p.tcp before.sockets.tcp handle options = ok
      calls
  | .tcpRecvSlice handle _ out _ _ _ _, calls =>
    tcpRecvSliceCalls p.tcp p.storage.tcpLayer before.sockets.tcp handle out = ok calls
  | .tcpSendSlice handle _ data _ _ _, calls => tcpSendSliceCalls p.tcp before.sockets.tcp handle data = ok calls
  | .tcpSendWritten handle _ count _ _ _, calls =>
    tcpSendWrittenCalls p.tcp p.storage.tcpLayer before.sockets.tcp handle count = ok calls
  | .removeTcp handle _ _ _ _, calls => tcpRemoveTcpCalls p.tcp before.sockets.tcp handle = ok calls
  | .releaseTcp handle _ _ _ _, calls => tcpReleaseTcpCalls p.tcp before.sockets.tcp handle = ok calls
  | .listen handle _ endpoint _ _ _, calls => tcpListenCalls p.tcp before.sockets.tcp handle endpoint = ok calls
  | .connect handle _ remote endpoint _ _ _ _, calls =>
    tcpConnectCalls p.tcp before.sockets.tcp handle before.ifaceState.cx before.ifaceState.stack remote endpoint =
      ok calls
  | .addTcp buffers _ _ _, calls => tcpAddCalls p.tcp before.sockets.tcp buffers = ok calls
  | _, _ => False

/-- The host calls of a call are one list. -/
theorem PublicCall.TcpCallsOf.unique {before after : p.State} {call : PublicCall p before after}
    {one two : List (TcpSettleCall × TcpSettleAnswer)} (first : call.TcpCallsOf one) (second : call.TcpCallsOf two) :
    one = two := by
  cases call <;> first
    | exact first.elim
    | exact Library.ok_inj (first.symm.trans second)
    | exact first.trans second.symm

#print axioms PublicCall.TcpCallsOf.unique

end StackGlue.Poll
