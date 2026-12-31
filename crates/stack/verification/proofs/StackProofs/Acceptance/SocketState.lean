import StackProofs.Acceptance.Program

/-! # The state of a TCP socket, from TCP's record

The state of a connection is the one of RFC 9293 3.3.2, read from the record by the functions `rfc/tcp`
has for each state (`stateOf`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

noncomputable section

open Classical

/-- The state of a connection with this log (RFC 9293 3.3.2). -/
def stateOf (a : Agreed) (log : List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage)) : sockets.tcp.State :=
  let trace := proj (entries log)
  if ended trace then .Closed
  else match phase a trace with
    | .start => if pastListen log then .SynSent else .Listen
    | .synSent => .SynSent
    | .synReceived => .SynReceived
    | .synchronized =>
      if timeWait a trace then .TimeWait
      else if TcpProtoSpec.closing a trace then .Closing
      else if finWait2 a trace then .FinWait2
      else if activeClose a trace then .FinWait1
      else if lastAck a trace then .LastAck
      else if (peerFinSeq a trace).isSome then .CloseWait
      else .Established

/-- The socket `h` is in `state`. One that never opened a connection is CLOSED. One that owes the reset that ends it (RFC 1122
4.2.2.13) is over already. -/
def TcpStateNow (o : Offsets) (s : Settings) (r : Records) (g : Program) (h : sockets.TcpHandle) (state : sockets.tcp.State) : Prop :=
  match g.nm h with
  | none => state = .Closed
  | some nm => ConnectionNow o s r nm fun c log => state = stateOf c.agreed log ∨
      (awaitingRstClose (proj (entries log)) = true ∧ state = .Closed)

end

end StackAccept
