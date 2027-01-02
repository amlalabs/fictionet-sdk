import StackProofs.Effect.Tx.InsideIdle
import StackProofs.Effect.Tx.InsideRun
import StackProofs.Lemmas.StackMemory
import StackProofs.Top.Glue.PollEgressState

/-! # What IP owes the host itself, settled -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- What IP owes the host itself is settled, so that none of it is offered to the device. -/
inductive PhaseSettles (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (start : EgressState lm im D TM UM TE UE B G C O U P Rows Addr) : EgressState lm im D TM UM TE UE B G C O U P Rows Addr → Prop
  | mk {stack set} (call : StackEffect.Tx.settleDue (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp)
      start.ifaceState.stack start.sockets = ok (stack, set)) :
      PhaseSettles tcp udp start { start with ifaceState := { start.ifaceState with stack }, sockets := set }

/-- Nothing is owed and no reassembly is over: nothing changes. -/
theorem PhaseSettles.idle {start : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
    (none_ : start.ifaceState.stack.ip.host.icmp.len = 0#usize)
    (later : start.ifaceState.stack.last_now < start.ifaceState.stack.ip.reasm.earliest) :
    PhaseSettles tcp udp start start :=
  .mk (by simp only [StackEffect.Tx.settleDue, StackEffect.Tx.inside_due_idle none_ later, Std.bind_ok, Bool.false_eq_true,
    ↓reduceIte])

end StackGlue.Poll
