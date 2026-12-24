import StackProofs.Effect.Sockets.TcpTableClockKept
import StackProofs.Effect.Sockets.Unblocked
import StackProofs.Effect.Stack.LearnNeighbour4
import FictionetStack.Groups.iface_InterfaceOf_sync_sockets
import FictionetStack.Groups.iface_InterfaceOf_sync_sockets_slow
import FictionetStack.Groups.sockets_SocketSet_add_tcp
import FictionetStack.Groups.sockets_SocketSet_add_udp
import FictionetStack.Groups.sockets_SocketSet_end_ipv4_bootstrap
import FictionetStack.Groups.sockets_SocketSet_release_tcp
import FictionetStack.Groups.sockets_SocketSet_remove_tcp
import FictionetStack.Groups.sockets_SocketSet_remove_udp
import FictionetStack.Groups.sockets_listener_SocketSet_accept
import FictionetStack.Groups.sockets_listener_SocketSet_listen_fresh
import FictionetStack.Groups.sockets_udp_BootstrapError
import FictionetStack.Groups.sockets_upper_SocketSet_unblocked_cold

/-! # No call of the socket set but a poll's moves the TCP table's clock or takes a mark back

The socket set's own calls, the interface's `sync_sockets` and the stack's `learn_neighbour4`: each gives back
a set whose TCP table is `MarksKept` from the one it had. The calls on a TCP socket go through `TcpTableClockKept`; the UDP
calls write the UDP table, a field beside the TCP table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect.ClockKept

variable {TM TE B G C O UM UE U P D A : Type} {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P D A} {ss : sockets.SocketSet TM UM TE B G C O UE U P D A} {o : sockets.tcp.TcpSockets TM TE B G C O}

/-- `add_tcp`. -/
theorem add_tcp_leaves (at_ : MarksKept o ss.tcp) :
    Answers (sockets.SocketSet.add_tcp tcp udp ss) (fun r => MarksKept o r.2.tcp) := by
  unfold sockets.SocketSet.add_tcp
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine add_tcp_leaves ?_); clock_same)

/-- `remove_tcp`. -/
theorem remove_tcp_leaves {x1} (at_ : MarksKept o ss.tcp) :
    Answers (sockets.SocketSet.remove_tcp tcp udp ss x1) (fun r => MarksKept o r.2.tcp) := by
  unfold sockets.SocketSet.remove_tcp
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine remove_tcp_leaves ?_); clock_same)

/-- `release_tcp`. -/
theorem release_tcp_leaves {x1} (at_ : MarksKept o ss.tcp) :
    Answers (sockets.SocketSet.release_tcp tcp udp ss x1) (fun r => MarksKept o r.2.tcp) := by
  unfold sockets.SocketSet.release_tcp
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine release_tcp_leaves ?_); clock_same)

/-- `listen_fresh` adds a socket and listens on it, and removes it when it is refused. -/
theorem listen_fresh_leaves {x1 x2} (at_ : MarksKept o ss.tcp) :
    Answers (sockets.listener.SocketSet.listen_fresh tcp udp ss x1 x2) (fun r => MarksKept o r.2.tcp) := by
  unfold sockets.listener.SocketSet.listen_fresh
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine listen_fresh_leaves ?_); clock_same)

/-- `accept`. -/
theorem accept_leaves {x1} (at_ : MarksKept o ss.tcp) :
    Answers (sockets.listener.SocketSet.accept tcp udp ss x1) (fun r => MarksKept o r.2.1.tcp) := by
  unfold sockets.listener.SocketSet.accept
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine accept_leaves ?_); clock_same)

/-- `unblocked_cold` tells TCP and UDP that they may send. -/
theorem unblocked_cold_leaves (at_ : MarksKept o ss.tcp) :
    Answers (sockets.upper.SocketSet.unblocked_cold tcp udp ss) (fun r => MarksKept o r.tcp) := by
  unfold sockets.upper.SocketSet.unblocked_cold
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine unblocked_cold_leaves ?_); clock_same)

/-- `sync_sockets_slow` gives the sockets the stack's addresses, sizes and MTU. -/
theorem sync_sockets_slow_leaves {R MB : Usize} {x1 : iface.InterfaceOf R MB} (at_ : MarksKept o ss.tcp) :
    Answers (iface.InterfaceOf.sync_sockets_slow tcp udp x1 ss) (fun r => MarksKept o r.tcp) := by
  unfold iface.InterfaceOf.sync_sockets_slow
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine sync_sockets_slow_leaves ?_); clock_same)

/-- `sync_sockets`. -/
theorem sync_sockets_leaves {R MB : Usize} {x1 : iface.InterfaceOf R MB} (at_ : MarksKept o ss.tcp) :
    Answers (iface.InterfaceOf.sync_sockets tcp udp x1 ss) (fun r => MarksKept o r.tcp) := by
  unfold iface.InterfaceOf.sync_sockets
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine sync_sockets_leaves ?_); clock_same)

/-- `add_udp` writes the UDP table. -/
theorem add_udp_leaves (at_ : MarksKept o ss.tcp) :
    Answers (sockets.SocketSet.add_udp tcp udp ss) (fun r => MarksKept o r.2.tcp) := by
  unfold sockets.SocketSet.add_udp
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine add_udp_leaves ?_); clock_same)

/-- `remove_udp` writes the UDP table. -/
theorem remove_udp_leaves {x1} (at_ : MarksKept o ss.tcp) :
    Answers (sockets.SocketSet.remove_udp tcp udp ss x1) (fun r => MarksKept o r.2.tcp) := by
  unfold sockets.SocketSet.remove_udp
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine remove_udp_leaves ?_); clock_same)

/-- `permit_ipv4_bootstrap` writes the UDP table. -/
theorem permit_ipv4_bootstrap_leaves {x1} (at_ : MarksKept o ss.tcp) :
    Answers (sockets.SocketSet.permit_ipv4_bootstrap tcp udp ss x1) (fun r => MarksKept o r.2.tcp) := by
  unfold sockets.SocketSet.permit_ipv4_bootstrap
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine permit_ipv4_bootstrap_leaves ?_); clock_same)

/-- `end_ipv4_bootstrap` writes the UDP table. -/
theorem end_ipv4_bootstrap_leaves {x1} (at_ : MarksKept o ss.tcp) :
    Answers (sockets.SocketSet.end_ipv4_bootstrap tcp udp ss x1) (fun r => MarksKept o r.2.tcp) := by
  unfold sockets.SocketSet.end_ipv4_bootstrap
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine end_ipv4_bootstrap_leaves ?_); clock_same)

/-- `learn_neighbour4` tells the sockets that they may send: TCP's table gets three marks and the layer's
answer. -/
theorem learn_neighbour4_kept {R MB : Usize} {stack next : Stack R MB} {told : sockets.SocketSet TM UM TE B G C O UE U P D A}
    {address : U32} {link : Std.Array U8 6#usize}
    (ran : Stack.learn_neighbour4 (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp) stack ss address link =
      ok (next, told)) : MarksKept ss.tcp told.tcp := by
  obtain ⟨_, _, _, -, -, heard, -⟩ := StackEffect.learn_neighbour4_ran ran
  obtain ⟨_, _, -, -, rfl⟩ := StackEffect.socket_unblocked_ran heard
  exact .of_touched (was := ss.tcp.touched) (.refl ss.tcp) rfl

end StackEffect.ClockKept
