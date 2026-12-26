import StackProofs.Effect.Sockets.TcpTableKept
import StackProofs.Effect.Sockets.Unblocked
import StackProofs.Effect.Stack.LearnNeighbour4
import FictionetStack.Groups.iface_InterfaceOf_bind_udp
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

/-! # What a call of the socket set keeps of the TCP table

The socket set's own calls, the interface's `sync_sockets` and the stack's `learn_neighbour4`: each gives back
a set whose TCP table keeps the one it had. The calls on a TCP socket go through `TcpTableKept`; the UDP
calls write the UDP table, a field beside the TCP table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect.Kept

variable {TM TE B G C O UM UE U P D A : Type} {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P D A} {ss : sockets.SocketSet TM UM TE B G C O UE U P D A}
variable {N : sockets.tcp.TcpSockets TM TE B G C O}

/-- `add_tcp`. -/
theorem add_tcp_leaves (kept : TableKept tcp N ss.tcp) :
    Answers (sockets.SocketSet.add_tcp tcp udp ss) (fun r => TableKept tcp N r.2.tcp) := by
  unfold sockets.SocketSet.add_tcp
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine add_tcp_leaves ?_); table_same)

/-- `remove_tcp`. -/
theorem remove_tcp_leaves {x1} (kept : TableKept tcp N ss.tcp) :
    Answers (sockets.SocketSet.remove_tcp tcp udp ss x1) (fun r => TableKept tcp N r.2.tcp) := by
  unfold sockets.SocketSet.remove_tcp
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine remove_tcp_leaves ?_); table_same)

/-- `release_tcp`. -/
theorem release_tcp_leaves {x1} (kept : TableKept tcp N ss.tcp) :
    Answers (sockets.SocketSet.release_tcp tcp udp ss x1) (fun r => TableKept tcp N r.2.tcp) := by
  unfold sockets.SocketSet.release_tcp
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine release_tcp_leaves ?_); table_same)

/-- `listen_fresh` adds a socket and listens on it, where a name is left. -/
theorem listen_fresh_leaves {x1 x2} (kept : TableKept tcp N ss.tcp) :
    Answers (sockets.listener.SocketSet.listen_fresh tcp udp ss x1 x2) (fun r => TableKept tcp N r.2.tcp) := by
  unfold sockets.listener.SocketSet.listen_fresh
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine listen_fresh_leaves ?_); table_same)

/-- `accept`. -/
theorem accept_leaves {x1} (kept : TableKept tcp N ss.tcp) :
    Answers (sockets.listener.SocketSet.accept tcp udp ss x1) (fun r => TableKept tcp N r.2.1.tcp) := by
  unfold sockets.listener.SocketSet.accept
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine accept_leaves ?_); table_same)

/-- `unblocked_cold` tells TCP and UDP that they may send. -/
theorem unblocked_cold_leaves (kept : TableKept tcp N ss.tcp) :
    Answers (sockets.upper.SocketSet.unblocked_cold tcp udp ss) (fun r => TableKept tcp N r.tcp) := by
  unfold sockets.upper.SocketSet.unblocked_cold
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine unblocked_cold_leaves ?_); table_same)

/-- `sync_sockets_slow` gives the sockets the stack's addresses, sizes and MTU. -/
theorem sync_sockets_slow_leaves {R MB : Usize} {x1 : iface.InterfaceOf R MB} (kept : TableKept tcp N ss.tcp) :
    Answers (iface.InterfaceOf.sync_sockets_slow tcp udp x1 ss) (fun r => TableKept tcp N r.tcp) := by
  unfold iface.InterfaceOf.sync_sockets_slow
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine sync_sockets_slow_leaves ?_); table_same)

/-- `sync_sockets`. -/
theorem sync_sockets_leaves {R MB : Usize} {x1 : iface.InterfaceOf R MB} (kept : TableKept tcp N ss.tcp) :
    Answers (iface.InterfaceOf.sync_sockets tcp udp x1 ss) (fun r => TableKept tcp N r.tcp) := by
  unfold iface.InterfaceOf.sync_sockets
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine sync_sockets_leaves ?_); table_same)

/-- `bind_udp` writes the UDP table. -/
theorem bind_udp_leaves {R MB : Usize} {x1 : iface.InterfaceOf R MB} {x2 x3} (kept : TableKept tcp N ss.tcp) :
    Answers (iface.InterfaceOf.bind_udp tcp udp x1 ss x2 x3) (fun r => TableKept tcp N r.2.tcp) := by
  unfold iface.InterfaceOf.bind_udp
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine bind_udp_leaves ?_); table_same)

/-- `add_udp` writes the UDP table. -/
theorem add_udp_leaves (kept : TableKept tcp N ss.tcp) :
    Answers (sockets.SocketSet.add_udp tcp udp ss) (fun r => TableKept tcp N r.2.tcp) := by
  unfold sockets.SocketSet.add_udp
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine add_udp_leaves ?_); table_same)

/-- `remove_udp` writes the UDP table. -/
theorem remove_udp_leaves {x1} (kept : TableKept tcp N ss.tcp) :
    Answers (sockets.SocketSet.remove_udp tcp udp ss x1) (fun r => TableKept tcp N r.2.tcp) := by
  unfold sockets.SocketSet.remove_udp
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine remove_udp_leaves ?_); table_same)

/-- `permit_ipv4_bootstrap` writes the UDP table. -/
theorem permit_ipv4_bootstrap_leaves {x1} (kept : TableKept tcp N ss.tcp) :
    Answers (sockets.SocketSet.permit_ipv4_bootstrap tcp udp ss x1) (fun r => TableKept tcp N r.2.tcp) := by
  unfold sockets.SocketSet.permit_ipv4_bootstrap
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine permit_ipv4_bootstrap_leaves ?_); table_same)

/-- `end_ipv4_bootstrap` writes the UDP table. -/
theorem end_ipv4_bootstrap_leaves {x1} (kept : TableKept tcp N ss.tcp) :
    Answers (sockets.SocketSet.end_ipv4_bootstrap tcp udp ss x1) (fun r => TableKept tcp N r.2.tcp) := by
  unfold sockets.SocketSet.end_ipv4_bootstrap
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine end_ipv4_bootstrap_leaves ?_); table_same)

/-- `learn_neighbour4` tells the sockets that they may send, which marks TCP's table. -/
theorem learn_neighbour4_leaves {R MB : Usize} {stack next : Stack R MB}
    {told : sockets.SocketSet TM UM TE B G C O UE U P D A} {address : U32} {link : Std.Array U8 6#usize}
    (ran : Stack.learn_neighbour4 (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp) stack ss address link =
      ok (next, told)) : TableKept tcp ss.tcp told.tcp := by
  obtain ⟨_, _, _, -, -, heard, -⟩ := StackEffect.learn_neighbour4_ran ran
  obtain ⟨_, _, -, -, rfl⟩ := StackEffect.socket_unblocked_ran heard
  exact .due (.of_touched (.refl _) rfl) rfl

end StackEffect.Kept
