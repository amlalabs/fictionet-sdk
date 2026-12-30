import Library
import StorageLaws
import StackProofs.Top.Glue.PollPrepareQuiet
import StackProofs.Top.Glue.PollTurnDispatch
import TcpLayer.Top.Wake.Reads
import FictionetStack.Groups.sockets_tcp_TcpSockets_egress_due
import FictionetStack.Groups.sockets_tcp_TcpSockets_rows
import FictionetStack.Groups.sockets_tcp_TcpSockets_mark_input
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.Offer
import FictionetStack.Groups.sockets_tcp_TcpSockets_egress_done

/-! Core invariants of the cached UDP egress guards (`udp_quiet`, `waiting`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Definitions

variable {TM UM TE UE B G C O U P Rows Addr : Type}

/-- When no named UDP sockets exist, every table slot has an empty TX queue. -/
def UdpNoNamedEmpty
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (us : sockets.udp.UdpSockets UM UE U P Rows Addr) : Prop :=
  ∀ count,
    udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      us.udp.rows = ok count →
    us.count = 0#usize →
    ∀ (i : Usize) sock, i < count →
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
        us.udp.rows i = ok (some sock) →
      sock.tx.len = 0#usize

/-- Soundness of the cached `udp_quiet` flag set by `SocketSet.pull_transports`. -/
def UdpQuietCacheOk
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) : Prop :=
  ss.udp_quiet = true →
    ss.udp.udp.send_error = none ∧
    sockets.udp.UdpSockets.waiting udp ss.udp = ok false

end Definitions

end StackGlue.Poll
