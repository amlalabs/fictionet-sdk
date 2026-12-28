import Library
import StorageLaws
import StackProofs.Top.Glue.PollPrepareQuiet
import StackProofs.Top.Glue.PollTurnDispatch
import TcpLayer.Top.Calls.QuietPrepare
import TcpLayer.Top.Wake.Reads
import FictionetStack.Groups.sockets_tcp_TcpSockets_egress_due
import FictionetStack.Groups.sockets_tcp_TcpSockets_rows
import FictionetStack.Groups.sockets_tcp_TcpSockets_mark_input
import FictionetLayerTcp.Groups.Tcp_single_row_idle_wake
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.Offer
import FictionetStack.Groups.sockets_tcp_TcpSockets_egress_done
import FictionetStack.Groups.sockets_tcp_TcpSockets_quiet_wake

/-! Core invariants and quiet-prepare proofs for cached TCP and UDP egress
guards (`due_at`, `udp_quiet`, `waiting`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Definitions

variable {TM UM TE UE B G C O U P Rows Addr : Type}

/-- Concrete reasons why a TCP host offers no frame at `now` when its
reservation is already empty. -/
def TcpQuietReason
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (host : fictionet_layer_tcp.Tcp TM B G C O) (now : U64) : Prop :=
  (∃ wake,
    fictionet_layer_tcp.Tcp.single_row_idle_wake mem host = ok wake ∧
    wake ≠ 0#u64 ∧ now < wake ∧ host.clock < wake) ∨
  (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok 0#usize ∧
    host.owed_len = 0#usize ∧ host.deferred_mask = 0#u8) ∨
  (∃ count,
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok count ∧
    host.owed_len = 0#usize ∧ host.deferred_mask = 0#u8 ∧
    ∀ (i : Usize) row, i < count →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row) →
      row.owes = false ∧ now < row.incarnation.timers.wake ∧
        host.clock < row.incarnation.timers.wake) ∨
  (host.deferred_mask ≠ 0#u8 ∧
    host.clock = host.deferred_at ∧
    TcpLayerStepClock.clockAt now ≤ host.clock ∧
    ¬ TcpEffect.chosenOwed host < host.owed_len ∧
    ∃ count,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok count ∧
      ∀ (i : Usize) row, i < count →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row) →
        row.owes = false ∧ host.clock < row.incarnation.timers.wake)

/-- Raw source invariant for `TcpSockets.due_at`: either already due at `now`,
written by `single_row_idle_wake`, written by `quiet_wake` (`count ≤ 1`), or
backed by an all-quiet table whose wakes are at least `due_at`. This shape is
preserved unconditionally by `single_row_idle_wake`, `egress_done`, and
`mark_input`. -/
def TcpDueCacheRaw
    (tcp : sockets.TcpMemory TM TE B G C O)
    (ts : sockets.tcp.TcpSockets TM TE B G C O) (now : U64) : Prop :=
  ts.due_at ≤ now ∨
  (fictionet_layer_tcp.Tcp.single_row_idle_wake tcp.fictionet_layer_tcpmemoryMemoryInst ts.host =
      ok ts.due_at ∧ ts.due_at ≠ 0#u64) ∨
  (∃ count,
    tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      ts.host.rows = ok count ∧
    count ≤ 1#usize ∧
    (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).wake ts.host = ok ts.due_at) ∨
  (ts.host.owed_len = 0#usize ∧ ts.host.deferred_mask = 0#u8 ∧
    ∃ count,
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
        ts.host.rows = ok count ∧
      ∀ (i : Usize) row, i < count →
        tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
          ts.host.rows i = ok (some row) →
        row.owes = false ∧ ts.due_at ≤ row.incarnation.timers.wake)

/-- Semantic soundness of `TcpSockets.due_at` at `now`: whenever `egress_due`
returns `false` (`now < due_at`), TCP has no reservation, its clock is at most
`now`, and a concrete quiet-prepare reason holds. -/
def TcpDueCacheOk
    (tcp : sockets.TcpMemory TM TE B G C O)
    (ts : sockets.tcp.TcpSockets TM TE B G C O) (now : U64) : Prop :=
  ts.due_at ≤ now ∨
  (now < ts.due_at ∧
    ts.host.prepared = .Nothing ∧
    ts.host.clock ≤ now ∧
    TcpQuietReason tcp.fictionet_layer_tcpmemoryMemoryInst ts.host now)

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
