import StackProofs.Top.Glue.PollPublicActiveUdpWakeFacade

/-! # Both public wake reads while UDP is active

`poll_at` and `poll_delay` at any timestamp, at any occupancy of the UDP table.
The TCP deadline and its idle fact are inputs, as in `PublicWakeReady`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

variable (tcp udp) in
/-- The public wake at one state, with the UDP branch that gave its part. -/
structure ActiveUdpWakeObserved (s : iface.InterfaceOf R MB) (ss : Socks) (lower tcpWake udpWake wake : U64) :
    Prop where
  branch : UdpFacadeBranch udp ss udpWake
  answer : UdpWakeAnswer udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp udpWake
  socketSet : sockets.upper.SocketSet.wake tcp udp ss = ok (if tcpWake < udpWake then tcpWake else udpWake)
  least : wake.val = min lower.val (min tcpWake.val udpWake.val)
  joined : ∀ (control : Control) (joined : Layers), RelatedByRows TcpRows s ss control joined →
    ifaceWake tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst R MB joined = ok wake
  selected : PublicWakeSelected tcp udp s ss wake
  reads : ∀ timestamp, PublicWakeReads tcp udp s ss timestamp wake

/-- The observation at any occupied UDP table. -/
theorem active_udp_wake_observed
    (rowsLaw : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s : iface.InterfaceOf R MB} {ss : Socks} {capacity : Usize} {lower tcpWake : U64}
    (table : UdpSocketOccupiedTable udp ss.udp capacity)
    (tcpIdle : ss.tcp.count = 0#usize → ss.tcp.pending = false → tcpHostWake tcp ss = ok core.num.U64.MAX)
    (lowerRead : Stack.lower_wake s.stack = ok lower) (tcpRead : tcpHostWake tcp ss = ok tcpWake) :
    ∃ udpWake wake, ActiveUdpWakeObserved tcp udp s ss lower tcpWake udpWake wake := by
  sorry

/-- A queued datagram that may be tried now makes both reads answer at once, at
every timestamp, whatever the other layers wait for. -/
theorem ActiveUdpWakeObserved.ready_due_now {s : iface.InterfaceOf R MB} {ss : Socks}
    {lower tcpWake udpWake wake : U64} (seen : ActiveUdpWakeObserved tcp udp s ss lower tcpWake udpWake wake)
    (ready : ∃ i sock, UdpTxRow udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp.rows i sock ∧
      (ss.udp.udp.deferred_at = core.num.U64.MAX ∨ sock.deferred = false)) (timestamp : time.Instant) :
    wake = 0#u64 ∧ ∃ at_, at_.micros.val = readMicros s.stack.last_now timestamp ∧
      iface.InterfaceOf.poll_at tcp udp s timestamp ss = ok (some at_, s) ∧
      iface.InterfaceOf.poll_delay tcp udp s timestamp ss = ok (some { micros := 0#u64 }, s) := by
  sorry

/-- With every queued row deferred, the reads take the least of the other
deadlines and one before the maximum, and always name an instant. -/
theorem ActiveUdpWakeObserved.held_reads {s : iface.InterfaceOf R MB} {ss : Socks}
    {lower tcpWake udpWake wake : U64} (seen : ActiveUdpWakeObserved tcp udp s ss lower tcpWake udpWake wake)
    (recorded : ss.udp.udp.deferred_at ≠ core.num.U64.MAX)
    (some_ : ∃ i sock, UdpTxRow udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp.rows i sock)
    (all : ∀ i sock, UdpTxRow udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp.rows i sock →
      sock.deferred = true) (timestamp : time.Instant) :
    wake.val = min lower.val (min tcpWake.val (U64.max - 1)) ∧ ∃ at_ delay,
      iface.InterfaceOf.poll_at tcp udp s timestamp ss = ok (some at_, s) ∧
      iface.InterfaceOf.poll_delay tcp udp s timestamp ss = ok (some delay, s) ∧
      PublicWakeAnswer s.stack.last_now timestamp wake (some at_) (some delay) := by
  sorry

/-- Neither read names an instant exactly when the lower layers and TCP have no
deadline and every UDP send queue is empty. -/
theorem ActiveUdpWakeObserved.never_iff {s : iface.InterfaceOf R MB} {ss : Socks}
    {lower tcpWake udpWake wake : U64} (seen : ActiveUdpWakeObserved tcp udp s ss lower tcpWake udpWake wake)
    (timestamp : time.Instant) :
    (iface.InterfaceOf.poll_at tcp udp s timestamp ss = ok (none, s) ∧
      iface.InterfaceOf.poll_delay tcp udp s timestamp ss = ok (none, s)) ↔
    (lower = core.num.U64.MAX ∧ tcpWake = core.num.U64.MAX ∧
      ∀ i sock, ¬ UdpTxRow udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp.rows i sock) := by
  sorry

end StackGlue.Poll
