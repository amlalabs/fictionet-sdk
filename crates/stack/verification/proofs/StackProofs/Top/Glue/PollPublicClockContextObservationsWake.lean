import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicClockContextObservationsTime
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Effect.Time.TotalMicros

/-! # The deadline that both public wake reads answer from

`PublicWakeSelected`: it is the least of the deadlines of the layers below, TCP and UDP. The fast path of the socket set may
skip a transport, whose deadline is never then (`socket_wake`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The deadline of the TCP host of a socket set. -/
abbrev tcpHostWake (tcp : sockets.TcpMemory TM TE B G C O) (ss : Socks) : Result U64 :=
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
    tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host

/-- The deadline of the UDP layer of a socket set. -/
abbrev udpLayerWake (udp : sockets.UdpMemory UM UE U P Rows Addr) (ss : Socks) : Result U64 :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
    udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp

/-- The two facts under which the socket set may skip a transport's deadline. -/
structure PublicWakeReady (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (ss : Socks) : Prop where
  tcpIdle : ss.tcp.count = 0#usize → ss.tcp.pending = false → tcpHostWake tcp ss = ok core.num.U64.MAX
  udpIdle : ss.udp.count = 0#usize → udpLayerWake udp ss = ok core.num.U64.MAX

/-- Where the deadline comes from: each layer's own deadline, the one the
socket set answers, and the least of them. -/
structure PublicWakeSelected (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : ifaceOn! lm im) (ss : Socks)
    (wake : U64) : Prop where
  layers : ∃ lower tcpWake udpWake socketWake, Stack.lower_wake lm.mem im.mem s.stack = ok lower ∧
    tcpHostWake tcp ss = ok tcpWake ∧ udpLayerWake udp ss = ok udpWake ∧
    sockets.upper.SocketSet.wake tcp udp ss = ok socketWake ∧
    socketWake.val = min tcpWake.val udpWake.val ∧
    wake.val = min lower.val (min tcpWake.val udpWake.val)

/-- What both public wake reads answer, with the interface they return. -/
structure PublicWakeReads (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : ifaceOn! lm im) (ss : Socks)
    (timestamp : time.Instant) (wake : U64) : Prop where
  reads : ∃ at_ delay, iface.InterfaceOf.poll_at lm.mem im.mem tcp udp s timestamp ss = ok (at_, s) ∧
    iface.InterfaceOf.poll_delay lm.mem im.mem tcp udp s timestamp ss = ok (delay, s) ∧
    PublicWakeAnswer s.stack.last_now timestamp wake at_ delay

/-- The least of two deadlines as the native comparisons choose it. -/
theorem wake_min_val (a b : U64) : (if a < b then a else b).val = min a.val b.val := by
  by_cases lt : a < b
  · have : a.val < b.val := lt
    rw [ite_eq_left lt]; omega
  · have : ¬ a.val < b.val := lt
    rw [ite_eq_right lt]; omega

/-- The socket set answers the lesser deadline of the transports: the one that it skips is never. -/
theorem socket_wake {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr} {ss : Socks}
    {tcpWake udpWake : U64} (ready : PublicWakeReady tcp udp ss)
    (tcpRead : tcpHostWake tcp ss = ok tcpWake) (udpRead : udpLayerWake udp ss = ok udpWake) :
    sockets.upper.SocketSet.wake tcp udp ss = ok (if tcpWake < udpWake then tcpWake else udpWake) := by
  have tcpNever (count : ¬ ss.tcp.count > 0#usize) (pending : ss.tcp.pending = false) : tcpWake = core.num.U64.MAX :=
    Library.ok_inj (tcpRead.symm.trans (ready.tcpIdle (by scalar_tac) pending))
  have udpNever (count : ¬ ss.udp.count > 0#usize) : udpWake = core.num.U64.MAX :=
    Library.ok_inj (udpRead.symm.trans (ready.udpIdle (by scalar_tac)))
  unfold tcpHostWake at tcpRead
  unfold udpLayerWake at udpRead
  unfold sockets.upper.SocketSet.wake sockets.tcp.TcpSockets.live facade.select_transport_wake
  by_cases tcpCount : ss.tcp.count > 0#usize <;> cases pending : ss.tcp.pending <;>
    by_cases udpCount : ss.udp.count > 0#usize <;>
    simp_all [lift, core.convert.num.FromUsizeBool.from, ← apply_ite ok]

end StackGlue.Poll
