import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Top.Glue.PollBareIpLoopbackUdpSizes
import StackProofs.Top.Glue.TcpPullQuiet

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

private abbrev mem := vecUdpMemory .Off
private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

theorem bare_ip_loopback_udp_waiting (ss : AppVecSockets) (a b : Row)
    (rows : ss.udp.udp.rows.slice.val = [a, b])
    (count : ss.udp.count ≠ 0#usize) (sendA : a.tx.len > 0#usize) :
    sockets.udp.UdpSockets.waiting udpMemory ss.udp = ok true := by
  have rowCount : sockets.udp.UdpSockets.rows udpMemory ss.udp = ok 2#usize :=
    (owned_two_rows.mpr rows).count
  have first := owned_udp_layer_row_at ss.udp.udp 0#usize a (by rw [rows]; rfl)
  have txLen : sockets.udp.UdpSockets.tx_len udpMemory ss.udp 0#usize = ok a.tx.len := by
    unfold sockets.udp.UdpSockets.tx_len
    exact thenOk first rfl
  have waiting : sockets.udp.UdpSockets.first_waiting udpMemory ss.udp = ok 0#usize := by
    unfold sockets.udp.UdpSockets.first_waiting
    apply thenOk rowCount
    rw [sockets.udp.UdpSockets.first_waiting_loop]
    simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte, txLen, Std.bind_ok, ite_eq_left sendA]
  unfold sockets.udp.UdpSockets.waiting
  rw [ite_eq_right count]
  apply thenOk rowCount
  have two : (2#usize : Usize) ≠ 1#usize := by decide
  rw [ite_eq_right two]
  have zeroNotMax : (0#usize : Usize) ≠ core.num.Usize.MAX := by
    intro eq
    have val := congrArg UScalar.val eq
    change 0 = Usize.max at val
    scalar_tac
  exact thenOk waiting (congrArg ok (bne_iff_ne.mpr zeroNotMax))

private theorem kept_by_udp_pull (ss : AppVecSockets) {a : Row} {m : Meta} {met : Slice Meta} {pay : Slice U8} (now : U64)
    (lone : UdpLayerTop.OnlySend mem ss.udp.udp 2#usize 0#usize a m met pay)
    (named : unspecified_source mem m ss.udp.udp.bootstrap = ok false)
    (sendable : Udp.sendable mem ss.udp.udp m = ok true) :
    sockets.udp.UdpSockets.pull_all udpMemory ss.udp now = ok (false, ss.udp) := by
  have pulled := lone.pull (UdpLayerTop.rows_ok (vecUdpStorageLaws .Off).rows) now named sendable
  have pull : sockets.udp.UdpSockets.pull_once udpMemory ss.udp now = ok (false, ss.udp) :=
    pull_once_unnoted (udp := udpMemory) (p := .Nothing) (out := ss.udp.udp) ss.udp pulled rfl
  exact (StackEffect.udpSockets_pull_all_several lone.count (by decide)).mpr (.last pull (.inr rfl))

/-- The first bare-IP maintenance pass retains the ready UDP send. An empty
link notice queue and an up-to-date IPv6 generation leave the stack unchanged. -/
theorem bare_ip_loopback_pull_phase {im : IpMemory} (s : ifaceOn! lm im) (ss : AppVecSockets)
    (a b : Row) (m : Meta) (met : Slice Meta) (pay : Slice U8)
    (rows : ss.udp.udp.rows.slice.val = [a, b]) (count : ss.udp.count ≠ 0#usize)
    (lone : UdpLayerTop.OnlySend mem ss.udp.udp 2#usize 0#usize a m met pay)
    (named : unspecified_source mem m ss.udp.udp.bootstrap = ok false)
    (sendable : Udp.sendable mem ss.udp.udp m = ok true)
    (noReports : ss.tcp.host.reports_owed = false) (noneDeferred : ss.tcp.host.deferred_mask = 0#u8)
    (noNotices : s.stack.link.owed_up_len = 0#usize) (linkLater : s.stack.last_now < s.stack.link_due)
    (sixCurrent : s.stack.ip.host.six.changes = s.stack.generation) :
    iface.InterfaceOf.pull_phase lm.mem im.mem vecTcpSocketsMemory udpMemory s ss =
      ok (false, s, { ss with udp_quiet := false }) := by
  have sendA : a.tx.len > 0#usize := by
    change 0 < a.tx.len.val
    simp [lone.view.len]
  have waiting := bare_ip_loopback_udp_waiting ss a b rows count sendA
  have udpPull := kept_by_udp_pull ss s.stack.last_now lone named sendable
  have tcpPull : sockets.tcp.TcpSockets.pull_reports vecTcpSocketsMemory ss.tcp s.stack.last_now =
      ok (false, ss.tcp) := tcp_pull_reports_quiet noReports (.inl noneDeferred)
  have transports : sockets.upper.SocketSet.pull_transports vecTcpSocketsMemory udpMemory ss s.stack.last_now =
      ok { ss with udp_quiet := false } :=
    StackEffect.socketSet_pull_transports_iff.mpr
      ⟨_, StackEffect.socketSet_pull_tcp_iff.mpr ⟨_, _, tcpPull, rfl⟩, .inr ⟨.inr waiting, _, _, udpPull, by simp⟩⟩
  have sync6 : Stack.sync6 lm.mem im.mem s.stack = ok (false, s.stack) := by
    unfold Stack.sync6 fictionet_layer_ip.Host.configured6
    simp [sixCurrent]
  have maintenance :
      Stack.poll_maintenance_now lm.mem im.mem (sockets.SocketSet.Insts.Fictionet_stackUpper vecTcpSocketsMemory udpMemory)
        s.stack ss = ok (false, s.stack, { ss with udp_quiet := false }) := by
    rw [poll_maintenance_now_eq]
    simp [noNotices, not_le.mpr linkLater, transports, sync6]
  rw [pull_phase_eq vecTcpSocketsMemory udpMemory s ss maintenance]
  rfl

#print axioms bare_ip_loopback_pull_phase

end StackGlue.Poll
