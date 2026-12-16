import StackProofs.Top.Glue.PollBareIpLoopbackUdpSizes
import UdpLayer.Effect.Unsendable

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev mem := vecUdpMemory .Off
private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev metaRead := mem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev metaWrite := mem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev payloadWrite := mem.coreconvertAsMutSelf_PayloadSliceU8Inst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

theorem bare_ip_loopback_next_sender (u : AppVecUdpState) (a b : Row)
    (rows : u.rows.slice.val = [a, b]) (sendA : a.tx.len > 0#usize) (emptyB : b.tx.len = 0#usize) :
    Udp.next_sender mem u = ok (some 0#usize) := by
  have count := owned_udp_layer_two_rows u a b rows
  have first := owned_udp_layer_row_at u 0#usize a (by rw [rows]; rfl)
  have second := owned_udp_layer_row_at u 1#usize b (by rw [rows]; rfl)
  have scan0 : Udp.next_sender_loop mem u.rows 2#usize 0#usize 0#usize = ok (some 0#usize) := by
    rw [Udp.next_sender_loop]
    simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte, first, Std.bind_ok, ite_eq_left sendA]
  have scan1 : Udp.next_sender_loop mem u.rows 2#usize 1#usize 0#usize = ok (some 0#usize) := by
    have wrap : Udp.next_sender_loop mem u.rows 2#usize 0#usize 1#usize = ok (some 0#usize) := by
      rw [Udp.next_sender_loop]
      simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte, first, Std.bind_ok, ite_eq_left sendA]
    conv_lhs => rw [Udp.next_sender_loop]
    simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte, second, Std.bind_ok,
      emptyB, lt_irrefl, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl,
      StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, wrap]
  unfold Udp.next_sender
  apply thenOk count
  split
  · rename_i inside
    have small : u.turn.val < 2 := inside
    have possible : u.turn.val = 0 ∨ u.turn.val = 1 := by omega
    rcases possible with zero | one
    · exact thenOk rfl (by rw [show u.turn = 0#usize from UScalar.eq_of_val_eq zero]; exact scan0)
    · exact thenOk rfl (by rw [show u.turn = 1#usize from UScalar.eq_of_val_eq one]; exact scan1)
  · exact thenOk rfl scan0

theorem bare_ip_loopback_udp_waiting (ss : AppVecSockets) (a b : Row)
    (rows : ss.udp.udp.rows.slice.val = [a, b])
    (count : ss.udp.count ≠ 0#usize) (sendA : a.tx.len > 0#usize) :
    sockets.udp.UdpSockets.waiting udpMemory ss.udp = ok true := by
  have rowCount : sockets.udp.UdpSockets.rows udpMemory ss.udp = ok 2#usize :=
    owned_udp_layer_two_rows ss.udp.udp a b rows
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

private theorem kept_by_udp_pull (ss : AppVecSockets) (a b : Row) (m : Meta) (now : U64)
    (rows : ss.udp.udp.rows.slice.val = [a, b]) (sendA : a.tx.len > 0#usize) (emptyB : b.tx.len = 0#usize)
    (front : Queue.front metaRead metaWrite payloadRead payloadWrite a.tx = ok (some m))
    (entry : ∃ port tos hop df, m.entry = .Outbound port .Held tos hop df)
    (fit : fits_family m.remote m.len ss.udp.udp.size4_max ss.udp.udp.size6_max = ok true)
    (noError : ss.udp.udp.send_error = none) (idle : ss.udp.udp.deferred_at = core.num.U64.MAX) :
    sockets.udp.UdpSockets.pull_all udpMemory ss.udp now = ok ss.udp := by
  have rowCount : sockets.udp.UdpSockets.rows udpMemory ss.udp = ok 2#usize :=
    owned_udp_layer_two_rows ss.udp.udp a b rows
  have rowA := owned_udp_layer_row_at ss.udp.udp 0#usize a (by rw [rows]; rfl)
  have head : Udp.first mem ss.udp.udp 0#usize = ok (some m) :=
    (UdpLayerSim.first_effect mem ss.udp.udp 0#usize (some m)).2 (.socket rowA front)
  have chosen := bare_ip_loopback_next_sender ss.udp.udp a b rows sendA emptyB
  obtain ⟨port, tos, hop, df, held⟩ := entry
  have pull : sockets.udp.pull_once udpMemory.fictionet_layer_udpmemoryMemoryInst ss.udp.udp now =
      ok (false, ss.udp.udp) := by
    unfold sockets.udp.pull_once
    change (do
      let (p, next) ← Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull mem ss.udp.udp now
      match p with
      | .Up _ => ok (true, next)
      | .Taken => ok (true, next)
      | .Nothing => ok (false, next)) = _
    simp [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
      noError, idle, chosen, head, unspecified_source, Udp.sendable, held, fit]
  unfold sockets.udp.UdpSockets.pull_all
  apply thenOk rowCount
  have two : (2#usize : Usize) ≠ 1#usize := by decide
  rw [ite_eq_right two]
  unfold sockets.udp.UdpSockets.pull_heads
  rw [sockets.udp.UdpSockets.pull_heads_loop]
  simp [pull]

/-- The first bare-IP maintenance pass retains the ready UDP send. An empty
link notice queue and an up-to-date IPv6 generation leave the stack unchanged. -/
theorem bare_ip_loopback_pull_phase {R MB : Usize} (s : iface.InterfaceOf R MB) (ss : AppVecSockets)
    (a b : Row) (m : Meta) (met : Slice Meta) (pay : Slice U8)
    (rows : ss.udp.udp.rows.slice.val = [a, b]) (count : ss.udp.count ≠ 0#usize)
    (emptyB : b.tx.len = 0#usize)
    (view : UdpQueue.View metaRead payloadRead a.tx [m] met pay)
    (entry : ∃ port tos hop df, m.entry = .Outbound port .Held tos hop df)
    (fit : fits_family m.remote m.len ss.udp.udp.size4_max ss.udp.udp.size6_max = ok true)
    (noError : ss.udp.udp.send_error = none) (idle : ss.udp.udp.deferred_at = core.num.U64.MAX)
    (noReports : ss.tcp.host.reports_owed = false)
    (noNotices : s.stack.link.owed_up_len = 0#usize) (linkLater : s.stack.last_now < s.stack.link_due)
    (sixCurrent : s.stack.ip.host.six.changes = s.stack.generation) :
    iface.InterfaceOf.pull_phase vecTcpSocketsMemory udpMemory s ss =
      ok (false, s, { ss with udp_quiet := false }) := by
  have sendA : a.tx.len > 0#usize := by
    change 0 < a.tx.len.val
    simp [view.len]
  have waiting := bare_ip_loopback_udp_waiting ss a b rows count sendA
  have udpPull := kept_by_udp_pull ss a b m s.stack.last_now rows sendA emptyB
    (UdpQueue.front_view metaRead metaWrite payloadRead payloadWrite view) entry fit noError idle
  have tcpPull : sockets.tcp.TcpSockets.pull_reports vecTcpSocketsMemory ss.tcp s.stack.last_now =
      ok (false, ss.tcp) := by
    unfold sockets.tcp.TcpSockets.pull_reports sockets.tcp.TcpSockets.pull_one
    simp [fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
      noReports]
  have transports : sockets.upper.SocketSet.pull_transports vecTcpSocketsMemory udpMemory ss s.stack.last_now =
      ok { ss with udp_quiet := false } := by
    unfold sockets.upper.SocketSet.pull_transports
    simp [tcpPull, noError, core.option.Option.is_none, waiting, udpPull]
  have sync6 : Stack.sync6 s.stack = ok (false, s.stack) := by
    unfold Stack.sync6 fictionet_layer_ip.Host.configured6
    simp [sixCurrent]
  have maintenance :
      Stack.poll_maintenance_now (sockets.SocketSet.Insts.Fictionet_stackUpper vecTcpSocketsMemory udpMemory)
        s.stack ss = ok (false, s.stack, { ss with udp_quiet := false }) := by
    rw [poll_maintenance_now_eq]
    simp [noNotices, not_le.mpr linkLater, transports, sync6]
  rw [pull_phase_eq vecTcpSocketsMemory udpMemory s ss maintenance]
  rfl

#print axioms bare_ip_loopback_pull_phase

end StackGlue.Poll
