import StackProofs.Top.Glue.PollEntryUdpConfig

/-! Synchronizing the socket configuration clears pending UDP errors and
invalidates the TCP deadline. It cannot make a quiet transmit queue busy. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P D A : Type}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P D A}
  {ss after : sockets.SocketSet TM UM TE B G C O UE U P D A}
  {s : iface.InterfaceOf R MB} {named : Usize}
  (rows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)

local notation "mem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "Layers" => Joined R MB TM UM B G C O U P D A

include rows

private theorem unblock_udp {before next : sockets.udp.UdpSockets UM UE U P D A}
    (ready : PrefixUdp mem named before.udp)
    (run : sockets.udp.UdpSockets.unblock udp before = ok next) :
    PrefixUdp mem named next.udp ∧ next.count = before.count ∧
      next.udp.chosen = before.udp.chosen ∧ next.udp.send_error = before.udp.send_error ∧
      next.udp.too_big = before.udp.too_big := by
  unfold sockets.udp.UdpSockets.unblock at run
  split at run
  · unfold sockets.udp.UdpSockets.unblock_cold at run
    obtain ⟨_, clear, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨kept, chosen, error, lesson⟩ := PrefixUdp.unblocked_fields rows ready clear
    exact ⟨kept, rfl, chosen, error, lesson⟩
  · cases Library.ok_inj run
    exact ⟨ready, rfl, rfl, rfl, rfl⟩

theorem sync_socket_fields (ready : PrefixUdp mem named ss.udp.udp)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok after) :
    PrefixUdp mem named after.udp.udp ∧ after.udp.count = ss.udp.count ∧
      after.udp.udp.chosen = ss.udp.udp.chosen ∧ after.udp.udp.send_error = none ∧
      after.udp.udp.too_big = ss.udp.udp.too_big ∧ after.tcp.host.too_big = ss.tcp.host.too_big ∧
      after.tcp.host.reports_owed = ss.tcp.host.reports_owed ∧ after.tcp.due_at = 0#u64 := by
  unfold iface.InterfaceOf.sync_sockets_slow at run
  obtain ⟨⟨v4, v6⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨addresses, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, sizes, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, check, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, mtu, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input at run
  rw [Std.bind_ok] at run
  obtain ⟨_, tclear, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, uclear, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  cases Library.ok_inj mtu
  have start : PrefixUdp mem named { ss.udp.udp with source4 := v4, source6 := v6, addresses } :=
    ⟨ready.readable, ready.empty⟩
  obtain ⟨resized, count, empty, lesson, pick⟩ := PrefixUdp.sizes rows start sizes
  obtain ⟨checked, error, lesson', pick'⟩ := PrefixUdp.checked rows resized check
  obtain ⟨final, count', pick'', error', lesson''⟩ := unblock_udp rows checked uclear
  obtain ⟨tcpLesson, owed⟩ := tcp_unblocked_reports _ tclear
  exact ⟨final, count'.trans count, pick''.trans (pick'.trans pick), error'.trans (error.trans empty),
    lesson''.trans (lesson'.trans lesson), tcpLesson, owed, rfl⟩

theorem sync_preserves_waiting_false (ready : PrefixUdp mem ss.udp.count ss.udp.udp)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok after)
    (quiet : sockets.udp.UdpSockets.waiting udp ss.udp = ok false) :
    sockets.udp.UdpSockets.waiting udp after.udp = ok false := by
  obtain ⟨n, counted⟩ := ready.readable
  have empty := (udp_waiting_false_iff udp rows ss.udp counted (ready.empty n counted)).2.mp quiet
  have allEmpty : PrefixUdp mem 0#usize ss.udp.udp := by
    refine ⟨ready.readable, fun k size _ => ?_⟩
    cases Library.ok_inj (counted.symm.trans size)
    exact empty
  have kept := (sync_socket_fields rows allEmpty run).1
  obtain ⟨n', counted'⟩ := kept.readable
  have noTx := kept.empty n' counted' rfl
  exact (udp_waiting_false_iff udp rows after.udp counted' (fun _ => noTx)).2.mpr noTx

theorem PrefixLive.sync {layers : Layers → Prop} {control joined}
    (live : PrefixLive tcp udp layers s ss control joined)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok after)
    (reached : layers (joinedView s after control)) :
    after.tcp.host.too_big = ss.tcp.host.too_big ∧ after.udp.udp.too_big = ss.udp.udp.too_big ∧
    (ss.tcp.host.reports_owed = false → after.tcp.host.reports_owed = false) ∧
    (sockets.udp.UdpSockets.waiting udp ss.udp = ok false →
      after.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp after.udp = ok false) ∧
    PrefixLive tcp udp layers s after control (joinedView s after control) := by
  have ready : PrefixUdp mem ss.udp.count ss.udp.udp := ⟨live.udpCount, live.udpNoNamed⟩
  obtain ⟨kept, count, _, empty, udpLesson, tcpLesson, owed, due⟩ :=
    sync_socket_fields rows ready run
  refine ⟨tcpLesson, udpLesson, owed.trans, fun quiet =>
    ⟨empty, sync_preserves_waiting_false rows ready run quiet⟩, rfl, reached, ?_, kept.readable, ?_⟩
  · exact fun _ _ _ => .inl (by simp [due])
  · unfold UdpNoNamedEmpty
    rw [count]
    exact kept.empty

#print axioms sync_socket_fields
#print axioms sync_preserves_waiting_false
#print axioms PrefixLive.sync

end StackGlue.Poll
