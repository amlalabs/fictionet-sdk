import StackProofs.Top.Glue.PollRoutedLoopbackSync
import StackProofs.Top.Glue.PollReceiveLoop
import StackProofs.Top.Glue.PollReceivePrepBootstrap
import StackProofs.Effect.Time.TotalMicros
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Lemmas.StandardMessages

/-! # Routed bare-IP loopback: a poll after the addressing changed

A socket set the routed loopback's poll has already synchronized
(`RoutedSettledSockets`): idle TCP host at the device MTU, two equal checked,
unbound and empty UDP rows, and a generation with the bootstrap bit clear.
When `set_addressing` has marked the interface changed, the next actual
`InterfaceOf.poll` at the same clock runs `routes_due` (`Stack.configure` with
the new addressing), and, when the new generation differs from the socket
set's, the slow synchronization, the empty receive, the pull phase and the
frame cycle. It answers `PollResult.None`, and the returned socket set is
settled again with the same UDP entries, rows and TCP host. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)

private abbrev udpSockMem := vecUdpSocketsMemory .Off

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

/-- A socket set the routed loopback's poll has synchronized. -/
structure RoutedSettledSockets (ss : AppVecSockets) : Prop where
  tcpDeferred : ss.tcp.host.deferred_mask = 0#u8
  clear : (ss.config_gen &&& 9223372036854775808#u64) = 0#u64
  udpError : ss.udp.udp.send_error = none
  udpDeferred : ss.udp.udp.deferred_at = core.num.U64.MAX
  rows : ∃ x : RoutedUdpRow, ss.udp.udp.rows.slice.val = [x, x] ∧ x.address = none ∧
    x.tx.len = 0#usize ∧ routedCheckedRow x = x
  reports : ss.tcp.host.reports_owed = false
  idle : OwnedTcpIdle ss.tcp.host
  pending : ss.tcp.pending = false
  room : ss.tcp.room_given = false
  called : ss.tcp.called = false
  reported : ss.tcp.reported = false
  mtu : ss.tcp.host.device_mtu = 1500#u32
  arrival : ss.arrived_changed = false

/-- What the slow synchronization of the routed loopback installs in the
socket set and the poll leaves there: the IPv4 source, both sizes
and a TCP turn that is due with no new input. -/
structure RoutedSyncedSockets (ss : AppVecSockets) : Prop where
  source4 : ss.udp.udp.source4 = bareIpLoopbackCidr.address
  source6 : ss.udp.udp.source6 = 0#u128
  size4 : ss.udp.udp.size4_max = 1480#usize
  size6 : ss.udp.udp.size6_max = 1460#usize
  due : ss.tcp.due_at = 0#u64
  input : ss.tcp.input = false

private theorem bv_and_not_and_self (a b : BitVec 64) : (a &&& ~~~b) &&& b = 0#64 := by
  ext i hi; cases hb : b[i] <;> simp [hb]

/-- Clearing the auxiliary flag leaves the bootstrap bit clear. -/
theorem routed_aux_gen_clear (g g' : U64) (run : facade.aux_gen_set g false = ok g') :
    (g' &&& 9223372036854775808#u64) = 0#u64 := by
  unfold facade.aux_gen_set at run
  simp only [Bool.false_eq_true, ↓reduceIte, aux_gen_bit_ok, Std.bind_ok, lift] at run
  obtain rfl := Library.ok_inj run
  have bits : ((g &&& ~~~9223372036854775808#u64) &&& 9223372036854775808#u64).bv = (0#u64 : U64).bv :=
    bv_and_not_and_self g.bv (9223372036854775808#u64).bv
  cases h : ((g &&& ~~~9223372036854775808#u64) &&& 9223372036854775808#u64)
  rw [h] at bits
  cases bits
  rfl

private theorem vec_ext {α : Type} (v w : alloc.vec.Vec α) (same : v.slice.val = w.slice.val) : v = w := by
  obtain ⟨a⟩ := v
  obtain ⟨b⟩ := w
  change a.val = b.val at same
  congr 1
  apply Slice.ext
  exact same

private theorem empty_receive (s : iface.InterfaceOf R0 MB0) (ss : AppVecSockets) (stamp : time.Instant) :
    iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory
      udpSockMem s stamp ⟨[], none⟩ ss = ok (false, s, ⟨[], none⟩, ss) := by
  unfold iface.ingress.InterfaceOf.receive_frames
  exact (receive_frames_loop_iff true false bareIpLoopbackDevice vecTcpSocketsMemory
    udpSockMem stamp s ⟨[], none⟩ ss false _).mpr (.stop rfl)

/-- The actual poll of a changed routed loopback interface at its clock, on a
settled socket set whose generation the new configuration changes, with the
synchronized fields it leaves in the socket set. -/
theorem routed_readdress_poll_synced (s reconfigured : iface.InterfaceOf R0 MB0) (r0 r1 : routes.Route4)
    (ss : AppVecSockets) (stamp : time.Instant)
    (clock : s.now = stamp) (fine : ss.tcp.host.micros = s.clockMicros) (changed : s.changed = true)
    (medium : s.stack.link.medium = .Ip)
    (due : iface.InterfaceOf.routes_due s = ok reconfigured)
    (ready : RoutedLoopbackReady r0 r1 reconfigured.stack) (mtu : reconfigured.cx.device_ip_mtu = 1500#u32)
    (settled : RoutedSettledSockets ss) (moved : ss.config_gen ≠ reconfigured.stack.config_gen) :
    ∃ out : AppVecSockets,
      iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem s stamp ⟨[], none⟩ ss =
        ok (.None, routedPolled reconfigured, ⟨[], none⟩, out) ∧
      RoutedSettledSockets out ∧
      facade.aux_gen_set reconfigured.stack.config_gen false = ok out.config_gen ∧
      out.udp.entries = ss.udp.entries ∧ out.udp.udp.rows = ss.udp.udp.rows ∧ out.tcp.host = ss.tcp.host ∧
      RoutedSyncedSockets out ∧ out.udp.count = ss.udp.count := by
  have effective : iface.InterfaceOf.advance_time s stamp = ok (stamp, s) := by
    unfold iface.InterfaceOf.advance_time
    simp [clock, StackTime.total_micros_eq]
  have unequal : (ss.config_gen != reconfigured.stack.config_gen) = true := bne_iff_ne.mpr moved
  have notAcquiring : sockets.upper.SocketSet.has_ipv4_bootstrap vecTcpSocketsMemory udpSockMem ss = ok false := by
    unfold sockets.upper.SocketSet.has_ipv4_bootstrap
    exact tcp_loopback_has_aux_flag_false_of_clear _ settled.clear
  obtain ⟨x, rowsNow, addr, empty, fixed⟩ := settled.rows
  obtain ⟨rows, gen, syncRun, genCall, rowsVal⟩ :=
    routed_sync_rows reconfigured (clockedSockets ss s.stack.last_now s.clockMicros) x ready.sources ready.sizes settled.tcpDeferred settled.clear
      settled.udpDeferred rowsNow addr empty
  rw [fixed] at rowsVal
  let synced : AppVecSockets := { clockedSockets ss s.stack.last_now s.clockMicros with
    tcp := { (clockedSockets ss s.stack.last_now s.clockMicros).tcp with
      host := { (clockedSockets ss s.stack.last_now s.clockMicros).tcp.host with
        device_mtu := reconfigured.cx.device_ip_mtu }
      due_at := 0#u64
      input := true
      touched := true },
    udp := { ss.udp with
      udp := { ss.udp.udp with
        source4 := bareIpLoopbackCidr.address
        source6 := 0#u128
        addresses := reconfigured.stack.addresses
        size4_max := 1480#usize
        size6_max := 1460#usize
        rows } },
    config_gen := gen }
  have pulled := bare_ip_loopback_pull_after_receive reconfigured synced x x rowsVal empty empty
    settled.udpError settled.reports settled.tcpDeferred ready.noNotices ready.linkLater ready.sixCurrent
  have pulled2 := bare_ip_loopback_pull_after_receive reconfigured { synced with udp_quiet := true } x x rowsVal empty empty
    settled.udpError settled.reports settled.tcpDeferred ready.noNotices ready.linkLater ready.sixCurrent
  have syncedIdle : OwnedTcpIdle synced.tcp.host :=
    ⟨settled.idle.row, settled.idle.count, settled.idle.owed, settled.idle.deferred, settled.idle.prepared⟩
  have finish := routed_finish reconfigured r0 r1 { synced with udp_quiet := true } stamp ready syncedIdle
    rfl rfl settled.pending settled.room settled.called settled.reported settled.reports
  have quiet : ({ synced with udp_quiet := true } : AppVecSockets).arrived_changed = false := settled.arrival
  let out : AppVecSockets := { synced with
    udp_quiet := true
    tcp := { synced.tcp with
      now := reconfigured.stack.last_now
      input := false
      touched := false
      called := false
      reported := false }
    arrived_changed := false }
  have sameMtu : reconfigured.cx.device_ip_mtu = ss.tcp.host.device_mtu := mtu.trans settled.mtu.symm
  have hostSame : out.tcp.host = ss.tcp.host := by
    change ({ ss.tcp.host with device_mtu := reconfigured.cx.device_ip_mtu, micros := s.clockMicros } :
        AppVecTcpHost) = _
    rw [sameMtu, ← fine]
  refine ⟨out, ?_, ?_, genCall, rfl, vec_ext _ _ (rowsVal.trans rowsNow.symm), hostSame,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · rw [poll_dispatch, medium]
    rw [poll_medium_dispatch true bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      s s reconfigured stamp stamp ⟨[], none⟩ ss effective (by simp [changed, due])]
    simp only [unequal, ↓reduceIte]
    apply thenOk notAcquiring
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply thenOk syncRun
    apply thenOk pulled
    apply thenOk (empty_receive reconfigured { synced with udp_quiet := true } stamp)
    simp only [pulled2, Std.bind_ok, Std.uncurry_apply_pair]
    rw [finish, quiet]; rfl
  · exact {
      tcpDeferred := settled.tcpDeferred
      clear := routed_aux_gen_clear _ _ genCall
      udpError := settled.udpError
      udpDeferred := settled.udpDeferred
      rows := ⟨x, rowsVal, addr, empty, fixed⟩
      reports := settled.reports
      idle := by rw [hostSame]; exact settled.idle
      pending := settled.pending
      room := settled.room
      called := rfl
      reported := rfl
      mtu := by rw [hostSame]; exact settled.mtu
      arrival := rfl }

/-- The actual poll of a changed routed loopback interface at its clock, on a
settled socket set whose generation the new configuration changes. -/
theorem routed_readdress_poll (s reconfigured : iface.InterfaceOf R0 MB0) (r0 r1 : routes.Route4)
    (ss : AppVecSockets) (stamp : time.Instant)
    (clock : s.now = stamp) (fine : ss.tcp.host.micros = s.clockMicros) (changed : s.changed = true)
    (medium : s.stack.link.medium = .Ip)
    (due : iface.InterfaceOf.routes_due s = ok reconfigured)
    (ready : RoutedLoopbackReady r0 r1 reconfigured.stack) (mtu : reconfigured.cx.device_ip_mtu = 1500#u32)
    (settled : RoutedSettledSockets ss) (moved : ss.config_gen ≠ reconfigured.stack.config_gen) :
    ∃ out : AppVecSockets,
      iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem s stamp ⟨[], none⟩ ss =
        ok (.None, routedPolled reconfigured, ⟨[], none⟩, out) ∧
      RoutedSettledSockets out ∧
      facade.aux_gen_set reconfigured.stack.config_gen false = ok out.config_gen ∧
      out.udp.entries = ss.udp.entries ∧ out.udp.udp.rows = ss.udp.udp.rows ∧ out.tcp.host = ss.tcp.host := by
  obtain ⟨out, run, settled', gen, entries, rows, host, _⟩ :=
    routed_readdress_poll_synced s reconfigured r0 r1 ss stamp clock fine changed medium due ready mtu settled moved
  exact ⟨out, run, settled', gen, entries, rows, host⟩

#print axioms routed_readdress_poll_synced
#print axioms routed_readdress_poll

end StackGlue.Poll
