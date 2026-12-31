import TcpLayer.Top.Calls.Unblocked
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.Sockets.Unblocked
import StackProofs.Effect.Time.TotalMicros
import StackProofs.Top.Glue.ClockedSocketsSelf
import StackProofs.Top.Glue.PollConfigGenCount
import StackProofs.Top.Glue.PollPublicPollEquations
import StackProofs.Top.Glue.PollPublicUdpCheckedBindSync
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.SocketSync

/-! # Sockets told of the addresses before a poll

`set_ip_addrs` runs the sync and the pull that a poll of untold sockets would run first (`set_ip_addrs_first`), and a
poll of untold sockets is the poll of the set that its sync makes (`poll_after_sync`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM TE B G C O UM UE U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {s next : ifaceOn! lm im}
  {ss told : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}

/-- TCP's table after the word of an interface whose device MTU is `mtu`, with nothing deferred. -/
abbrev toldTable (ts : sockets.tcp.TcpSockets TM TE B G C O) (mtu : U32) : sockets.tcp.TcpSockets TM TE B G C O :=
  { ts with host := { ts.host with device_mtu := mtu }, due_at := 0#u64, input := true, touched := true }

/-- A sync writes TCP's table by TCP's own `unblocked`, and what it writes elsewhere does not hang on that table. -/
theorem sync_writes (sync : iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp s ss = ok told) :
    ∃ host, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
        tcp.fictionet_layer_tcpmemoryMemoryInst { ss.tcp.host with device_mtu := s.cx.device_ip_mtu } = ok host ∧
      told.tcp = { ss.tcp with host, due_at := 0#u64, input := true, touched := true } ∧
      (∃ layer, told.udp = { ss.udp with udp := layer }) ∧
      ∀ {ts : sockets.tcp.TcpSockets TM TE B G C O} {host},
        fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
          tcp.fictionet_layer_tcpmemoryMemoryInst { ts.host with device_mtu := s.cx.device_ip_mtu } = ok host →
        iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp s { ss with tcp := ts } =
          ok { told with tcp := { ts with host, due_at := 0#u64, input := true, touched := true } } := by
  obtain ⟨addrs, checked, acquiring, generation, parts⟩ := sync_sockets_slow_iff.1 sync
  obtain ⟨host, _, clears, unblocks, rfl⟩ := StackEffect.socket_unblocked_ran parts.unblocked
  obtain ⟨layer, udpKept⟩ := StackEffect.udp_unblock_keeps unblocks
  refine ⟨host, clears, rfl, ⟨layer, udpKept⟩, fun clears => sync_sockets_slow_iff.2
    ⟨addrs, checked, acquiring, generation, parts.stored, parts.checks, parts.flag, parts.keeps, ?_⟩⟩
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input
  simp [clears, unblocks]

/-- TCP with nothing deferred is unblocked as it is. -/
theorem tcp_unblocked_idle {host : fictionet_layer_tcp.Tcp TM B G C O} (cold : host.deferred_mask = 0#u8) :
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
      tcp.fictionet_layer_tcpmemoryMemoryInst host = ok host := by
  unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
  simp [cold]

/-- The same sync, with another table of TCP's that has nothing deferred. -/
theorem sync_other_table (sync : iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp s ss = ok told)
    {ts : sockets.tcp.TcpSockets TM TE B G C O} (cold : ts.host.deferred_mask = 0#u8) :
    iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp s { ss with tcp := ts } =
      ok { told with tcp := toldTable ts s.cx.device_ip_mtu } := by
  obtain ⟨_, -, -, -, other⟩ := sync_writes sync
  exact other (tcp_unblocked_idle cold)

/-- `set_ip_addrs` that takes the list does not read the clock of TCP's table. -/
theorem set_ip_addrs_other_clock {cidrs : Slice fictionet_core.addresses.Cidr}
    (ran : iface.InterfaceOf.set_ip_addrs lm.mem im.mem tcp udp s cidrs ss = ok (true, next, told)) (now : U64) :
    iface.InterfaceOf.set_ip_addrs lm.mem im.mem tcp udp s cidrs { ss with tcp := { ss.tcp with now } } = ok (true, next, told) := by
  obtain ⟨given, gives, tells⟩ := StackEffect.set_ip_addrs_taken ran
  rw [tell_ip_addrs_eq] at tells
  have again : iface.InterfaceOf.tell_ip_addrs lm.mem im.mem tcp udp given { ss with tcp := { ss.tcp with now } } = ok (next, told) :=
    (tell_ip_addrs_eq ..).trans tells
  unfold iface.InterfaceOf.set_ip_addrs
  simp [gives, again]

/-- What `set_ip_addrs` does to sockets that were told nothing: TCP's clocks, the sync, and a pull that leaves the
interface `s`, which has the addresses already. -/
def TellsFirst (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : ifaceOn! lm im) (ss told : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) : Prop :=
  ∃ synced quiet, iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp s (clockedSockets ss s.stack.last_now s.clockMicros) =
      ok synced ∧ iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s synced = ok (quiet, s, told)

/-- The first addresses a socket set is told of. -/
theorem set_ip_addrs_first {cidrs : Slice fictionet_core.addresses.Cidr}
    (gives : iface.InterfaceOf.give_ip_addrs lm.mem im.mem s cidrs = ok (true, next)) (fresh : ss.config_gen = 0#u64)
    (marked : StackConfigGenMarked next.stack.config_gen) (tells : TellsFirst tcp udp next ss told) :
    iface.InterfaceOf.set_ip_addrs lm.mem im.mem tcp udp s cidrs ss = ok (true, next, told) := by
  obtain ⟨synced, quiet, sync, pull⟩ := tells
  have changed : next.stack.config_gen.val ≠ 0 := fun zero => marked.1 (UScalar.eq_of_val_eq zero)
  have syncs : iface.InterfaceOf.sync_sockets lm.mem im.mem tcp udp next
      (clockedSockets ss next.stack.last_now next.clockMicros) = ok synced := by
    unfold iface.InterfaceOf.sync_sockets facade.needs_config_sync
    simp [fresh, aux_gen_bit_ok, lift, StackEffect.config_gen_eq, changed, sync]
  unfold iface.InterfaceOf.set_ip_addrs
  simp [gives, tell_ip_addrs_eq, syncs, pull]

/-- No socket acquires an address at the first sync. -/
theorem first_sync_unflagged (fresh : ss.config_gen = 0#u64)
    (sync : iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp s ss = ok told) :
    sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp ss = ok false := by
  obtain ⟨_, _, _, _, parts⟩ := sync_sockets_slow_iff.1 sync
  have flag := parts.flag
  unfold sockets.upper.SocketSet.has_ipv4_bootstrap at flag
  obtain ⟨_, allows, _⟩ := Library.bind_ok_inv flag
  exact has_ipv4_bootstrap_unflagged allows (by simp [fresh, facade.has_aux_flag, aux_gen_bit_ok, lift])

/-- The first sync leaves the set with the interface's generation, and leaves TCP's clock. -/
theorem first_sync_current (fresh : ss.config_gen = 0#u64) (marked : StackConfigGenMarked s.stack.config_gen)
    (sync : iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp s ss = ok told) :
    told.config_gen = s.stack.config_gen ∧ told.tcp.now = ss.tcp.now ∧
      told.tcp.host.micros = ss.tcp.host.micros := by
  obtain ⟨_, _, acquiring, generation, parts⟩ := sync_sockets_slow_iff.1 sync
  obtain rfl := Library.ok_inj ((first_sync_unflagged fresh sync).symm.trans parts.flag)
  obtain ⟨_, _, unblocks, -, rfl⟩ := StackEffect.socket_unblocked_ran parts.unblocked
  obtain ⟨_, keeps, off⟩ := has_aux_flag_aux_gen_set s.stack.config_gen false
  obtain rfl := Library.ok_inj (keeps.symm.trans parts.keeps)
  exact ⟨(config_gen_eq_iff marked.2).2 ⟨needs_config_sync_aux_gen_self false marked.2 parts.keeps, off⟩, rfl,
    (TcpTop.unblocked_keeps_reports _ unblocks).2.2⟩

/-- A poll of sockets that were told nothing is the poll of the set that its sync makes. -/
theorem poll_after_sync {dev : device.Device D} {now : time.Instant} {d : D} (clock : s.now = now) (unchanged : s.changed = false)
    (fresh : ss.config_gen = 0#u64) (marked : StackConfigGenMarked s.stack.config_gen)
    (sync : iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp s (clockedSockets ss s.stack.last_now s.clockMicros) =
        ok told) :
    iface.InterfaceOf.poll lm.mem im.mem dev tcp udp s now d ss = iface.InterfaceOf.poll lm.mem im.mem dev tcp udp s now d told := by
  have still := advance_time_still clock
  obtain ⟨current, clocked, fine⟩ :=
      first_sync_current (ss := clockedSockets ss s.stack.last_now s.clockMicros) fresh marked sync
  have unflagged := first_sync_unflagged (ss := clockedSockets ss s.stack.last_now s.clockMicros) fresh sync
  have apart : (ss.config_gen != s.stack.config_gen) = true := bne_iff_ne.mpr (fresh ▸ Ne.symm marked.1)
  have routes : (if s.changed then iface.InterfaceOf.routes_due lm.mem im.mem s else ok s) = ok s := by simp [unchanged]
  have medium (ip : Bool) : iface.InterfaceOf.poll_medium ip lm.mem im.mem dev tcp udp s now d ss =
      iface.InterfaceOf.poll_medium ip lm.mem im.mem dev tcp udp s now d told := by
    rw [poll_medium_dispatch ip dev tcp udp s s s now now d ss still routes,
      poll_medium_dispatch ip dev tcp udp s s s now now d told still routes]
    simp only [apart, ↓reduceIte, unflagged, Std.bind_ok, Bool.false_eq_true, sync, current,
      bne_self_eq_false, clockedSockets_self told clocked fine]
  rw [poll_dispatch, poll_dispatch, medium true, medium false]

#print axioms sync_other_table
#print axioms set_ip_addrs_other_clock
#print axioms first_sync_unflagged
#print axioms first_sync_current
#print axioms set_ip_addrs_first
#print axioms poll_after_sync

end StackGlue.Poll
