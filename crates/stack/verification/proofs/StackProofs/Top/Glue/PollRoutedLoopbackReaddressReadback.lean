import StackProofs.Top.Glue.PollRoutedLoopbackFirstPoll
import StackProofs.Lemmas.StandardMessages

/-! # Routed bare-IP loopback: the unused UDP storage after the first poll

The first poll of the routed loopback synchronizes the two unused UDP rows in
place: both handle entries stay free, no socket is counted, and the two rows
stay equal and unbound with their constructor queues. A socket set with this
storage can take two `add_udp` calls. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)

/-- The unused UDP storage of the standard owned socket set: two free handle
entries and two equal unbound rows with empty queues. -/
structure RoutedUnusedUdp (ss : AppVecSockets) : Prop where
  entries : ss.udp.entries.slice.val = [sockets.UdpEntry.EMPTY, sockets.UdpEntry.EMPTY]
  count : ss.udp.count = 0#usize
  rows : ∃ x : RoutedUdpRow, ss.udp.udp.rows.slice.val = [x, x] ∧ x.port = 0#u16 ∧
    x.rx.len = 0#usize ∧ x.tx.len = 0#usize ∧ x.tx.start = 0#usize ∧ x.tx.tail = 0#usize ∧
    x.tx.meta.slice.length = 2 ∧ x.tx.payload.slice.length = 1452

/-- The socket set the routed loopback's first poll returns still has the
constructor's unused UDP storage. -/
theorem routed_first_poll_unused_udp {r0 r1 : routes.Route4} {sources : fictionet_layer_link.Sources}
    {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {initialTcpMtu : U32} {fresh configured : iface.InterfaceOf R0 MB0} {ss out : AppVecSockets}
    (first : RoutedFirstPoll r0 r1 sources ports ipv4Ids stamp id tcpKey udpKey initialTcpMtu fresh configured ss out)
    (ready : RoutedLoopbackReady r0 r1 configured.stack) : RoutedUnusedUdp out := by
  obtain ⟨_, _, start, _, _, now, unchanged, _, _, _, _, _, _, _, _, _, _, _, _, polled, _, _, _, noUdp, _⟩ := first
  obtain ⟨x, rowsNow, free, emptyRx, emptyTx, txStart, txTail, metaSize, paySize, _⟩ :=
    standard_owned_udp_initial_rows start
  obtain ⟨_, _, _, _, _, _, _, _, newSet, _, _, _, _, _, unused, udpRowsEq, _, _, idle⟩ := start
  have fields := socket_set_new_fields newSet
  have addr : x.address = none := by
    have initial : ss.udp.udp.rows.slice.val[0]? = some x := by rw [rowsNow]; rfl
    rw [udpRowsEq] at initial
    obtain rfl := Option.some.inj initial
    rfl
  obtain ⟨rows, gen, syncRun, _, syncedRows⟩ :=
    routed_sync_rows configured (clockedSockets ss configured.stack.last_now configured.clockMicros) x ready.sources ready.sizes idle.tcpDeferred
      (by rw [clockedSockets_config_gen, idle.generation]; decide) idle.udpDeferred rowsNow addr emptyTx
  let synced : AppVecSockets := { clockedSockets ss configured.stack.last_now configured.clockMicros with
    tcp := { (clockedSockets ss configured.stack.last_now configured.clockMicros).tcp with
      host := { (clockedSockets ss configured.stack.last_now configured.clockMicros).tcp.host with
        device_mtu := configured.cx.device_ip_mtu }
      due_at := 0#u64
      input := true
      touched := true },
    udp := { ss.udp with
      udp := { ss.udp.udp with
        source4 := bareIpLoopbackCidr.address
        source6 := 0#u128
        addresses := configured.stack.addresses
        size4_max := 1480#usize
        size6_max := 1460#usize
        rows } },
    config_gen := gen }
  have pollRun := bare_ip_loopback_first_poll configured ss synced stamp now unchanged ready.medium
    idle.generation ready.generation syncRun
  have pulled := bare_ip_loopback_pull_after_receive configured synced _ _ syncedRows emptyTx emptyTx
    idle.udpError idle.tcpReports idle.tcpDeferred ready.noNotices ready.linkLater ready.sixCurrent
  have pulled2 := bare_ip_loopback_pull_after_receive configured { synced with udp_quiet := true } _ _ syncedRows emptyTx emptyTx
    idle.udpError idle.tcpReports idle.tcpDeferred ready.noNotices ready.linkLater ready.sixCurrent
  simp only [pulled, pulled2, Std.bind_ok, Std.uncurry_apply_pair] at pollRun
  have finish := routed_finish configured r0 r1 { synced with udp_quiet := true } stamp ready
    ⟨idle.tcpIdle.row, idle.tcpIdle.count, idle.tcpIdle.owed, idle.tcpIdle.deferred, idle.tcpIdle.prepared⟩
    rfl rfl idle.tcpFacade.1 idle.tcpFacade.2 fields.tcpCalled fields.tcpReported idle.tcpReports
  have same := Library.ok_inj (polled.symm.trans (pollRun.trans finish))
  have outEq := congrArg (fun answer => answer.2.2.2) same
  refine ⟨?_, noUdp, routedCheckedRow x, ?_, free, emptyRx, emptyTx, txStart, txTail, metaSize, paySize⟩
  · exact (congrArg (fun set : AppVecSockets => set.udp.entries.slice.val) outEq).trans unused
  · exact (congrArg (fun set : AppVecSockets => set.udp.udp.rows.slice.val) outEq).trans syncedRows

end StackGlue.Poll
