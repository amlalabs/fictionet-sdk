import StackProofs.Effect.Iface.New
import StackProofs.Effect.Sockets.FinishPoll
import IpLayer.Top.RouteEnds
import IpLayer.Top.LoopedFragment
import LinkLayer.Top.WakeClock
import StackProofs.Top.Glue.BareIngress
import StackProofs.Top.Glue.PollBareIpLoopbackConfiguredQuiet
import StackProofs.Top.Glue.PollBareIpLoopbackIngress
import StackProofs.Top.Glue.PollDeadlineIp
import StackProofs.Top.Glue.PollIpIdle
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollReturnsLoopback
import StackProofs.Top.Glue.PollRoutedLoopbackSync
import StackProofs.Top.Glue.PollToldSockets

/-! # A network whose IP waits for the rest of a datagram

A bare-IP loopback device with one frame, an IPv4 fragment. The interface gets its address, and one
`poll_ingress_single` takes the fragment in. IP then has a timer, and the other layers have none. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize}

namespace StackGlue.Poll

private abbrev Lo : PublicProfile := .owned .owned bareIpLoopbackDevice .Off

/-- The device with the fragment. -/
def loopedDevice : BareIpLoopbackState := ⟨[IpLayerTop.loopedFragment], none⟩

/-- The constructor reads what the device can do, and that is the same whatever waits on it. -/
theorem loopback_new_any {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev : BareIpLoopbackState} {now : time.Instant} {s : ifaceOn! lm im} (other : BareIpLoopbackState)
    (run : iface.InterfaceOf.new lm.mem im.mem bareIpLoopbackDevice arenas ipArenas none sources ports ipv4Ids packetBytes dev now = ok (some s, dev)) :
    iface.InterfaceOf.new lm.mem im.mem bareIpLoopbackDevice arenas ipArenas none sources ports ipv4Ids packetBytes other now = ok (some s, other) := by
  obtain ⟨caps, medium, mac, mtu, used, clock, stack, looped, stream, capable, linked, held, timed, made,
    loop, streamed, whole, _⟩ := StackEffect.iface_new_some_iff.mp run
  exact StackEffect.iface_new_some_iff.mpr ⟨caps, medium, mac, mtu, used, clock, stack, looped, stream, capable,
    linked, held, timed, made, loop, streamed, whole, rfl⟩

/-- The fragment is kept: no transport is handed anything. -/
theorem looped_fragment_deliver {im : IpMemory} {U : Type} (upper : Upper U) (s : stackOn! lm im) (u u' : U)
    {ip : StackEffect.StackIp im} (fits : IpLayerTop.loopedFragment.len ≤ s.link.receive_limit)
    (due : Stack.sync_link_due lm.mem im.mem s = ok s) (routes4 : s.ip.host.routes4_len = 0#usize)
    (routes6 : s.ip.host.routes6_len = 0#usize)
    (kept : v4.arrive (ipMem im) s.ip (Machines.callNow s.last_now) .Unicast IpLayerTop.loopedFragment = ok (.Done, ip))
    (freed : upper.unblocked u = ok u') :
    Stack.deliver_frame_ip lm.mem im.mem upper s u IpLayerTop.loopedFragment = ok ({ s with ip }, u') := by
  have first : Slice.index_usize IpLayerTop.loopedFragment 0#usize = ok 69#u8 := by
    simp [Slice.index_usize, Slice.getElem?_Usize_eq, IpLayerTop.loopedFragment]
  have nonempty : core.slice.Slice.is_empty IpLayerTop.loopedFragment = ok false := by
    simp [core.slice.Slice.is_empty, Slice.length, IpLayerTop.loopedFragment]
  have limit : fictionet_layer_link.Link.impl.receive_limit lm.mem s.link = ok s.link.receive_limit := rfl
  have version : (69#u8 : U8) >>> 4#i32 = ok 4#u8 := by
    obtain ⟨v, run, value, _⟩ := Library.ok_of_spec
      (U8.ShiftRight_IScalar_spec 69#u8 4#i32 (by decide) (by decide))
    have eq : v = 4#u8 := UScalar.eq_of_val_eq (value.trans (by decide))
    rwa [eq] at run
  have ingress : deliver_ip_packet upper im.mem s.ip u s.last_now
      (.Packet (.Ipv4 IpLayerTop.loopedFragment .Unicast)) = ok (none, ip, u') := by
    simp [deliver_ip_packet, IpLayerTop.route_ends_none _ routes4 routes6,
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive,
      Machines.call_time_eq, routes4, kept, freed]
  have still : Stack.sync_link_due lm.mem im.mem { s with ip } = ok { s with ip } := by
    rw [StackEffect.sync_link_due_eq] at due ⊢
    split at due <;> rename_i order <;>
      · have order := order
        simp only [order, ↓reduceIte]
        have same := congrArg Stack.link_due (Library.ok_inj due)
        dsimp only at same
        rw [same]
  simp only [Stack.deliver_frame_ip, nonempty, limit, fits, first, version, ingress, still,
    Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

/-- What `poll_ingress_single` leaves: IP waits, and nothing else does. -/
structure WaitsForRest (s : Lo.State) : Prop where
  clock : s.ifaceState.stack.ip.host.now = 0#u64
  waits : s.ifaceState.stack.ip.reasm.earliest ≠ core.num.U64.MAX
  link : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Lo.link.mem
    s.ifaceState.stack.link = ok core.num.U64.MAX
  tcp : OwnedTcpIdle s.sockets.tcp.host
  udp : s.sockets.udp.count = 0#usize

/-- The sockets told of the address: still none, and nothing owed. -/
structure ToldIdle (row : RoutedUdpRow) (ss : AppVecSockets) : Prop where
  rows : ss.udp.udp.rows.slice.val = [row, row]
  empty : row.tx.len = 0#usize
  tcpDeferred : ss.tcp.host.deferred_mask = 0#u8
  tcpReports : ss.tcp.host.reports_owed = false
  udpDeferred : ss.udp.udp.deferred_at = core.num.U64.MAX
  udpError : ss.udp.udp.send_error = none
  tcpIdle : OwnedTcpIdle ss.tcp.host
  tcpFacade : ss.tcp.pending = false ∧ ss.tcp.room_given = false
  udpCount : ss.udp.count = 0#usize

/-- `set_ip_addrs` that gives a new interface the loopback's address leaves new sockets with nothing to do. -/
theorem StandardOwnedSocketStart.set_ip_addrs {fresh next : ifaceOn! lm im} {id : U32}
    {tcpKey udpKey : Std.Array U8 32#usize} {mtu : U32} {ss : AppVecSockets}
    (set : StandardOwnedSocketStart id tcpKey udpKey mtu ss)
    (gives : iface.InterfaceOf.give_ip_addrs lm.mem im.mem fresh bareIpLoopbackCidrs = ok (true, next))
    (source : next.stack.sources = (bareIpLoopbackCidr.address, 0#u128)) (sizes : next.stack.sizes = (1480#usize, 1460#usize))
    (generation : StackConfigGenMarked next.stack.config_gen) (noNotices : next.stack.link.owed_up_len = 0#usize)
    (linkLater : next.stack.last_now < next.stack.link_due)
    (sixCurrent : next.stack.ip.host.six.changes = next.stack.generation) :
    ∃ told row, iface.InterfaceOf.set_ip_addrs lm.mem im.mem Lo.tcp Lo.udp fresh bareIpLoopbackCidrs ss = ok (true, next, told) ∧
      told.config_gen = next.stack.config_gen ∧ ToldIdle row told := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, udpCount, _, _, _, _, udpRowsEq, _, _, still⟩ := set
  obtain ⟨x, rowsNow, addr, empty⟩ : ∃ x : RoutedUdpRow,
      ss.udp.udp.rows.slice.val = [x, x] ∧ x.address = none ∧ x.tx.len = 0#usize := by
    rw [udpRowsEq]; exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨checked, marked, sync, _, rows⟩ := routed_sync_rows next (clockedSockets ss next.stack.last_now next.clockMicros) x source
    sizes still.tcpDeferred (by simp [still.generation]) still.udpDeferred rowsNow addr empty
  have pull := bare_ip_loopback_pull_after_receive next
    (loopbackTold next (clockedSockets ss next.stack.last_now next.clockMicros) checked marked) _ _ rows empty empty
    still.udpError still.tcpReports still.tcpDeferred noNotices linkLater sixCurrent
  exact ⟨_, _, set_ip_addrs_first gives still.generation generation ⟨_, _, sync, pull⟩,
    (first_sync_current (ss := clockedSockets ss next.stack.last_now next.clockMicros) still.generation generation sync).1, rows, empty, still.tcpDeferred,
    still.tcpReports, still.udpDeferred, still.udpError, { still.tcpIdle with }, still.tcpFacade, udpCount⟩

/-- The interface gets its address, and then one call takes the fragment in. -/
theorem looped_fragment_poll {arenas : Lo.link.Arenas} {ipArenas : Lo.ip.Arenas} (room : StackEffect.LinkRoom arenas) (ipRoom : StackDifftest.ArenasSuit ipArenas 1500) (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    {tcpKey udpKey : Std.Array U8 32#usize} {ss : AppVecSockets}
    (set : StandardOwnedSocketStart 0#u32 tcpKey udpKey 0#u32 ss) :
    ∃ (fresh next : ifaceOn! Lo.link .owned) (told : AppVecSockets),
      iface.InterfaceOf.new Lo.link.mem Lo.ip.mem bareIpLoopbackDevice arenas ipArenas none sources ports ipv4Ids 1500#usize loopedDevice ⟨0#i64⟩ =
        ok (some fresh, loopedDevice) ∧
      iface.InterfaceOf.set_ip_addrs Lo.link.mem Lo.ip.mem Lo.tcp Lo.udp fresh bareIpLoopbackCidrs ss = ok (true, next, told) ∧
      ∀ m, PublicReached Lo ⟨next, loopedDevice, told⟩ m → ∃ (answer : iface.PollIngressSingleResult) (out : Lo.State),
        iface.ingress.InterfaceOf.poll_ingress_single Lo.link.mem Lo.ip.mem Lo.driver Lo.tcp Lo.udp next ⟨0#i64⟩ loopedDevice told =
          ok (answer, out.toTuple) ∧ WaitsForRest out := by
  obtain ⟨fresh, next, make, configured, _, mtu, source, medium, one, head, _, sizes, now, unchanged, generation, noNotices,
    linkLater, sixCurrent, ready, _, _, limit, due⟩ := bare_ip_loopback_interface_configure room ipRoom sources ports ipv4Ids ⟨0#i64⟩
  have quiet := (bare_ip_loopback_configured_interface_quiet sources ports ipv4Ids ⟨0#i64⟩ fresh next make configured mtu medium
    source sizes head one loopback_zero_instant_ms).1
  have made := iface_new_initial_facts bareIpLoopbackDevice none sources ports ipv4Ids _ _ _ fresh make
  obtain ⟨idle, table⟩ := set_ip_addrs_ip_idle configured (iface_new_given_routes make) made.ip_idle
  have free : 0 < next.stack.ip.reasm.count.val := by rw [table, made.ip_slots]; decide
  -- the sockets, told of the address
  obtain ⟨told, row, given, current, quietSockets⟩ := set.set_ip_addrs configured source sizes generation noNotices linkLater
    sixCurrent
  refine ⟨fresh, next, told, loopback_new_any loopedDevice make, given, fun m reached => ?_⟩
  -- the fragment is for this host, and is kept
  obtain ⟨header, data, fragment, length, from_, dest⟩ := IpLayerTop.looped_fragment
  have taken := reached.ipRel.1.takes_fragment idle free fragment (by rw [length]; decide)
    (Machines.callNow next.stack.last_now) .Unicast
  have here := bare_ip_loopback_classify_ipv4 next.stack.ip.host one head (by rw [ready.config]; rfl)
  rw [← fragment.arrive (by rw [from_, dest]; exact here)] at taken
  obtain ⟨ip, kept, clock, six, waits⟩ : ∃ ip : StackEffect.StackIp Lo.ip,
      v4.arrive (ipMem Lo.ip) next.stack.ip (Machines.callNow next.stack.last_now) .Unicast
        IpLayerTop.loopedFragment = ok (.Done, ip) ∧
      ip.host.now = 0#u64 ∧ ip.host.six = next.stack.ip.host.six ∧ ip.reasm.earliest ≠ core.num.U64.MAX := by
    obtain ⟨_, kept, waits⟩ := taken
    refine ⟨_, kept, ?_, rfl, waits⟩
    change (if Machines.callNow next.stack.last_now > next.stack.ip.host.now then _ else _) = _
    rw [quiet.lastNow, quiet.ipHostNow]
    rw [Machines.callNow_of_lt (by simp [U64.max, U64.numBits])]
    simp
  -- the call returns, so each of its steps is the one that runs
  obtain ⟨answer, out, run⟩ : ∃ (answer : iface.PollIngressSingleResult) (out : Lo.State),
      iface.ingress.InterfaceOf.poll_ingress_single Lo.link.mem Lo.ip.mem Lo.driver Lo.tcp Lo.udp next ⟨0#i64⟩ loopedDevice told =
        ok (answer, out.toTuple) :=
    reached.pollIngressSingle_returns bareIpLoopback_receives trivial (poll_premises (addressesSet_owned _ _ _)) ⟨0#i64⟩
  refine ⟨answer, out, run, ?_⟩
  obtain ⟨eff, timed, cfg, acquiring, active, polled, frame, steps⟩ :=
    (ingress_single_run_iff (start := (⟨next, loopedDevice, told⟩ : Lo.State))).mp run
  obtain ⟨advance, routes, entry, device, receive⟩ := steps
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((advance_time_still now).symm.trans advance)
  simp only [unchanged, Bool.false_eq_true, ↓reduceIte] at routes
  obtain rfl := Library.ok_inj routes
  obtain ⟨ready_, dev, socks⟩ := polled
  dsimp only at entry device receive
  subst device
  cases entry with
  | regular apart | acquiring apart => exact absurd current apart
  | matched _ pull =>
    generalize clocked : clockedSockets told next.stack.last_now next.clockMicros = synced at pull
    have idle : ToldIdle row synced := by
      rw [← clocked]; exact { quietSockets with tcpIdle := { quietSockets.tcpIdle with } }
    have pulled := bare_ip_loopback_pull_after_receive next synced _ _ idle.rows idle.empty idle.empty idle.udpError idle.tcpReports idle.tcpDeferred
      noNotices linkLater sixCurrent
    obtain ⟨rfl, same⟩ := Library.ok_pair_inj (pulled.symm.trans pull)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    cases receive with
    | empty none_ => cases (Library.ok_pair_inj none_).1
    | frame some_ total enter deliver leave release again finish totalAfter =>
      obtain ⟨is, rfl⟩ := Library.ok_pair_inj some_
      obtain rfl := Option.some.inj is
      obtain rfl := Library.ok_inj enter
      obtain rfl := Library.ok_inj leave
      have delivered := looped_fragment_deliver (socketUpper Lo.tcp Lo.udp) next.stack _ _
        (by rw [limit]; simp [IpLayerTop.loopedFragment, core.num.Usize.MAX]; scalar_tac) due ready.emptyRoutes quiet.ipRoutes6Len kept
        (owned_unblocked_cold { synced with udp_quiet := true } idle.tcpDeferred idle.udpDeferred)
      replace delivered := (deliver_frame_ip_eq _ _ _ _ medium).symm.trans delivered
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (delivered.symm.trans deliver)
      have pulled := bare_ip_loopback_pull_after_receive { next with stack := { next.stack with ip } }
        { synced with udp_quiet := true, tcp := { synced.tcp with due_at := 0#u64, input := true, touched := true } } _ _ idle.rows
        idle.empty idle.empty idle.udpError idle.tcpReports idle.tcpDeferred noNotices linkLater (by rw [six]; exact sixCurrent)
      obtain ⟨rfl, same⟩ := Library.ok_pair_inj (pulled.symm.trans again)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      obtain ⟨_, held, finish⟩ := StackEffect.socketSet_finish_poll_iff.mp finish
      obtain rfl := Library.ok_inj (((TcpEffect.held_text_waits_effect _).mpr (.timed idle.tcpIdle.timed)).symm.trans held)
      unfold sockets.upper.SocketSet.finish_egress_poll at finish
      simp only [idle.tcpFacade.1, idle.tcpFacade.2, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair] at finish
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj finish
      refine ⟨clock, waits, ?_, ?_, idle.udpCount⟩
      · exact LinkLayerTop.wake_never Lo.link.mem quiet.linkOwedLen quiet.linkOwedUpLen quiet.linkDueField quiet.linkArpDue
          (by rw [quiet.linkNow]; decide)
      · exact { idle.tcpIdle with }

#print axioms StandardOwnedSocketStart.set_ip_addrs
#print axioms looped_fragment_poll

end StackGlue.Poll
