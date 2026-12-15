import StackProofs.Top.Glue.PollAddressedTransportReplay
import StackProofs.Top.Glue.PollEntryAcquireReplay
import StackProofs.Top.Glue.PollEntrySocketSyncRows
import StackProofs.Top.Glue.PollEntryRoutesReplay
import StackProofs.Top.Glue.PollEntryDrainRows

/-! Entry replay under the same configuration and transport API as egress. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The native report, route, acquisition, socket sync and addressed transport calls. -/
abbrev openPollAddressedConfigApi
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) :=
  pollAddressedTransportApi (R := R) (MB := MB) tcp udp
    (chainRoutesApi (chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu)))

theorem with_addressed_config_api {deviceMtu : U32} {before after : Layers}
    (run : PollReach tcp udp (openPollApi tcp udp deviceMtu) before after) :
    PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) before after :=
  with_addressed_transport_api run.withAcquireCalls.withSocketSyncCalls.withRoutesCalls

/-- The entry report replay stays available after adding the native config calls. -/
theorem prefixReplay_with_addressed_config {initial : Layers} {deviceMtu : U32}
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) :
    PrefixReplay tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial :=
  PrefixReplay.lift (fun {init} =>
    prefixReplay_with_addressed_pulls (initial := init) entries) with_addressed_config_api

/-- Replay every observed configuration write under the common poll API. -/
theorem prefixOperations_of_addressed_config {initial : Layers} {deviceMtu : U32}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop} :
    PrefixOperations tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial live where
  routesApplied _ _ _ _ _ prior related _ ran := by
    obtain ⟨reached, medium⟩ := routes_applied_reaches Reach.start related ran
      (api := chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu))
    exact ⟨prior.append (with_addressed_transport_api reached), medium⟩
  syncSocketsSlow _ _ _ _ _ prior related _ ran := by
    have reached := sync_sockets_slow_reaches_of_lift (deviceMtu := deviceMtu)
      (fun base => base.withAcquireCalls) Reach.start related ran
    exact prior.append (with_addressed_transport_api reached.withRoutesCalls)
  setAcquiring4 _ _ _ _ _ _ prior related _ ran :=
    set_acquiring4_reaches_of_lift
      (fun step => with_addressed_transport_api step.withSocketSyncCalls.withRoutesCalls) prior related ran

/-- Native route configuration works with the reached TCP row table unchanged. -/
theorem routes_applied_reaches_in_addressed_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {s : iface.InterfaceOf R MB}
    {next : Stack R MB} {ss : Sockets} {control : Control}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ran : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, next)) :
    ∃ final, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial final ∧
      RelatedByRows TcpRows { s with stack := next, changed := false } ss control final ∧
      final.upper = joined.upper ∧ next.link.medium = s.stack.link.medium := by
  let view : Sockets := { ss with tcp := { ss.tcp with host := { ss.tcp.host with
    rows := joined.upper.first.rows } } }
  have exactView : Related s view control joined := related.2
  obtain ⟨replayed, medium⟩ := routes_applied_reaches Reach.start exactView ran
    (tcp := tcp) (udp := udp)
    (api := chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu))
  have turn : next.turn = s.stack.turn := (stack_configure_factor ran).2.2.2.1
  refine ⟨_, prior.append (with_addressed_transport_api replayed), ⟨related.1, rfl⟩, ?_, medium⟩
  rw [exactView]
  simp only [joinedView, turn]

/-- IPv4 acquisition records its actual IP write without changing either transport view. -/
theorem set_acquiring4_reaches_in_addressed_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {s : iface.InterfaceOf R MB}
    {next : Stack R MB} {ss : Sockets} {control : Control} {active : Bool}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ran : Stack.set_acquiring4 s.stack active = ok next) :
    ∃ final, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial final ∧
      RelatedByRows TcpRows { s with stack := next } ss control final ∧
      final.upper = joined.upper := by
  let view : Sockets := { ss with tcp := { ss.tcp with host := { ss.tcp.host with
    rows := joined.upper.first.rows } } }
  have exactView : Related s view control joined := related.2
  have replayed := set_acquiring4_reaches_of_lift
    (fun step => with_addressed_transport_api step.withSocketSyncCalls.withRoutesCalls)
    prior exactView ran
  obtain ⟨write, _⟩ := set_acquiring4_related s view active exactView
  have same := Library.ok_inj (ran.symm.trans write)
  refine ⟨_, replayed, ⟨related.1, rfl⟩, ?_⟩
  rw [same, exactView]
  rfl

/-- The configured API keeps both TCP row views through native socket synchronization. -/
theorem sync_sockets_slow_reaches_in_addressed_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {s : iface.InterfaceOf R MB}
    {ss next : Sockets} {control : Control}
    (rows : RowsLawful TcpRows)
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ran : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok next) :
    ∃ final, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial final ∧
      RelatedByRows TcpRows s next control final := by
  obtain ⟨final, reached, kept⟩ := sync_sockets_slow_reaches_by_rows_of_lift
    (deviceMtu := deviceMtu) rows (fun base => base.withAcquireCalls) Reach.start related ran
  exact ⟨final, prior.append (with_addressed_transport_api reached.withRoutesCalls), kept⟩

/-- Bootstrap synchronization and the run's actual acquisition bit preserve the reached row view. -/
theorem prepare_bootstrap_reaches_in_addressed_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {s : iface.InterfaceOf R MB}
    {ss next : Sockets} {control : Control} {active : Bool}
    (tcpRows : RowsLawful TcpRows)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ready : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst ss.udp.count ss.udp.udp)
    (ran : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp s ss = ok (active, next)) :
    ∃ final, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial final ∧
      RelatedByRows TcpRows s next control final ∧
      PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst next.udp.count next.udp.udp ∧
      facade.has_aux_flag next.config_gen = ok active := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap Stack.impl.config_gen at ran
  rw [Std.bind_ok] at ran
  obtain ⟨needs, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨middle, synced, ran⟩ := Library.bind_ok_inv ran
  have kept : ∃ joined', PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial joined' ∧
      RelatedByRows TcpRows s middle control joined' ∧
      PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst middle.udp.count middle.udp.udp := by
    cases needs with
    | false =>
      cases Library.ok_inj synced
      exact ⟨joined, prior, related, ready⟩
    | true =>
      obtain ⟨joined', reached, byRows⟩ :=
        sync_sockets_slow_reaches_in_addressed_config_by_rows tcpRows prior related synced
      obtain ⟨ready', count, _, _, _, _, _, _⟩ := sync_socket_fields udpRows ready synced
      exact ⟨joined', reached, byRows, count.symm ▸ ready'⟩
  obtain ⟨joined', reached, byRows, ready'⟩ := kept
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at ran
  obtain ⟨bit, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨gen, set, flag⟩ := has_aux_flag_aux_gen_set middle.config_gen bit
  rw [set, Std.bind_ok] at ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  exact ⟨joined', reached, byRows, ready', flag⟩

/-- Replay the actual pull phase, including optional socket sync, on both row views. -/
theorem pull_phase_reaches_in_addressed_config_by_rows
    {initial joined : Layers} {deviceMtu : U32} {s next : iface.InterfaceOf R MB}
    {ss after : Sockets} {control : Control} {udpEmpty : Bool}
    (tcpRows : RowsLawful TcpRows)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ready : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst ss.udp.count ss.udp.udp)
    (ran : iface.InterfaceOf.pull_phase tcp udp s ss = ok (udpEmpty, next, after)) :
    ∃ final, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial final ∧
      RelatedByRows TcpRows next after control final ∧
      PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst after.udp.count after.udp.udp := by
  have readyAfter := PrefixUdp.pull_phase_ready udpRows entries ready ran
  have native := ran
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, stack, middle⟩, maintained, _⟩ := Library.bind_ok_inv native
  obtain ⟨reached, maintainedReach, maintainedRows⟩ :=
    poll_maintenance_addressed_reaches_by_rows (deviceMtu := deviceMtu) tcpRows entries
      Reach.start related maintained
  have phaseReach := prior.append (with_addressed_config_api maintainedReach)
  rw [pull_phase_eq tcp udp s ss maintained] at ran
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨_, rfl, rfl⟩ := ran
    exact ⟨reached, phaseReach, maintainedRows, readyAfter⟩
  | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨needs, _, ran⟩ := Library.bind_ok_inv ran
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨_, rfl, rfl⟩ := ran
      exact ⟨reached, phaseReach, maintainedRows, readyAfter⟩
    | true =>
      simp only [↓reduceIte] at ran
      obtain ⟨_, synced, ran⟩ := Library.bind_ok_inv ran
      have result := Library.ok_inj ran
      simp only [Prod.mk.injEq] at result
      obtain ⟨_, rfl, rfl⟩ := result
      obtain ⟨final, finalReach, finalRows⟩ :=
        sync_sockets_slow_reaches_in_addressed_config_by_rows tcpRows phaseReach maintainedRows synced
      exact ⟨final, finalReach, finalRows, readyAfter⟩

/-- The native entry execution establishes its reach and socket facts in the
same call API that egress and closing use. -/
theorem PrefixLive.of_addressed_config {initial : Layers} {deviceMtu : U32}
    (tcpRows : RowsLawful TcpRows)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) :
    PrefixConfigBridge tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (PrefixLive tcp udp (PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial)) :=
  PrefixLive.of_operations tcpRows udpRows entries (prefixReplay_with_addressed_config entries)
    prefixOperations_of_addressed_config

/-- Assemble configured egress from the lower and active transport receipts.
TCP's clock, wake, and completion writes leave the UDP readiness invariant intact,
including when a deferred TCP host is skipped by its cached wake. -/
theorem egress_history_of_addressed_config
    {deviceMtu : U32} {initial : Layers} {now : time.Instant}
    {isIp udpEmpty tcpIdle : Bool}
    (tcpRows : RowsLawful TcpRows)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (lower : ∀ (point : Point) (answer : iface.Went) (stack : Stack R MB) (dev : D),
      UdpLiveEgressPoint tcp udp point →
      iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
        point.concrete.dev = ok (answer, stack, dev) →
      ∃ control joined output,
        let next : Point := ⟨{ point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev },
          control, joined⟩
        LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst point answer output next ∧
        RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined)
    (tcpActive : ∀ {dev0 : D}, TcpActiveReplayAtCursor driver now tcp udp
      (openPollAddressedConfigApi tcp udp deviceMtu) initial (UdpLiveEgressPoint tcp udp) isIp dev0)
    (udpReplay : ∀ {dev0 : D}, UdpStepOutcomeAtCursor driver now tcp udp
      (openPollAddressedConfigApi tcp udp deviceMtu) initial (UdpLiveEgressPoint tcp udp) isIp dev0) :
    EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle (openPollAddressedConfigApi tcp udp deviceMtu)
      initial (UdpLiveEgressPoint tcp udp) := by
  refine egressHistorySpec_of_udp_ready
    (tcpApi := TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
    udpRows with_addressed_config_api lower ?_
  intro _ _ _ _ _ _ _ _ cursor _ active returned
  refine egress_turn_of_native_turns ?_
    (fun cursor' udpRan => udp_turn_with_addressed_replay
      (fun cursor'' step => udpReplay cursor'' step) cursor' udpRan) cursor active returned
  intro _ _ _ _ _ _ tcpCursor tcpRan
  refine tcp_turn_of_addressed_transports
    (base := chainRoutesApi (chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu)))
    (scheduler := pollUdpCallsApi udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu))
    (fun ran => ran.withAcquireCalls.withSocketSyncCalls.withRoutesCalls)
    tcpRows (fun _ live => live.1) ?_ ?_ ?_
    (fun cursor' activeStep step => tcpActive cursor' activeStep step) tcpCursor tcpRan
  · intro _ _ _ live _ _ _ _ related
    exact ⟨related, live.2⟩
  · intro _ tick live _ _
    exact ⟨tcp_due_at_keeps_relatedByRows tick live.1, live.2⟩
  · intro _ _ _ live done
    exact ⟨(egress_done_keeps_relatedByRows_point live.1 done).2, live.2⟩

/-- A public poll can use the addressed API from the native entry through the closing sweep. -/
theorem public_poll_history_of_addressed_config
    {deviceMtu : U32} {initial joined : Layers} {rfc : Layers → Prop}
    {start out : State} {control : Control} {timestamp : time.Instant} {answer : iface.PollResult}
    (rows : RowsLawful TcpRows)
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop)
    (entry : PrefixConfigBridge tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial live)
    (inv : Input → Point → Prop)
    (entered : ∀ {input : Input} {control' : Control} {joined' : Layers},
      EgressEntryInv tcp udp live control input control' joined' →
      inv input ⟨input.state, control', joined'⟩)
    (egress : ∀ input tcpIdle, pollBeforeEgress driver tcp udp start timestamp = ok input →
      EgressQueueChoice tcp input.state input.udpEmpty tcpIdle →
      EgressHistorySpec driver input.now tcp udp input.isIp input.udpEmpty tcpIdle
        (openPollAddressedConfigApi tcp udp deviceMtu) initial (inv input))
    (related : Related start.ifaceState start.sockets control joined)
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial joined)
    (lastNowLeMax : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clockMicros : facade.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (linkDue : start.ifaceState.stack.link_due.val =
      min start.ifaceState.stack.link.due.val start.ifaceState.stack.link.arp_due.val)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (startLive : live start.ifaceState start.sockets control joined)
    (closingRelated : ∀ (input : Input) (point : Point), inv input point →
      RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (headline : ∀ final, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial final →
      rfc final)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ input rx tx controlOut final,
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      RxDeviceTrace driver input.now start.dev rx input.state.dev ∧
      input.received = !rx.isEmpty ∧
      TxDeviceTrace driver input.now input.state.dev tx out.dev ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial final ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧ rfc final := by
  refine public_poll_history_of_live_receipts live entry inv entered egress related prior lastNowLeMax
    clockMicros linkDue quiet startLive ?_ headline returned
  intro input point _ invariant reach sweep same
  obtain ⟨final, _, recordedSweep, kept, _⟩ := finish_egress_poll_reaches_with_lifted_calls rows
    with_addressed_config_api reach (closingRelated input point invariant) sweep same
  exact ⟨final, recordedSweep, kept⟩

#print axioms with_addressed_config_api
#print axioms prefixReplay_with_addressed_config
#print axioms prefixOperations_of_addressed_config
#print axioms routes_applied_reaches_in_addressed_config_by_rows
#print axioms set_acquiring4_reaches_in_addressed_config_by_rows
#print axioms sync_sockets_slow_reaches_in_addressed_config_by_rows
#print axioms prepare_bootstrap_reaches_in_addressed_config_by_rows
#print axioms pull_phase_reaches_in_addressed_config_by_rows
#print axioms PrefixLive.of_addressed_config
#print axioms egress_history_of_addressed_config
#print axioms public_poll_history_of_addressed_config

end StackGlue.Poll
