import StackProofs.Top.Glue.PollConfiguredNativeSyncSteps
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness

/-! # Full native `pollBeforeEgress` staged entry replay without unrestricted step premises

Carries `StagedOuter` (aligned `OuterChainInv` or clock-lagged
`OuterChainInvAtLinkStage`) through every native operation of `pollBeforeEgress`:
1. `stagedOuter_prepare_bootstrap`: bootstrap socket sync + `refresh_ipv4_bootstrap`.
2. `stagedOuter_receive_frames`: 0 frames keeps `StagedOuter`; any received frame
   recovers full `OuterChainInv` on frame 1 via `laws.linkLaws.arrive_bridge`.
3. `stagedOuter_pull_transports`: TCP/UDP report pulls preserve `StagedOuter`
   via upper-only `call` lifts without touching Link.
4. `stagedOuter_drain_link_up` and `stagedOuter_pull_phase`: fast-path `linkTakes.pull`
   leaves Link untouched in `StagedOuter`; slow-path `linkTakes.pull` recovers
   full `OuterChainInv` via `laws.linkLaws.pull_bridge`, followed by transport
   pulls and optional atomic `sync_sockets_slow`.
5. `poll_before_egress_native_admitted`: complete native `pollBeforeEgress`
   entry replay producing `PollReach (openPollAddressedConfigApi ...)`,
   `EgressEntryByRows`, `LowerStackReady`, and `StagedOuter` with zero
   `LinkRoutesStep`, `IpRoutesStep`, `UdpSyncStep`, or `clockAligned` premises. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackDriven.Prepare (networkTakes transportsTakes)
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

section NativePrefix

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
variable {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-! ## Section 1: Bootstrap, RX arrival, and transport/link maintenance on `StagedOuter` -/

/-- Native `prepare_sockets_bootstrap` preserves `StagedOuter` across both
aligned and clock-lagged Link stages. -/
theorem stagedOuter_prepare_bootstrap
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    {s : iface.InterfaceOf R MB} {ss next : Socks} {control : Control} {active : Bool}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ready : LowerStackReady s.stack)
    (udpReady : PrefixUdp.socketReady udp ss)
    (contextMtu : allowTcp = false → s.cx.device_ip_mtu = deviceMtu)
    (st : StagedOuter bundle laws.linkLaws s.stack joined)
    (ran : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp s ss = ok (active, next)) :
    ∃ final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows s next control final ∧
      PrefixUdp.socketReady udp next ∧
      facade.has_aux_flag next.config_gen = ok active ∧
      next.tcp.host.too_big = ss.tcp.host.too_big ∧
      next.udp.udp.too_big = ss.udp.udp.too_big ∧
      StagedOuter bundle laws.linkLaws s.stack final := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap Stack.impl.config_gen at ran
  rw [Std.bind_ok] at ran
  obtain ⟨needs, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨middle, synced, ran⟩ := Library.bind_ok_inv ran
  have kept : ∃ joined',
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined' ∧
      RelatedByRows TcpRows s middle control joined' ∧
      PrefixUdp.socketReady udp middle ∧
      middle.tcp.host.too_big = ss.tcp.host.too_big ∧
      middle.udp.udp.too_big = ss.udp.udp.too_big ∧
      StagedOuter bundle laws.linkLaws s.stack joined' := by
    cases needs with
    | false =>
      cases Library.ok_inj synced
      exact ⟨joined, prior, related, udpReady, rfl, rfl, st⟩
    | true =>
      obtain ⟨joined', reached, byRows, st'⟩ :=
        stagedOuter_sync_sockets_slow_atomic laws tcpRows prior related ready udpReady contextMtu st synced
      obtain ⟨ready', count, _, _, udpNotice, tcpNotice, _, _⟩ := sync_socket_fields udpRows udpReady synced
      have hReadyMid : PrefixUdp.socketReady udp middle := by
        unfold PrefixUdp.socketReady
        rw [count]
        exact ready'
      exact ⟨joined', reached, byRows, hReadyMid, tcpNotice, udpNotice, st'⟩
  obtain ⟨joined', reached, byRows, ready', tcpNotice, udpNotice, st'⟩ := kept
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at ran
  obtain ⟨bit, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨gen, set, flag⟩ := has_aux_flag_aux_gen_set middle.config_gen bit
  rw [set, Std.bind_ok] at ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  exact ⟨joined', reached, byRows, ready', flag, tcpNotice, udpNotice, st'⟩

theorem ifaceArrive_eq_of_linkArrive_eq
    {j : Layers} {link' : StackDriven.LinkState} {now : U64}
    {frame : Slice U8}
    (hArr : linkTakes.arrive j.lower.lower now { bytes := frame } =
      linkTakes.arrive link' now { bytes := frame }) :
    StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst R MB j now { bytes := frame } =
    StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst R MB
      { j with lower := { j.lower with lower := link' } } now { bytes := frame } := by
  unfold StackGlue.ifaceArrive
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive]
  unfold layer.arrive_through
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive]
  unfold layer.arrive_through
  rw [hArr]

/-- Native `receive_frames`: 0 frames leaves `StagedOuter` untouched; any received
frame recovers full `OuterChainInv` on frame 1 via `laws.linkLaws.arrive_bridge`. -/
theorem stagedOuter_receive_frames
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {isIp acquiring : Bool} {tick : time.Instant}
    {s next : iface.InterfaceOf R MB} {before after : Socks} {d d' : D}
    {received : Bool} {control : Control}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄)
    (tcpRows : RowsLawful TcpRows) (tcpArrival : TcpArrivalRows tcp)
    (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (medium : acquiring = false → (isIp = true → s.stack.link.medium = .Ip) ∧
      (isIp = false → s.stack.link.medium = .Ethernet))
    (related : RelatedByRows TcpRows s before control joined)
    (quiet : before.tcp.host.too_big = none ∧ before.udp.udp.too_big = none)
    (udpReady : PrefixUdp.socketReady udp before)
    (due : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val)
    (lastMax : s.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (st : StagedOuter bundle laws.linkLaws s.stack joined)
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp s tick d before =
      ok (received, next, d', after)) :
    ∃ frames control' final,
      RxDeviceTrace driver tick d frames d' ∧ received = !frames.isEmpty ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows next after control' final ∧
      after.tcp.host.too_big = none ∧ after.udp.udp.too_big = none ∧
      control'.networkPending = control.networkPending ∧
      control'.transportPending = control.transportPending ∧
      next.now = s.now ∧ next.cx = s.cx ∧ next.changed = s.changed ∧
      next.stack.last_now = s.stack.last_now ∧ next.stack.turn = s.stack.turn ∧
      next.stack.link.medium = s.stack.link.medium ∧ PrefixUdp.socketReady udp after ∧
      next.stack.link_due.val = min next.stack.link.due.val next.stack.link.arp_due.val ∧
      StagedOuter bundle laws.linkLaws next.stack final := by
  unfold iface.ingress.InterfaceOf.receive_frames at run
  have native := (receive_frames_loop_iff isIp acquiring driver tcp udp tick s d before false _).mp run
  obtain ⟨frames, control', final, trace, flag, joinedRun, kept, quietTcp, quietUdp,
    networkPending, transportPending, nowEq, contextEq, changedEq, clockEq, turnEq,
    mediumAfter, readyAfter, dueAfter⟩ :=
    receive_loop_joined_by_rows tcpRows tcpArrival udpRows entries native medium related quiet udpReady due
  have hReach := join_arrive_run_reaches tcp udp prior joinedRun
  have hSt' : StagedOuter bundle laws.linkLaws next.stack final := by
    cases joinedRun with
    | nil =>
      have hClkEq : next.stack.last_now = s.stack.last_now := clockEq
      rcases st with hOut | ⟨t₀, ht₀, hClk⟩
      · exact Or.inl hOut
      · exact Or.inr ⟨t₀, by rw [hClkEq]; exact ht₀, hClk⟩
    | @cons _ j₁ _ frame rest answer step tail =>
      left
      rcases st with hOut | ⟨t₀, ht₀, hClk⟩
      · have hSub : PollReach tcp udp (pollAddressedTransportApi tcp udp (openPollApi tcp udp deviceMtu))
            joined final :=
          with_addressed_transport_api (join_arrive_run_reaches tcp udp Reach.start (.cons step tail))
        exact (layerStatesLive_of_reach_addressed_transport_of
          (fun ran outer => (layerStatesLive_of_schedule_from (layerStatesLive_of_outerChainInv outer) ran).outerInv)
          hSub hOut).outerInv
      · obtain ⟨hOuterT, _⟩ := hClk.at_target_outerChainInv
        obtain ⟨_, _, _, ⟨_, ⟨_, _, ⟨_, hL⟩, _, _, _⟩, _⟩, _, _⟩ := hClk
        have hCallEq : Machines.callNow s.stack.last_now = s.stack.last_now :=
          (callNow_eq_of_le_max_instant_ms lastMax).2
        have hReachT : t₀.val ≤ (Machines.callNow s.stack.last_now).val := by
          rw [hCallEq]; exact ht₀
        have hArrEq := laws.linkLaws.arrive_bridge { bytes := frame } hL hReachT
        have stepT : StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
            udp.fictionet_layer_udpmemoryMemoryInst R MB
            (joinedWithLinkStage laws.linkLaws joined t₀) s.stack.last_now { bytes := frame } =
            ok (answer, j₁) := by
          dsimp only [joinedWithLinkStage]
          rw [← ifaceArrive_eq_of_linkArrive_eq (tcp := tcp) (udp := udp) hArrEq]
          exact step
        have hSub : PollReach tcp udp (pollAddressedTransportApi tcp udp (openPollApi tcp udp deviceMtu))
            (joinedWithLinkStage laws.linkLaws joined t₀) final :=
          with_addressed_transport_api (join_arrive_run_reaches tcp udp Reach.start (.cons stepT tail))
        exact (layerStatesLive_of_reach_addressed_transport_of
          (fun ran outer => (layerStatesLive_of_schedule_from (layerStatesLive_of_outerChainInv outer) ran).outerInv)
          hSub hOuterT).outerInv
  exact ⟨frames, control', final, trace, by simpa only [Bool.false_or] using flag,
    hReach, kept, quietTcp, quietUdp, networkPending, transportPending,
    nowEq, contextEq, changedEq, clockEq, turnEq, mediumAfter, readyAfter, dueAfter, hSt'⟩

theorem tcp_pull_steps_preserves
    {deviceMtu : U32} {now : U64} {Inv : Layers → Prop}
    {joined : Layers} {tOut : fictionet_layer_tcp.Tcp TM B G C O} {reports : List _}
    (steps : TcpPullSteps tcp.fictionet_layer_tcpmemoryMemoryInst now joined.upper.first reports tOut)
    (callStep : ∀ {j : Layers} {t' : fictionet_layer_tcp.Tcp TM B G C O} {rep},
      Inv j →
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu).call
        j.upper.first now (.inr (.inr ())) = ok (.inr (.inr rep), t') →
      Inv { j with upper := { j.upper with first := t' } })
    (inv : Inv joined) :
    Inv { joined with upper := { joined.upper with first := tOut } } := by
  generalize hStart : joined.upper.first = t0 at steps
  induction steps generalizing joined with
  | nil _ =>
    cases hStart
    exact inv
  | @cons _ mid _ rep _ read _ ih =>
    cases hStart
    have hCall : (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu).call
        joined.upper.first now (.inr (.inr ())) = ok (.inr (.inr rep), mid) := by
      dsimp only [TcpLayerTopJoin.tcpHostApiWithSettleOn]
      dsimp only [tcpTakesOf] at read
      rw [read, Std.bind_ok]; rfl
    have hMid := callStep inv hCall
    exact ih (joined := { joined with upper := { joined.upper with first := mid } }) hMid rfl

private theorem stagedOuter_tcp_pull_steps
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁} {targetClock now : U64}
    {joined : Layers} {tOut : fictionet_layer_tcp.Tcp TM B G C O} {reports : List _}
    (steps : TcpPullSteps tcp.fictionet_layer_tcpmemoryMemoryInst now joined.upper.first reports tOut)
    (inv : OuterChainInvAtLinkStage bundle linkLaws targetClock joined) :
    OuterChainInvAtLinkStage bundle linkLaws targetClock
      { joined with upper := { joined.upper with first := tOut } } :=
  tcp_pull_steps_preserves (deviceMtu := deviceMtu) steps
    (fun live called => outerChainInvAtLinkStage_upper_first_call live trivial called) inv

theorem udp_pull_run_preserves
    {now : U64} {Inv : Layers → Prop}
    {joined : Layers} {uOut : fictionet_layer_udp.Udp UM U P Rows Addr}
    (steps : UdpPullRun udp.fictionet_layer_udpmemoryMemoryInst now joined.upper.second uOut)
    (callStep : ∀ {j : Layers} {u' : fictionet_layer_udp.Udp UM U P Rows Addr} {rep},
      Inv j →
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst)).call
        j.upper.second now (.inr ()) = ok (.inr rep, u') →
      Inv { j with upper := { j.upper with second := u' } })
    (inv : Inv joined) :
    Inv { joined with upper := { joined.upper with second := uOut } } := by
  generalize hStart : joined.upper.second = u0 at steps
  induction steps generalizing joined with
  | nil pulled =>
    cases hStart
    have hCall : (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst)).call
        joined.upper.second now (.inr ()) = ok (.inr .Nothing, joined.upper.second) := by
      dsimp only [UdpLayerTop.udpApiWithPull]
      dsimp only [udpLayerTakes] at pulled
      rw [pulled, Std.bind_ok]; rfl
    exact callStep inv hCall
  | @single _ u1 rep pulled =>
    cases hStart
    have hCall : (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst)).call
        joined.upper.second now (.inr ()) = ok (.inr rep, u1) := by
      dsimp only [UdpLayerTop.udpApiWithPull]
      dsimp only [udpLayerTakes] at pulled
      rw [pulled, Std.bind_ok]; rfl
    exact callStep inv hCall
  | @cons _ mid _ rep pulled _ ih =>
    cases hStart
    have hCall : (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst)).call
        joined.upper.second now (.inr ()) = ok (.inr rep, mid) := by
      dsimp only [UdpLayerTop.udpApiWithPull]
      dsimp only [udpLayerTakes] at pulled
      rw [pulled, Std.bind_ok]; rfl
    have hMid := callStep inv hCall
    exact ih (joined := { joined with upper := { joined.upper with second := mid } }) hMid rfl

private theorem stagedOuter_udp_pull_run
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁} {targetClock now : U64}
    {joined : Layers} {uOut : fictionet_layer_udp.Udp UM U P Rows Addr}
    (steps : UdpPullRun udp.fictionet_layer_udpmemoryMemoryInst now joined.upper.second uOut)
    (inv : OuterChainInvAtLinkStage bundle linkLaws targetClock joined) :
    OuterChainInvAtLinkStage bundle linkLaws targetClock
      { joined with upper := { joined.upper with second := uOut } } :=
  udp_pull_run_preserves steps
    (fun live called => outerChainInvAtLinkStage_upper_second_call live trivial called) inv

private theorem tcp_pull_run_steps_local
    {tick : U64} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    (run : TcpPullRun tcp.fictionet_layer_tcpmemoryMemoryInst tick t t') :
    ∃ reports, TcpPullSteps tcp.fictionet_layer_tcpmemoryMemoryInst tick t reports t' := by
  induction run with
  | stop read => exact ⟨[.Nothing], .cons read (.nil _)⟩
  | step _ read _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .cons read rest⟩

private theorem tcp_report_steps_by_rows_local
    (law : RowsLawful TcpRows)
    {tick : U64} {before after : fictionet_layer_tcp.Tcp TM B G C O} {reports : List _}
    (steps : TcpPullSteps tcp.fictionet_layer_tcpmemoryMemoryInst tick before reports after) :
    ∀ {other : C}, RowsAgree TcpRows before.rows other →
      ∃ written, TcpPullSteps tcp.fictionet_layer_tcpmemoryMemoryInst tick { before with rows := other } reports
        { after with rows := written } ∧
        RowsAgree TcpRows after.rows written := by
  induction steps with
  | nil =>
    intro other same
    exact ⟨other, .nil _, same⟩
  | cons read _ ih =>
    intro other same
    obtain ⟨written, pull, agreed⟩ := tcp_pull_rows law same read
    obtain ⟨last, rest, kept⟩ := ih agreed
    exact ⟨last, .cons pull rest, kept⟩

/-- Replay the native transport pulls on row-related sockets and a supplied history invariant. -/
theorem native_pull_transports_preserves
    {initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {Inv : Layers → Prop}
    (tcpRows : RowsLawful TcpRows)
    {s : iface.InterfaceOf R MB} {before after : Socks} {control : Control}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s before control joined)
    (tcpStep : ∀ {j : Layers} {out : fictionet_layer_tcp.Tcp TM B G C O} {reports},
      TcpPullSteps tcp.fictionet_layer_tcpmemoryMemoryInst s.stack.last_now j.upper.first reports out →
      Inv j → Inv { j with upper := { j.upper with first := out } })
    (udpStep : ∀ {j : Layers} {out : fictionet_layer_udp.Udp UM U P Rows Addr},
      UdpPullRun udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now j.upper.second out →
      Inv j → Inv { j with upper := { j.upper with second := out } })
    (st : Inv joined)
    (run : sockets.upper.SocketSet.pull_transports tcp udp before s.stack.last_now = ok after) :
    ∃ final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows s after control final ∧
      Inv final := by
  unfold sockets.upper.SocketSet.pull_transports at run
  obtain ⟨⟨pulled, drained⟩, tcpPull, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, steps⟩ := tcp_pull_run_steps_local (tcp_pull_reports_to_run tcp tcpPull).1
  obtain ⟨tcpOut, reported, run⟩ := Library.bind_ok_inv run
  have sameHost : tcpOut.host = drained.host := by
    cases pulled <;> (cases Library.ok_inj reported; rfl)
  rw [← sameHost] at steps
  obtain ⟨written, reads, agreed⟩ := tcp_report_steps_by_rows_local tcpRows steps related.1
  have joinedTcp : joined.upper.first = { before.tcp.host with rows := joined.upper.first.rows } :=
    congrArg (fun j : Layers => j.upper.first) related.2
  rw [← joinedTcp] at reads
  let middle : Layers := { joined with upper := { joined.upper with first := { tcpOut.host with rows := written } } }
  have calls : PollReach tcp udp (openPollApi tcp udp deviceMtu) joined middle :=
    (tcp_report_pulls_reach_joined (tcp := tcp) (udp := udp)
      (udpApi := UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst)) reads).withScheduleCalls
  have middleRel : RelatedByRows TcpRows s { before with tcp := tcpOut } control middle := by
    refine ⟨agreed, ?_⟩
    dsimp only [middle]; rw [related.2]; rfl
  have reached := prior.append (with_addressed_config_api calls allowTcp)
  have hMidSt : Inv middle := tcpStep reads st
  obtain ⟨quiet, _, run⟩ := Library.bind_ok_inv run
  cases quiet with
  | true =>
    simp only [↓reduceIte, ok.injEq] at run
    subst after
    exact ⟨middle, reached, middleRel, hMidSt⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨udpOut, udpPull, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨udpSteps, _⟩ := udp_pull_all_to_run udp udpPull
    have sameUdp : middle.upper.second = before.udp.udp :=
      congrArg (fun j : Layers => j.upper.second) middleRel.2
    rw [← sameUdp] at udpSteps
    have more : PollReach tcp udp (openPollApi tcp udp deviceMtu) middle
        { middle with upper := { middle.upper with second := udpOut.udp } } :=
      (udp_report_pulls_reach_joined (tcp := tcp) (udp := udp)
        (tcpApi := TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
        udpSteps).withScheduleCalls
    have hFinalSt := udpStep udpSteps hMidSt
    refine ⟨_, reached.append (with_addressed_config_api more allowTcp), ⟨agreed, ?_⟩, hFinalSt⟩
    conv_lhs => rw [middleRel.2]
    rfl

/-- Native `SocketSet.pull_transports` preserves `StagedOuter` without touching
Link or IP. -/
theorem stagedOuter_pull_transports
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (tcpRows : RowsLawful TcpRows)
    {s : iface.InterfaceOf R MB} {before after : Socks} {control : Control}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s before control joined)
    (st : StagedOuter bundle linkLaws s.stack joined)
    (run : sockets.upper.SocketSet.pull_transports tcp udp before s.stack.last_now = ok after) :
    ∃ final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows s after control final ∧
      StagedOuter bundle linkLaws s.stack final :=
  native_pull_transports_preserves (Inv := StagedOuter bundle linkLaws s.stack) tcpRows prior related
    (fun steps live => by
      rcases live with stable | ⟨target, bounded, staged⟩
      · left
        have calls : PollReach tcp udp (openPollApi tcp udp deviceMtu) _ _ :=
          (tcp_report_pulls_reach_joined (tcp := tcp) (udp := udp)
          (udpApi := UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
            (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
          (deviceMtu := deviceMtu) steps).withScheduleCalls
        exact (layerStatesLive_of_schedule_from (layerStatesLive_of_outerChainInv stable) calls).outerInv
      · exact Or.inr ⟨target, bounded, stagedOuter_tcp_pull_steps steps staged⟩)
    (fun steps live => by
      rcases live with stable | ⟨target, bounded, staged⟩
      · left
        have calls : PollReach tcp udp (openPollApi tcp udp deviceMtu) _ _ :=
          (udp_report_pulls_reach_joined (tcp := tcp) (udp := udp)
          (tcpApi := TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
          steps).withScheduleCalls
        exact (layerStatesLive_of_schedule_from (layerStatesLive_of_outerChainInv stable) calls).outerInv
      · exact Or.inr ⟨target, bounded, stagedOuter_udp_pull_run steps staged⟩)
    st run

/-- Replacing the initial Link state leaves the native drain return intact
when the first pull has the same result. -/
theorem drain_link_up_of_first_pull_eq {S : Type} {upper : Upper S}
    {stack next : Stack R MB} {before after : S} {shifted : StackDriven.LinkState}
    (pull : StackEffect.linkPull stack.link stack.last_now = StackEffect.linkPull shifted stack.last_now)
    (native : Stack.drain_link_up upper stack before = ok (next, after)) :
    Stack.drain_link_up upper { stack with link := shifted } before = ok (next, after) := by
  unfold Stack.drain_link_up at native ⊢
  obtain ⟨⟨link1, ip1, middle1⟩, hLoop, native⟩ := Library.bind_ok_inv native
  obtain ⟨_, hSync, native⟩ := Library.bind_ok_inv native
  obtain ⟨hNextEq, hAfterEq⟩ := Library.ok_pair_inj native
  have hRun := (StackEffect.drain_link_up_loop_iff upper stack.link stack.ip
    before stack.last_now (link1, ip1, middle1)).1 hLoop
  have hRunT : StackEffect.DrainRun upper stack.last_now
      shifted stack.ip
      before (link1, ip1, middle1) := by
    cases hRun with
    | stop hRead => exact .stop (pull.symm.trans hRead)
    | taken hRead hUnb hRest => exact .taken (pull.symm.trans hRead) hUnb hRest
    | up hRead hDel hFail hHand hUnb hRest =>
      exact .up (pull.symm.trans hRead) hDel hFail hHand hUnb hRest
  have hLoopT := (StackEffect.drain_link_up_loop_iff upper
    shifted stack.ip
    before stack.last_now (link1, ip1, middle1)).2 hRunT
  simp only [hLoopT, Std.bind_ok, uncurry_apply_pair, hSync, hNextEq, hAfterEq]

/-- An idle first pull that leaves Link untouched only updates the due cache. -/
theorem drain_link_up_idle_keeps_layers {S : Type} {upper : Upper S}
    {stack next : Stack R MB} {before after : S}
    (pull : StackEffect.linkPull stack.link stack.last_now = ok (.Nothing, stack.link))
    (native : Stack.drain_link_up upper stack before = ok (next, after)) :
    next.link = stack.link ∧ next.ip = stack.ip ∧ next.turn = stack.turn ∧ after = before := by
  unfold Stack.drain_link_up at native
  obtain ⟨⟨link, ip, middle⟩, loop, native⟩ := Library.bind_ok_inv native
  obtain ⟨_, sync, native⟩ := Library.bind_ok_inv native
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj native
  have run := (StackEffect.drain_link_up_loop_iff upper stack.link stack.ip before
    stack.last_now (link, ip, middle)).1 loop
  cases run with
  | stop read =>
    have same := (Library.ok_pair_inj (read.symm.trans pull)).2
    rw [StackEffect.sync_link_due_eq] at sync
    split at sync <;> (cases Library.ok_inj sync; exact ⟨same, rfl, rfl, rfl⟩)
  | taken read _ _ => cases (Library.ok_pair_inj (read.symm.trans pull)).1
  | up read _ _ _ _ _ => cases (Library.ok_pair_inj (read.symm.trans pull)).1

/-- Native `Stack.drain_link_up`: fast-path `linkTakes.pull = ok (.Nothing, link)`
leaves `StagedOuter` untouched; slow-path `linkTakes.pull` recovers full
`OuterChainInv` via `laws.linkLaws.pull_bridge`. -/
theorem stagedOuter_drain_link_up
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (tcpRows : RowsLawful TcpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s : iface.InterfaceOf R MB} {next : Stack R MB} {before after : Socks} {control : Control}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s before control joined)
    (lastMax : s.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (st : StagedOuter bundle linkLaws s.stack joined)
    (ran : Stack.drain_link_up (socketUpper tcp udp) s.stack before = ok (next, after)) :
    ∃ final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows { s with stack := next } after control final ∧
      next.last_now = s.stack.last_now ∧ next.turn = s.stack.turn ∧
      next.link_due.val = min next.link.due.val next.link.arp_due.val ∧
      after.tcp.host.too_big = before.tcp.host.too_big ∧
      after.udp.udp.too_big = before.udp.udp.too_big ∧
      StagedOuter bundle linkLaws next final := by
  obtain ⟨written, native, kept⟩ := drain_link_up_rows tcpRows related.1 ran
  have hView0 : joined = joinedView s (socketWithRows before joined.upper.first.rows) control := related.2
  have hReach0 : PollReach tcp udp (openPollApi tcp udp deviceMtu) joined
      (joinedView s (socketWithRows before joined.upper.first.rows) control) := by
    rw [← hView0]; exact Reach.start
  obtain ⟨_, drain, stopped, clock, turn, due, tcpNotice, udpNotice⟩ :=
    drain_link_up_reaches tcp udp (control := control) hReach0 native (failed_v6_report_reaches entries)
  have hFinalReach : PollReach tcp udp (openPollApi tcp udp deviceMtu) joined
      (joinedView { s with stack := next } (socketWithRows after written) control) :=
    idle_link_pull_reaches drain stopped
  have hSt' : StagedOuter bundle linkLaws next
      (joinedView { s with stack := next } (socketWithRows after written) control) := by
    rcases st with hOut | ⟨t₀, ht₀, hClk⟩
    · left
      exact (layerStatesLive_of_schedule_from (layerStatesLive_of_outerChainInv hOut) hFinalReach).outerInv
    · have hClkKeep := hClk
      obtain ⟨hOuterT, _⟩ := hClk.at_target_outerChainInv
      obtain ⟨_, _, _, ⟨_, ⟨_, _, ⟨_, hL⟩, _, _, _⟩, _⟩, _, _⟩ := hClk
      have hLinkEq : joined.lower.lower = s.stack.link := by rw [related.2]; rfl
      rw [hLinkEq] at hL
      have hCallEq : Machines.callNow s.stack.last_now = s.stack.last_now :=
        (callNow_eq_of_le_max_instant_ms lastMax).2
      have hReachT : t₀.val ≤ (Machines.callNow s.stack.last_now).val := by
        rw [hCallEq]; exact ht₀
      rcases linkLaws.pull_bridge hL hReachT with hFast | hSlow
      · obtain ⟨linkSame, ipSame, turnSame, socketsSame⟩ :=
          drain_link_up_idle_keeps_layers hFast native
        have hJoinedSame : joinedView { s with stack := next } (socketWithRows after written) control = joined := by
          rw [hView0, ← socketsSame]
          simp only [joinedView, linkSame, ipSame, turnSame]
        rw [hJoinedSame]
        exact Or.inr ⟨t₀, by rw [clock]; exact ht₀, hClkKeep⟩
      · left
        have hNativeT := drain_link_up_of_first_pull_eq hSlow native
        have hTargetView : joinedWithLinkStage linkLaws joined t₀ =
            joinedView { s with stack := { s.stack with link := linkLaws.atTarget s.stack.link t₀ } }
              (socketWithRows before joined.upper.first.rows) control := by
          rw [related.2]; rfl
        have hReachT0 : PollReach tcp udp (openPollApi tcp udp deviceMtu)
            (joinedWithLinkStage linkLaws joined t₀)
            (joinedView { s with stack := { s.stack with link := linkLaws.atTarget s.stack.link t₀ } }
              (socketWithRows before joined.upper.first.rows) control) := by
          rw [hTargetView]; exact Reach.start
        obtain ⟨_, drainT, stoppedT, _, _, _, _, _⟩ :=
          drain_link_up_reaches tcp udp (control := control) hReachT0 hNativeT (failed_v6_report_reaches entries)
        exact (layerStatesLive_of_schedule_from (layerStatesLive_of_outerChainInv hOuterT)
          (idle_link_pull_reaches drainT stoppedT)).outerInv
  exact ⟨_, prior.append (with_addressed_config_api hFinalReach allowTcp), ⟨kept, rfl⟩,
    clock, turn, due, tcpNotice, udpNotice, hSt'⟩

end NativePrefix

#print axioms stagedOuter_prepare_bootstrap
#print axioms stagedOuter_receive_frames
#print axioms stagedOuter_pull_transports
#print axioms stagedOuter_drain_link_up

end StackGlue.Poll
