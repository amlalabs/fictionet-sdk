import StackProofs.Top.Glue.PollPublicRouteLifecycleBatch

/-! # Route-capable pull phase, poll prefix replay, and `InterfaceOf.configure` step

Proves:
1. `routeLifecycle_staged_outer_pull_phase`,
2. `routeLifecycle_prefix_advance_and_routes`,
3. `routeLifecycle_poll_before_egress_native`, and
4. `routeLifecycle_iface_configure_step`: handles both accepted nonempty-route
   `InterfaceOf.configure = ok (true, after)` (carrying exact installed IPv4/IPv6
   routes, default routers, and IPv6 addresses into `AdmittedRouteLifecycleStagedLive`
   and `PublicRouteStepObservation.configureAccepted`) and refused
   `InterfaceOf.configure = ok (false, after)` (preserving native state, installed
   routes, and `PublicRouteStepObservation.configureRefused`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open UdpLayerSim (Ab)
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackDriven.Prepare (linkTakes ipTakes networkTakes transportsTakes)
open LinkLayerState LinkLayerTop LinkEffect
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section RouteLifecyclePrefix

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
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

theorem routeLifecycle_staged_outer_pull_phase
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (hInvPred : UdpCountInvariant socketPred)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    {s after : iface.InterfaceOf R MB} {ss next : Socks} {control : Control} {udpEmpty : Bool}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ready : AdmittedNativePollReady udp s ss)
    (hSock : socketPred ss)
    (contextMtu : allowTcp = false → s.cx.device_ip_mtu = deviceMtu)
    (st : AdmittedStagedOuter bundle laws.linkLaws s.stack joined)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (run : iface.InterfaceOf.pull_phase tcp udp s ss = ok (udpEmpty, after, next)) :
    ∃ final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows after next control final ∧
      AdmittedNativePollReady udp after next ∧
      socketPred next ∧
      after.now = s.now ∧ after.cx = s.cx ∧ after.changed = s.changed ∧
      after.stack.last_now = s.stack.last_now ∧ after.stack.turn = s.stack.turn ∧
      after.stack.link.medium = s.stack.link.medium ∧
      after.stack.link_due.val = min after.stack.link.due.val after.stack.link.arp_due.val ∧
      next.tcp.host.reports_owed = false ∧
      next.tcp.host.too_big = ss.tcp.host.too_big ∧
      next.udp.udp.too_big = ss.udp.udp.too_big ∧
      (udpEmpty = true →
        next.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp next.udp = ok false) ∧
      AdmittedStagedOuter bundle laws.linkLaws after.stack final := by
  have hFinalPred : socketPred next :=
    hInvPred hSock (pull_phase_keeps_udp_count udpRows ready.socketsReady run)
  have readyAfter := PrefixUdp.pull_phase_ready udpRows ready.socketsReady run
  have readyStackAfter := (pull_phase_keeps_ready tcp udp run ready.lowerReady).1
  have native := run
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, lower, middle⟩, maintained, _⟩ := Library.bind_ok_inv native
  have midMedium := maintenance_keeps_medium tcp udp (self := s) maintained
  have maintStep : ∃ reached,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial reached ∧
      RelatedByRows TcpRows { s with stack := lower } middle control reached ∧
      lower.last_now = s.stack.last_now ∧ lower.turn = s.stack.turn ∧
      StackUdpSourcesValid lower ∧
      middle.tcp.host.reports_owed = false ∧
      middle.tcp.host.too_big = ss.tcp.host.too_big ∧
      middle.udp.udp.too_big = ss.udp.udp.too_big ∧
      (middle.udp_quiet = true →
        middle.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp middle.udp = ok false) ∧
      AdmittedStagedOuter bundle laws.linkLaws lower reached := by
    have mEq := maintained
    rw [poll_maintenance_now_eq] at mEq
    obtain ⟨⟨low0, afterLink⟩, drain, mEq⟩ := Library.bind_ok_inv mEq
    obtain ⟨afterPull, pulled, mEq⟩ := Library.bind_ok_inv mEq
    obtain ⟨⟨_, synced⟩, syncedRun, mEq⟩ := Library.bind_ok_inv mEq
    have result := Library.ok_inj mEq
    simp only [Prod.mk.injEq] at result
    obtain ⟨rfl, rfl, rfl⟩ := result
    have lowerReady : ∃ current,
        PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial current ∧
        RelatedByRows TcpRows { s with stack := low0 } afterLink control current ∧
        AdmittedNativePollReady udp { s with stack := low0 } afterLink ∧
        low0.last_now = s.stack.last_now ∧ low0.turn = s.stack.turn ∧
        afterLink.tcp.host.too_big = ss.tcp.host.too_big ∧
        afterLink.udp.udp.too_big = ss.udp.udp.too_big ∧
        AdmittedStagedOuter bundle laws.linkLaws low0 current := by
      split at drain
      · obtain ⟨cur, rCur, relCur, readyCur, clk, trn, _, tNot, uNot, stCur⟩ :=
          admitted_staged_outer_drain_link_up (linkLaws := laws.linkLaws) tcpRows udpRows
            prior related ready st drain
        exact ⟨cur, rCur, relCur, readyCur, clk, trn, tNot, uNot, stCur⟩
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj drain
        exact ⟨joined, prior, related, ready, rfl, rfl, rfl, rfl, st⟩
    obtain ⟨cur, rCur, relCur, readyCur, clk, trn, tNot, uNot, stCur⟩ := lowerReady
    obtain ⟨final, rPull, relPull, _, reports, tcpPull, udpPull, udpQuiet, stPull⟩ :=
      admitted_staged_outer_pull_transports (linkLaws := laws.linkLaws) tcpRows udpRows
        rCur relCur readyCur stCur pulled
    have ipEq : cur.lower.upper = low0.ip := by rw [relCur.2]; rfl
    obtain ⟨_, _, ipLive⟩ := emptyRoutes_staged_outer_ip_live stCur ipEq
    have sources := readyCur.udpSources.sync6 syncedRun (fun copied => copyValid ipLive copied)
    obtain ⟨linkSame, ipSame, turnSame, clockSame, _, _, _⟩ :=
      sync6_related { s with stack := low0 } afterPull syncedRun (control := control) rfl
    refine ⟨final, rPull, ⟨relPull.1, ?_⟩, clockSame.trans clk, turnSame.trans trn,
      sources, reports, tcpPull.trans tNot, udpPull.trans uNot, udpQuiet, ?_⟩
    · calc final = _ := relPull.2
        _ = _ := by simp only [joinedView, linkSame, ipSame, turnSame]
    · rcases stPull with hOut | ⟨t₀, ht₀, hClk0⟩
      · exact Or.inl hOut
      · exact Or.inr ⟨t₀, by rw [clockSame]; exact ht₀, hClk0⟩
  obtain ⟨midJoined, midReach, midRows, midClock, midTurn, midSources, midReports, midTcp, midUdp,
    midQuiet, midSt⟩ := maintStep
  have midReady := PrefixUdp.maintenance_ready udpRows (s := s) ready.socketsReady maintained
  have readyFinal (clockEq : after.stack.last_now = s.stack.last_now) (sourceEq : after.stack = lower) :
      AdmittedNativePollReady udp after next :=
    ⟨readyAfter, readyStackAfter, clockEq.symm ▸ ready.lastNowLeMax, sourceEq.symm ▸ midSources⟩
  have hMidCount : middle.udp.count = ss.udp.count := by
    have hMaintPull := pull_phase_eq tcp udp s ss maintained
    rw [hMaintPull] at run
    cases changed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, _, rfl⟩ := run
      exact pull_phase_keeps_udp_count udpRows ready.socketsReady native
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨needs, -, run⟩ := Library.bind_ok_inv run
      cases needs with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
        obtain ⟨_, _, rfl⟩ := run
        exact pull_phase_keeps_udp_count udpRows ready.socketsReady native
      | true =>
        simp only [↓reduceIte] at run
        obtain ⟨_, hsync, run⟩ := Library.bind_ok_inv run
        simp only [ok.injEq, Prod.mk.injEq] at run
        obtain ⟨_, _, rfl⟩ := run
        have hAll := pull_phase_keeps_udp_count udpRows ready.socketsReady native
        have hSyncC := (sync_socket_fields udpRows midReady hsync).2.1
        exact hSyncC.symm.trans hAll
  have hMidPred : socketPred middle := hInvPred hSock hMidCount
  rw [pull_phase_eq tcp udp s ss maintained] at run
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact ⟨midJoined, midReach, midRows, readyFinal midClock rfl, hFinalPred, rfl, rfl, rfl,
      midClock, midTurn, midMedium, readyStackAfter.linkDue, midReports, midTcp, midUdp, midQuiet, midSt⟩
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨needs, _, run⟩ := Library.bind_ok_inv run
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      exact ⟨midJoined, midReach, midRows, readyFinal midClock rfl, hFinalPred, rfl, rfl, rfl,
        midClock, midTurn, midMedium, readyStackAfter.linkDue, midReports, midTcp, midUdp, midQuiet, midSt⟩
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨synced, hsync, run⟩ := Library.bind_ok_inv run
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      obtain ⟨final, finalReach, finalRows, finalSt⟩ :=
        routeLifecycle_staged_outer_sync_sockets_slow laws tcpRows midReach midRows
          ⟨midReady, readyStackAfter, midClock.symm ▸ ready.lastNowLeMax, midSources⟩ hMidPred
          contextMtu midSt hsync
      obtain ⟨_, _, _, error, syncUdp, syncTcp, syncReports, _⟩ :=
        sync_socket_fields udpRows midReady hsync
      exact ⟨final, finalReach, finalRows, readyFinal midClock rfl, hFinalPred,
        rfl, rfl, rfl, midClock, midTurn, midMedium, readyStackAfter.linkDue, syncReports.trans midReports,
        syncTcp.trans midTcp, syncUdp.trans midUdp,
        fun quiet => ⟨error.trans (midQuiet quiet).1, sync_preserves_waiting_false udpRows midReady hsync (midQuiet quiet).2⟩,
        finalSt⟩

theorem routeLifecycle_prefix_advance_and_routes
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    {before timed configured : iface.InterfaceOf R MB} {ss : Socks}
    {timestamp effective : time.Instant} {control : Control}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows before ss control joined)
    (native : AdmittedNativePollReady udp before ss)
    (ifaceInv : PollIfaceInvariants before)
    (stagedIn : AdmittedStagedOuter bundle laws.linkLaws before.stack joined)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (advance : iface.InterfaceOf.advance_time before timestamp = ok (effective, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok configured) :
    ∃ final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows configured ss control final ∧
      PollIfaceInvariants configured ∧ AdmittedNativePollReady udp configured ss ∧
      configured.now = effective ∧ configured.changed = false ∧ configured.cx = before.cx ∧
      configured.stack.link.medium = before.stack.link.medium ∧
      AdmittedStagedOuter bundle laws.linkLaws configured.stack final := by
  let view := socketWithRows ss joined.upper.first.rows
  have exactBefore : Related before view control joined := related.2
  obtain ⟨_, _, advanceExact, nowEq, _, context, sameStack, _, _, clockInv, exactTimed⟩ :=
    advance_time_related before timestamp view exactBefore
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (advance.symm.trans advanceExact)
  obtain ⟨_, bounded, clock⟩ := clockInv ifaceInv.lastNowLeMax ifaceInv.clockMicros
  have timedRows : RelatedByRows TcpRows timed ss control joined := ⟨related.1, exactTimed⟩
  have timedReadyPair := advance_time_keeps_ready advance native.lowerReady
  have timedReady := timedReadyPair.1
  have timedMono : before.stack.last_now.val ≤ timed.stack.last_now.val := timedReadyPair.2.1
  have timedSources : StackUdpSourcesValid timed.stack :=
    native.udpSources.of_cache_eq (by rw [sameStack]) (by rw [sameStack])
  have timedDue : timed.stack.link_due.val = min timed.stack.link.due.val timed.stack.link.arp_due.val := by
    rw [sameStack]; exact ifaceInv.linkDue
  have timedMedium : timed.stack.link.medium = before.stack.link.medium := by rw [sameStack]
  have timedStaged : AdmittedStagedOuter bundle laws.linkLaws timed.stack joined := by
    rcases stagedIn with hOut | ⟨t₀, ht₀, hClk⟩
    · exact Or.inl hOut
    · exact Or.inr ⟨t₀, ht₀.trans timedMono, hClk⟩
  cases changed : timed.changed with
  | false =>
    simp only [changed, Bool.false_eq_true, ↓reduceIte, ok.injEq] at routes
    subst configured
    exact ⟨joined, prior, timedRows, ⟨bounded, nowEq.symm ▸ clock, timedDue⟩,
      ⟨native.socketsReady, timedReady, bounded, timedSources⟩,
      nowEq, changed, context, timedMedium, timedStaged⟩
  | true =>
    simp only [changed, ↓reduceIte] at routes
    have configuredReady := (routes_due_keeps_ready routes timedReady).1
    unfold iface.InterfaceOf.routes_due at routes
    obtain ⟨⟨applied, stack⟩, wrote, routes⟩ := Library.bind_ok_inv routes
    cases Library.ok_inj routes
    obtain ⟨_, unchanged, updated, _⟩ := routes_due_related timed view wrote exactTimed
    cases applied with
    | false =>
      cases unchanged rfl
      exact ⟨joined, prior, timedRows, ⟨bounded, nowEq.symm ▸ clock, timedDue⟩,
        ⟨native.socketsReady, timedReady, bounded, timedSources⟩,
        nowEq, rfl, context, timedMedium, timedStaged⟩
    | true =>
      obtain ⟨_, finalClock, finalDue, _⟩ := updated rfl
      obtain ⟨current, reached, rows, upperEq, finalMedium⟩ :=
        routes_applied_reaches_in_addressed_config_by_rows prior timedRows wrote
      have linkEq : joined.lower.lower = timed.stack.link := by rw [timedRows.2]; rfl
      have ipEq : joined.lower.upper = timed.stack.ip := by rw [timedRows.2]; rfl
      have currentEq : current =
          { joined with lower := { joined.lower with lower := stack.link, upper := stack.ip } } := by
        have turn := (stack_configure_factor wrote).2.2.2.1
        have rowsEq : current.upper.first.rows = joined.upper.first.rows := by rw [upperEq]
        rw [rows.2, timedRows.2]
        simp [joinedView, withTcpRows, turn, rowsEq]
      have staged := routeLifecycle_staged_outer_stack_configure laws linkEq ipEq
        timedReady.linkClock wrote timedStaged
      rw [← currentEq] at staged
      obtain ⟨_, _, ipLive⟩ := emptyRoutes_staged_outer_ip_live staged (by rw [currentEq])
      have sources := timedSources.configure wrote (fun same copied => by
        rw [← same] at ipLive; exact copyValid ipLive copied)
      have maxBound : stack.last_now ≤ facade.MAX_INSTANT_MS := by rw [finalClock]; exact bounded
      exact ⟨current, reached, rows, ⟨maxBound, by rw [nowEq, finalClock]; exact clock, finalDue⟩,
        ⟨native.socketsReady, configuredReady, maxBound, sources⟩,
        nowEq, rfl, context, finalMedium.trans timedMedium, staged⟩

theorem routeLifecycle_poll_before_egress_native
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {socketPred : Socks → Prop}
    {start : State} {timestamp : time.Instant} {input : Input} {control : Control}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (hInvPred : UdpCountInvariant socketPred)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows start.ifaceState start.sockets control joined)
    (ready : AdmittedNativePollReady udp start.ifaceState start.sockets)
    (inv : PollIfaceInvariants start.ifaceState)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (contextMtu : allowTcp = false → start.ifaceState.cx.device_ip_mtu = deviceMtu)
    (hSock : socketPred start.sockets)
    (stagedIn : AdmittedStagedOuter bundle laws.linkLaws start.ifaceState.stack joined)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    ∃ frames control' final,
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧
      input.received = !frames.isEmpty ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      EgressEntryByRows tcp udp input control control' final ∧
      AdmittedNativePollReady udp input.state.ifaceState input.state.sockets ∧
      socketPred input.state.sockets ∧
      AdmittedStagedOuter bundle laws.linkLaws input.state.ifaceState.stack final := by
  have tcpArrival : TcpArrivalRows tcp := tcp_arrival_rows_with_storage tcpRows
  unfold pollBeforeEgress at run
  obtain ⟨isIp, mediumRead, run⟩ := Library.bind_ok_inv run
  have medium := is_ip_medium_spec mediumRead
  obtain ⟨⟨now, timed, ss1⟩, clocked, run⟩ := Library.bind_ok_inv run
  obtain ⟨advance, hss1⟩ := advance_clocks_inv clocked
  have related1 : RelatedByRows TcpRows start.ifaceState ss1 control joined := by rw [hss1]; exact related
  have ready1 : AdmittedNativePollReady udp start.ifaceState ss1 := by
    rw [hss1]; exact ⟨ready.socketsReady, ready.lowerReady, ready.lastNowLeMax, ready.udpSources⟩
  have quiet1 : ss1.tcp.host.too_big = none ∧ ss1.udp.udp.too_big = none := by rw [hss1]; exact quiet
  have hSock1 : socketPred ss1 := hInvPred hSock (by rw [hss1])
  obtain ⟨cfg, config, run⟩ := Library.bind_ok_inv run
  obtain ⟨current, reached, cfgRows, cfgInv, cfgReady, cfgNow, cfgChanged, cfgContext, cfgMedium, cfgSt⟩ :=
    routeLifecycle_prefix_advance_and_routes laws prior related1 ready1 inv stagedIn copyValid advance config
  have cfgMtu : allowTcp = false → cfg.cx.device_ip_mtu = deviceMtu := fun disabled => by
    rw [cfgContext]; exact contextMtu disabled
  have cfgMedIp : isIp = true → cfg.stack.link.medium = .Ip := fun ip => cfgMedium.trans (medium.1 ip)
  have cfgMedEth : isIp = false → cfg.stack.link.medium = .Ethernet := fun eth => cfgMedium.trans (medium.2 eth)
  have runOrd : ∀ {st0 : State} {j0 : Layers},
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial j0 →
      RelatedByRows TcpRows st0.ifaceState st0.sockets control j0 →
      AdmittedNativePollReady udp st0.ifaceState st0.sockets →
      socketPred st0.sockets →
      (isIp = true → st0.ifaceState.stack.link.medium = .Ip) →
      (isIp = false → st0.ifaceState.stack.link.medium = .Ethernet) →
      st0.ifaceState.now = now → st0.ifaceState.changed = false →
      PollIfaceInvariants st0.ifaceState →
      (st0.sockets.tcp.host.too_big = none ∧ st0.sockets.udp.udp.too_big = none) →
      (allowTcp = false → st0.ifaceState.cx.device_ip_mtu = deviceMtu) →
      AdmittedStagedOuter bundle laws.linkLaws st0.ifaceState.stack j0 →
      st0.dev = start.dev →
      (do
        let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp st0.ifaceState st0.sockets
        let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
          driver tcp udp state now st0.dev sockets
        let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
        ok ⟨⟨state, dev, sockets⟩, now, isIp, received, udpEmpty⟩) = ok input →
      ∃ frames control' final,
        RxDeviceTrace driver input.now start.dev frames input.state.dev ∧
        input.received = !frames.isEmpty ∧
        PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
        EgressEntryByRows tcp udp input control control' final ∧
        AdmittedNativePollReady udp input.state.ifaceState input.state.sockets ∧
        socketPred input.state.sockets ∧
        AdmittedStagedOuter bundle laws.linkLaws input.state.ifaceState.stack final := by
    intro st0 j0 r0 rel0 rdy0 pred0 mIp mEth nEq cEq inv0 q0 mtu0 stO0 dev0 ordRun
    obtain ⟨⟨_, _, _⟩, prePulled, ordRun⟩ := Library.bind_ok_inv ordRun
    obtain ⟨⟨_, _, _, _⟩, received, ordRun⟩ := Library.bind_ok_inv ordRun
    obtain ⟨⟨_, _, _⟩, pulled, ordRun⟩ := Library.bind_ok_inv ordRun
    cases Library.ok_inj ordRun
    obtain ⟨_, preReach, preRows, preReady, prePred, preNow, preCtx, preChg, preClk, _, preMed,
      _, _, preTcp, preUdp, _, preSt⟩ :=
      routeLifecycle_staged_outer_pull_phase laws hInvPred tcpRows udpRows r0 rel0 rdy0
        pred0 mtu0 stO0 copyValid prePulled
    have rxPred : socketPred _ :=
      hInvPred prePred (receive_frames_keeps_udp_count entries
        (fun _ => ⟨fun ip => preMed.trans (mIp ip), fun eth => preMed.trans (mEth eth)⟩) received)
    obtain ⟨frames, control', midJ, trace, flag, rxReach, rxRows, rxTcp, rxUdp, netP, trP,
      rxNow, rxCtx, rxChg, rxClk, _, rxMed, rxReady, rxSt⟩ :=
      emptyRoutes_staged_outer_receive_frames laws.linkLaws tcpRows tcpArrival udpRows entries preReach
        (fun _ => ⟨fun ip => preMed.trans (mIp ip), fun eth => preMed.trans (mEth eth)⟩) preRows
        ⟨preTcp.trans q0.1, preUdp.trans q0.2⟩ preReady preSt received
    obtain ⟨final, pullReach, keptRows, pullReady, pullPred, pullNow, _, pullChg, pullClk, _, pullMed,
      due, reports, tcpNot, udpNot, udpEmp, pullSt⟩ :=
      routeLifecycle_staged_outer_pull_phase laws hInvPred tcpRows udpRows rxReach rxRows rxReady
        rxPred (fun d => by rw [rxCtx, preCtx]; exact mtu0 d) rxSt copyValid pulled
    have keptMed := pullMed.trans (rxMed.trans preMed)
    refine ⟨frames, control', final, dev0 ▸ trace, flag, pullReach,
      ⟨⟨keptRows, pullReady.socketsReady⟩, ⟨by rw [pullClk, rxClk, preClk]; exact inv0.lastNowLeMax,
        by rw [pullNow, rxNow, preNow, pullClk, rxClk, preClk]; exact inv0.clockMicros, due⟩,
        ⟨fun ip => keptMed.trans (mIp ip), fun eth => keptMed.trans (mEth eth)⟩,
        pullNow.trans (rxNow.trans (preNow.trans nEq)), pullChg.trans (rxChg.trans (preChg.trans cEq)),
        ⟨tcpNot.trans rxTcp, udpNot.trans rxUdp⟩, reports, udpEmp, ⟨netP, trP⟩⟩,
      pullReady, pullPred, pullSt⟩
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨bootstrap, _, run⟩ := Library.bind_ok_inv run
    cases bootstrap with
    | true =>
      obtain ⟨⟨_, _⟩, initBoot, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _, _⟩, initPull, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, refBoot, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, setAcq, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _, _, _⟩, received, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, clrAcq, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _, _⟩, finPull, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, medRead, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      obtain ⟨_, r1, rel1, uRdy1, _, t1, u1, c1, st1⟩ :=
        routeLifecycle_staged_outer_prepare_bootstrap laws tcpRows udpRows reached cfgRows
          cfgReady hSock1 cfgMtu cfgSt initBoot
      obtain ⟨_, r2, rel2, ready2, pred2, pNow, pCtx, pChg, pClk, _, _, _, _, t2, u2, _, st2⟩ :=
        routeLifecycle_staged_outer_pull_phase laws hInvPred tcpRows udpRows r1 rel1
          { cfgReady with socketsReady := uRdy1 } (hInvPred hSock1 c1) cfgMtu st1 copyValid initPull
      obtain ⟨_, r3, rel3, uRdy3, _, t3, u3, c3, st3⟩ :=
        routeLifecycle_staged_outer_prepare_bootstrap laws tcpRows udpRows r2 rel2 ready2 pred2
          (fun d => by rw [pCtx]; exact cfgMtu d) st2 refBoot
      have acqStep : ∀ {s0 : iface.InterfaceOf R MB} {ss0 : Socks} {ctrl : Control} {j0 : Layers}
          {act : Bool} {nxt : Stack R MB},
          PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial j0 →
          RelatedByRows TcpRows s0 ss0 ctrl j0 →
          AdmittedNativePollReady udp s0 ss0 →
          AdmittedStagedOuter bundle laws.linkLaws s0.stack j0 →
          Stack.set_acquiring4 s0.stack act = ok nxt →
          ∃ fin, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial fin ∧
            RelatedByRows TcpRows { s0 with stack := nxt } ss0 ctrl fin ∧
            AdmittedNativePollReady udp { s0 with stack := nxt } ss0 ∧
            nxt.last_now = s0.stack.last_now ∧ AdmittedStagedOuter bundle laws.linkLaws nxt fin := by
        intro s0 ss0 ctrl j0 act nxt pr rl rdy st0 ranA
        obtain ⟨fin, rch, rws, upEq⟩ := set_acquiring4_reaches_in_addressed_config_by_rows pr rl ranA
        obtain ⟨nat, _⟩ := set_acquiring4_related s0 ss0 act (control := ctrl) (joined := joinedView s0 ss0 ctrl) rfl
        have clk : nxt.last_now = s0.stack.last_now := by cases Library.ok_inj (ranA.symm.trans nat); rfl
        have finEq : fin = { j0 with lower := { j0.lower with upper := nxt.ip } } := by
          have sr : fin.upper.first.rows = j0.upper.first.rows := by rw [upEq]
          rw [rws.2, rl.2]; cases Library.ok_inj (ranA.symm.trans nat); simp [joinedView, withTcpRows, sr]
        have stA := routeLifecycle_staged_outer_set_acquiring4 laws (by rw [rl.2]; rfl) (by rw [rl.2]; rfl)
          rdy.lowerReady.linkClock ranA st0
        rw [← finEq] at stA
        have srcs : StackUdpSourcesValid nxt := by
          cases Library.ok_inj (ranA.symm.trans nat); exact rdy.udpSources.of_cache_eq rfl rfl
        exact ⟨fin, rch, rws, ⟨rdy.socketsReady, (set_acquiring4_keeps_ready ranA rdy.lowerReady).1,
          clk.symm ▸ rdy.lastNowLeMax, srcs⟩, clk, stA⟩
      obtain ⟨_, r4, rel4, ready4, acqClock, st4⟩ :=
        acqStep r3 rel3 { ready2 with socketsReady := uRdy3 } st3 setAcq
      have pred5 : socketPred _ :=
        hInvPred (hInvPred pred2 c3) (receive_frames_keeps_udp_count entries (fun imp => by cases imp) received)
      obtain ⟨frames, control', _, trace, flag, r5, rel5, rxTcp, rxUdp, netP, trP,
        rxNow, rxCtx, rxChg, rxClk, _, _, ready5, st5⟩ :=
        emptyRoutes_staged_outer_receive_frames laws.linkLaws tcpRows tcpArrival udpRows entries r4
          (fun imp => by cases imp) rel4 ⟨t3.trans (t2.trans (t1.trans quiet1.1)),
            u3.trans (u2.trans (u1.trans quiet1.2))⟩ ready4 st4 received
      obtain ⟨_, r6, rel6, ready6, clearClock, st6⟩ := acqStep r5 rel5 ready5 st5 clrAcq
      obtain ⟨final, r7, rel7, ready7, pred7, finNow, _, finChg, finClk, _, _, finDue, reports, tNot, uNot, _, st7⟩ :=
        routeLifecycle_staged_outer_pull_phase laws hInvPred tcpRows udpRows r6 rel6 ready6 pred5
          (fun d => by rw [rxCtx, pCtx]; exact cfgMtu d) st6 copyValid finPull
      refine ⟨frames, control', final, trace, flag, r7,
        ⟨⟨rel7, ready7.socketsReady⟩, ⟨by rw [finClk, clearClock, rxClk, acqClock, pClk]; exact cfgInv.lastNowLeMax,
          by rw [finNow, rxNow, pNow, finClk, clearClock, rxClk, acqClock, pClk]; exact cfgInv.clockMicros, finDue⟩,
          is_ip_medium_spec medRead, finNow.trans (rxNow.trans (pNow.trans cfgNow)),
          finChg.trans (rxChg.trans (pChg.trans cfgChanged)),
          ⟨tNot.trans rxTcp, uNot.trans rxUdp⟩, reports, (fun imp => by cases imp), ⟨netP, trP⟩⟩,
        ready7, pred7, st7⟩
    | false =>
      obtain ⟨synced, sync, run⟩ := Library.bind_ok_inv run
      obtain ⟨syncJ, syncReach, syncRows, syncSt⟩ :=
        routeLifecycle_staged_outer_sync_sockets_slow laws tcpRows reached cfgRows
          cfgReady hSock1 cfgMtu cfgSt sync
      obtain ⟨syncReady, count, _, _, udpNot, tcpNot, _, _⟩ := sync_socket_fields udpRows cfgReady.socketsReady sync
      have hSyncReady : PrefixUdp.socketReady udp synced := by
        unfold PrefixUdp.socketReady; rw [count]; exact syncReady
      exact runOrd (st0 := { start with ifaceState := cfg, sockets := synced }) syncReach syncRows
        { cfgReady with socketsReady := hSyncReady } (hInvPred hSock1 count)
        cfgMedIp cfgMedEth cfgNow cfgChanged cfgInv
        ⟨tcpNot.trans quiet1.1, udpNot.trans quiet1.2⟩ cfgMtu syncSt rfl run
  · exact runOrd (st0 := { start with ifaceState := cfg, sockets := ss1 }) reached cfgRows cfgReady hSock1
      cfgMedIp cfgMedEth cfgNow cfgChanged cfgInv quiet1 cfgMtu cfgSt rfl run

/-- Route-capable `InterfaceOf.configure` step (accepted with arbitrary nonempty
or empty routes and IPv6 addresses, or refused `false`): preserves
`PollLiveStateByRows` over `AdmittedRouteLifecycleStagedLive`,
`InstalledContextRoutes`, and returns the exact `PublicRouteStepObservation`. -/
theorem routeLifecycle_iface_configure_step
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    {before after : State} {control : Control}
    {addressing : iface.Addressing} {applied : Bool}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws socketPred)
      initial before.ifaceState before.sockets control joined)
    (hInstBefore : InstalledContextRoutes before.ifaceState)
    (hNotChanged : before.ifaceState.changed = false)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (applied, after.ifaceState))
    (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets) :
    ∃ final,
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws socketPred)
        initial after.ifaceState after.sockets control final ∧
      InstalledContextRoutes after.ifaceState ∧
      after.ifaceState.changed = false ∧
      PublicRouteStepObservation driver tcp udp before (.configure addressing applied) after := by
  cases applied with
  | false =>
    obtain ⟨hObs, hStateEq⟩ := publicRouteStepObservation_of_configure_false (driver := driver)
      (tcp := tcp) (udp := udp) ran devEq sockEq
    subst hStateEq
    exact ⟨joined, stateInv, hInstBefore, hNotChanged, hObs⟩
  | true =>
    have ipEq : joined.lower.upper = before.ifaceState.stack.ip := by rw [stateInv.related.2]; rfl
    obtain ⟨_, _, ipBeforeLive⟩ := emptyRoutes_staged_outer_ip_live stateInv.startLive.2.2.2 ipEq
    obtain ⟨hBounds, _, hOwed⟩ := laws.ipCommitReadback ipBeforeLive
    obtain ⟨hObs, hInstAfter⟩ := publicRouteStepObservation_of_configure_true (driver := driver)
      (tcp := tcp) (udp := udp) hBounds hOwed ran devEq sockEq
    have hCfg := ran
    unfold iface.InterfaceOf.configure at hCfg
    obtain ⟨⟨b, stack⟩, wrote, hCfg⟩ := Library.bind_ok_inv hCfg
    simp only [Std.uncurry_apply_pair] at hCfg
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hCfg; cases (Library.ok_pair_inj hCfg).1
    | true =>
      simp only [↓reduceIte] at hCfg
      have hIfaceEq : after.ifaceState =
          { before.ifaceState with
            cx := { before.ifaceState.cx with addressing }
            stack := stack
            changed := false } := (Library.ok_pair_inj hCfg).2.symm
      let sAddr : iface.InterfaceOf R MB :=
        { before.ifaceState with cx := { before.ifaceState.cx with addressing } }
      have hRelAddr : RelatedByRows TcpRows sAddr before.sockets control joined := stateInv.related
      have hReadyStack := stack_configure_keeps_ready wrote stateInv.startLive.1.lowerReady
      have hFields := (stack_configure_return_fields wrote).2 rfl
      obtain ⟨current, reached, rows, upperEq, _⟩ :=
        routes_applied_reaches_in_addressed_config_by_rows stateInv.prior hRelAddr wrote
      have linkEq : joined.lower.lower = before.ifaceState.stack.link := by rw [stateInv.related.2]; rfl
      have currentEq : current =
          { joined with lower := { joined.lower with lower := stack.link, upper := stack.ip } } := by
        have turn := (stack_configure_factor wrote).2.2.2.1
        have rowsEq : current.upper.first.rows = joined.upper.first.rows := by rw [upperEq]
        rw [rows.2, hRelAddr.2]; simp [joinedView, withTcpRows, turn, rowsEq, sAddr]
      have staged := routeLifecycle_staged_outer_stack_configure laws linkEq ipEq
        stateInv.startLive.1.lowerReady.linkClock wrote stateInv.startLive.2.2.2
      rw [← currentEq] at staged
      obtain ⟨_, _, ipLive⟩ := emptyRoutes_staged_outer_ip_live staged (by rw [currentEq])
      have sources := stateInv.startLive.1.udpSources.configure wrote (fun same copied => by
        rw [← same] at ipLive; exact copyValid ipLive copied)
      have maxBound : stack.last_now ≤ facade.MAX_INSTANT_MS :=
        hReadyStack.2.symm ▸ stateInv.ifaceInvariants.lastNowLeMax
      have clockMicros : fictionet_core.clock.micros_to_ms before.ifaceState.now.micros = ok stack.last_now := by
        rw [hReadyStack.2]; exact stateInv.ifaceInvariants.clockMicros
      have invAfter : PollIfaceInvariants { sAddr with stack := stack, changed := false } :=
        ⟨maxBound, clockMicros, hFields.2.2.1⟩
      have readyAfter : AdmittedNativePollReady udp { sAddr with stack := stack, changed := false } before.sockets :=
        ⟨stateInv.startLive.1.socketsReady, hReadyStack.1, maxBound, sources⟩
      have hLiveStruct : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
          (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws socketPred)
          initial { sAddr with stack := stack, changed := false } before.sockets control current :=
        PollLiveStateByRows.of_parts rows reached invAfter stateInv.quiet
          ⟨readyAfter, stateInv.startLive.2.1, stateInv.startLive.2.2.1, staged⟩
      have hLiveAfter : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
          (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws socketPred)
          initial after.ifaceState after.sockets control current := by
        rw [hIfaceEq, sockEq]; exact hLiveStruct
      exact ⟨current, hLiveAfter, hInstAfter, by rw [hIfaceEq], hObs⟩

end RouteLifecyclePrefix

#print axioms routeLifecycle_staged_outer_pull_phase
#print axioms routeLifecycle_prefix_advance_and_routes
#print axioms routeLifecycle_poll_before_egress_native
#print axioms routeLifecycle_iface_configure_step

end StackGlue.Poll
