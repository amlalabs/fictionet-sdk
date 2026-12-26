import StackProofs.Top.Glue.PollAdmittedClockNativeLive

/-! Stable admitted egress through native lower calls and UDP report drains. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (chainPrepare ifacePrepare ifaceEmit)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackHeadlineJoin (ipUpRouted)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
variable {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
variable {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "udpRowOps" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "Bundle" =>
  AdmittedClockJoinedBundle R MB tcp udp a₃ a₄
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial

/-- Stable egress carries the exact poll tick alongside rows, readiness, and
the admitted outer history. -/
abbrev AdmittedStableEgressPoint
    (bundle : AdmittedClockJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial) (tick : U64) (point : Point) : Prop :=
  RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets point.control point.joined ∧
  AdmittedNativePollReady udp point.concrete.ifaceState point.concrete.sockets ∧
  point.concrete.ifaceState.stack.last_now = tick ∧
  OuterChainInvAtIpCeiling bundle tick point.joined

/-- The native UDP report API extends admitted history without touching IP's
poll tick. The terminal empty read is recorded in the same way as other pulls. -/
theorem AdmittedClockJoinedBundle.udp_pull_run_keeps_outer_at
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp a₃
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {tick time : U64} {joined : Layers} {out : fictionet_layer_udp.Udp UM U P Rows Addr}
    (run : UdpPullRun Udp time joined.upper.second out)
    (outer : OuterChainInvAtIpCeiling bundle tick joined) :
    OuterChainInvAtIpCeiling bundle tick { joined with upper := { joined.upper with second := out } } := by
  have one {j : Layers} {after : fictionet_layer_udp.Udp UM U P Rows Addr} {report : _}
      (pulled : (udpLayerTakes Udp).pull j.upper.second time = ok (report, after))
      (history : OuterChainInvAtIpCeiling bundle tick j) :
      OuterChainInvAtIpCeiling bundle tick { j with upper := { j.upper with second := after } } := by
    have called : (pollUdpCallsApi udp a₃).call j time (.Second (.inr ())) =
        ok (.Second (.inr report), { j with upper := { j.upper with second := after } }) := by
      dsimp only [udpLayerTakes] at pulled
      simp [pollUdpCallsApi, chainApi, pairApi, pulled]
    exact bundle.chain_upper_call_keeps_outerChainInvAtIpCeiling
      (q := .Second (.inr ())) trivial called history
  generalize writeback : joined.upper.second = before at run
  induction run generalizing joined with
  | nil pulled =>
    cases writeback
    exact one pulled outer
  | single pulled =>
    cases writeback
    exact one pulled outer
  | @cons _ middle after _ pulled _ ih =>
    cases writeback
    exact ih (joined := { joined with upper := { joined.upper with second := middle } })
      (one pulled outer) rfl

/-- TCP's call for text that waits keeps the admitted history. -/
theorem AdmittedClockJoinedBundle.text_waits_keep_outer_at {bundle : Bundle} {tick time : U64} {joined : Layers}
    {out : fictionet_layer_tcp.Tcp TM B G C O}
    (outer : OuterChainInvAtIpCeiling bundle tick joined)
    (run : fictionet_layer_tcp.Tcp.held_text_waits Tcp joined.upper.first time = ok out) :
    OuterChainInvAtIpCeiling bundle tick { joined with upper := { joined.upper with first := out } } :=
  outer.imp fun _ inv => chain_pair_first_text_waits bundle.textWaits inv run

/-- TCP's timers keep the admitted history. -/
theorem AdmittedClockJoinedBundle.run_timers_keep_outer_at {bundle : Bundle} {tick time : U64} {joined : Layers}
    {out : fictionet_layer_tcp.Tcp TM B G C O}
    (outer : OuterChainInvAtIpCeiling bundle tick joined)
    (run : fictionet_layer_tcp.Tcp.run_timers Tcp joined.upper.first time = ok out) :
    OuterChainInvAtIpCeiling bundle tick { joined with upper := { joined.upper with first := out } } :=
  outer.imp fun _ inv => chain_pair_first_text_waits bundle.runTimers inv run

/-- Build stable egress history from the actual native lower and UDP drain
returns. The caller proves only the selected active transport turn. -/
theorem admitted_stable_egress_history_of_turn
    {phase : Option (State → Prop)}
    {deviceMtu : U32} {now : time.Instant} {tick : U64} {isIp udpEmpty tcpIdle : Bool} {initial : Layers}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful rowOps) (udpRows : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (exactGrant : ExactTxGrant driver now)
    (turn : ∀ {dev0 : D} {ready after : State} {due waits changed marked : Bool} {went : iface.Went},
      EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial
        (AdmittedStableEgressPoint bundle tick) dev0 ready →
      EgressEligibility tcp udp ready udpEmpty tcpIdle due waits →
      (due || waits) = true →
      iface.egress.InterfaceOf.turn isIp driver tcp udp ready.ifaceState now ready.dev ready.sockets
        (due, waits) changed = ok (went, after.ifaceState, after.dev, after.sockets, marked) →
      withArrivalEvidence phase ready
        (TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial
          (AdmittedStableEgressPoint bundle tick) dev0 went after))
    (setReady : ∀ (start : State), evidenceOk phase start →
      evidenceOk phase { start with sockets := { start.sockets with
        tcp := { start.sockets.tcp with now := start.ifaceState.stack.last_now } } } := by intros; trivial)
    (drainReady : ∀ (start : Point) {stack : Stack R MB} {dev : D} {before marked : Bool},
      AdmittedStableEgressPoint bundle tick start →
      LowerDrain driver now start.concrete.ifaceState.stack start.concrete.dev before stack dev true marked →
      evidenceOk phase { start.concrete with ifaceState := { start.concrete.ifaceState with stack }, dev } :=
        by intros; trivial)
    (roundReady : ∀ {start out : State} {changed marked : Bool}, evidenceOk phase start →
      egressRound isIp udpEmpty tcpIdle driver now tcp udp start changed = ok (.next out marked) →
      evidenceOk phase out := by intros; trivial) :
    EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle
      (openPollAddressedConfigApi tcp udp deviceMtu false) initial (AdmittedStableEgressPoint bundle tick) phase := by
  have liftScheduled {before after : Layers}
      (run : PollReach tcp udp (openPollApi tcp udp deviceMtu) before after) :
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) before after :=
    with_addressed_config_api run false
  have drain {point : Point} {out : sockets.udp.UdpSockets UM UE U P Rows Addr}
      (live : AdmittedStableEgressPoint bundle tick point)
      {handed : Bool} (pull : sockets.udp.UdpSockets.pull_all udp point.concrete.sockets.udp
        point.concrete.ifaceState.stack.last_now = ok (handed, out)) :
      let next : Point :=
        ⟨{ point.concrete with sockets := { point.concrete.sockets with udp := out } }, point.control,
          { point.joined with upper := { point.joined.upper with second := out.udp } }⟩
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) point.joined next.joined ∧
      AdmittedStableEgressPoint bundle tick next := by
    obtain ⟨reached, rows⟩ := egress_udp_pull_all_reaches_addressed
      (tcpApi := tcpHostApiWithSettleOn Tcp deviceMtu) live.1 pull
    obtain ⟨steps, _⟩ := udp_pull_all_to_run udp pull
    have udpEq := congrArg (fun joined : Layers => joined.upper.second) live.1.2
    change point.joined.upper.second = point.concrete.sockets.udp.udp at udpEq
    rw [← udpEq] at steps
    exact ⟨liftScheduled reached.withScheduleCalls, rows,
      { live.2.1 with socketsReady := live.2.1.socketsReady.pull_all_ready udpRows pull },
      live.2.2.1, bundle.udp_pull_run_keeps_outer_at steps live.2.2.2⟩
  refine {
    lowerStep := ?_
    lowerExpire := ?_
    setTcpNow := ?_
    udpPullAll := ?_
    textWaits := ?_
    runTimers := ?_
    udpPullAfterIdle := ?_
    quietRound := ?_
    turn := turn
    readyAfterSetTcpNow := setReady
    readyAfterLowerDrain := drainReady
    readyAfterRound := roundReady }
  · intro point answer stack dev live returned
    have outer : OuterChainInvAtIpCeiling bundle point.concrete.ifaceState.stack.last_now point.joined := by
      rw [live.2.2.1]; exact live.2.2.2
    obtain ⟨control, joined, output, replay, rows, nativeReady, history⟩ :=
      lower_step_replay_of_admitted_native_live live.2.1 outer live.1 sizeBound
        (deviceTransmitExact_of_exactTxGrant point.concrete.dev exactGrant) returned
    have clock := (lower_step_keeps_ready returned live.2.1.lowerReady).2
    exact ⟨control, joined, output, replay, rows, nativeReady, clock.trans live.2.2.1,
      live.2.2.1 ▸ history⟩
  · intro point ip live ended
    have native := live.2.1
    have clock := native.lowerReady.ip_call_clock native.lastNowLeMax
    have same := live.1.ip_eq
    exact ⟨_, _, lower_expire_history (addressed_transport_replays_expire _) live.1 clock ended,
      live.1.withIp ip,
      ⟨native.socketsReady, native.lowerReady.expire ended, native.lastNowLeMax,
        native.udpSources.of_cache_eq rfl rfl⟩, live.2.2.1,
      live.2.2.2.expire (congrArg callTime live.2.2.1).le (by rw [same]; exact clock) (by rw [same]; exact ended)⟩
  · intro _ live
    have native := live.2.1
    exact ⟨live.1, ⟨native.socketsReady, native.lowerReady, native.lastNowLeMax, native.udpSources⟩,
      live.2.2.1, live.2.2.2⟩
  · intro point out live _ pull
    obtain ⟨reach, next⟩ := drain live pull
    exact ⟨_, _, reach, next⟩
  · intro _ _ ⟨rows, native, clock, outer⟩ _ run
    obtain ⟨_, ran, related⟩ := text_waits_by_rows tcpRows rows run
    exact ⟨_, _, tcp_text_waits_reaches .start ran, related,
      ⟨native.socketsReady, native.lowerReady, native.lastNowLeMax, native.udpSources⟩, clock,
      bundle.text_waits_keep_outer_at outer ran⟩
  · intro _ _ ⟨rows, native, clock, outer⟩ _ run
    obtain ⟨_, ran, related⟩ := run_timers_by_rows tcpRows rows run
    exact ⟨_, _, tcp_run_timers_reaches .start ran, related,
      ⟨native.socketsReady, native.lowerReady, native.lastNowLeMax, native.udpSources⟩, clock,
      bundle.run_timers_keep_outer_at outer ran⟩
  · intro pre post out idle socketsEq preLive postLive _ pull
    have prePull := pull
    rw [socketsEq, idle.idle_keeps_last_now] at prePull
    obtain ⟨reach, drained⟩ := drain preLive prePull
    let upper : TransportPair TM UM B G C O U P Rows Addr := { pre.joined.upper with second := out.udp }
    let pre' : Point := ⟨{ pre.concrete with sockets := { pre.concrete.sockets with udp := out } },
      pre.control, { pre.joined with upper }⟩
    let post' : Point := ⟨{ post.concrete with sockets := { post.concrete.sockets with udp := out } },
      post.control, { post.joined with upper }⟩
    have idle' : LowerCall driver now Tcp Udp pre' .Nothing none post' := by
      simpa only [pre', post', socketsEq] using
        idle.idle_mapUpper { pre.concrete.sockets with udp := out } upper
    have upperEq : post.joined.upper = pre.joined.upper := by
      cases idle with
      | idle _ _ upper _ _ => exact upper
    have rows : RelatedByRows rowOps post'.concrete.ifaceState post'.concrete.sockets
        post'.control post'.joined := by
      unfold RelatedByRows
      dsimp only [post', upper]
      rw [← upperEq]
      exact ⟨postLive.1.1, congrArg (fun j : Layers =>
        (show Layers from { j with upper := { j.upper with second := out.udp } })) postLive.1.2⟩
    have preOuter : OuterChainInvAtIpCeiling bundle pre'.concrete.ifaceState.stack.last_now pre'.joined := by
      change OuterChainInvAtIpCeiling bundle pre.concrete.ifaceState.stack.last_now pre'.joined
      rw [preLive.2.2.1]
      exact drained.2.2.2
    have postOuter := LowerCall.keeps_admitted_outer_at (before := pre') (after := post')
      (Nat.lt_of_le_of_lt preLive.2.1.lastNowLeMax max_instant_lt_u64_max) preOuter idle'
    exact ⟨pre', post', reach, idle', rfl, rfl, by simp only [pre', post', socketsEq], drained,
      rows, { postLive.2.1 with socketsReady := postLive.2.1.socketsReady.pull_all_ready udpRows pull },
        postLive.2.2.1, preLive.2.2.1 ▸ postOuter⟩
  · exact fun cursor _ _ => egress_idle_cursor_exact_of_schedule liftScheduled cursor

#print axioms AdmittedClockJoinedBundle.udp_pull_run_keeps_outer_at
#print axioms AdmittedClockJoinedBundle.text_waits_keep_outer_at
#print axioms admitted_stable_egress_history_of_turn

end StackGlue.Poll
