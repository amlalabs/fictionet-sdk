import StackProofs.Top.Glue.PollAdmittedClockNativeTransportPull
import StackProofs.Top.Glue.PollEntryFailedV6
import StackProofs.Top.Glue.PollEntryMedium

/-! Native Link-up maintenance replay at the exact poll tick. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open UdpLayerSim (Ab)
open StackHeadlineJoin (ipUpRouted ipUpRouted_total)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackDriven.Prepare (ipTakes networkTakes transportsTakes linkTold ipLearns)
open LinkLayerState LinkLayerTop LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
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
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem udp_error_drain_reaches_at {deviceMtu : U32}
    {joined : Layers} {tick : U64} {next : fictionet_layer_udp.Udp UM U P Rows Addr}
    (drain : UdpSendErrorDrain Udp tick joined.upper.second next) :
    PollReachAt tcp udp (openPollApi tcp udp deviceMtu) (· = tick)
      joined { joined with upper := { joined.upper with second := next } } := by
  generalize origin : joined.upper.second = start at drain
  induction drain generalizing joined with
  | done _ => cases origin; exact .start
  | @step _ mid _ _ _ _ pulled _ ih =>
    cases origin
    obtain ⟨report, read⟩ := pull_once_to_pull Udp pulled
    let middle : Layers := { joined with upper := { joined.upper with second := mid } }
    have called : (openPollApi tcp udp deviceMtu).call joined tick (.inl (.Second (.inr ()))) =
        ok (.inl (.Second (.inr report)), middle) := by
      dsimp only [udpLayerTakes] at read
      simp [openPollApi, pollUdpCallsApi, chainScheduleApi, chainApi, pairApi, middle, read]
    have reached : PollReachAt tcp udp (openPollApi tcp udp deviceMtu) (· = tick) joined middle :=
      .step .start rfl (.call (q := .inl (.Second (.inr ()))) trivial called)
    exact reached.append (ih (joined := middle) rfl)

private theorem failed_v6_report_replays_at {initial : Layers} {deviceMtu : U32}
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) :
    FailedV6ReportReplay tcp udp
      (fun tick => PollReachAt tcp udp (openPollApi tcp udp deviceMtu) (· = tick) initial) := by
  intro l0 l1 i0 i1 i2 s middle after control turn now hop rec
    _ _ _ prior pull delivered read _ _ _ callback resume
  let before : Layers := ⟨⟨l0, i0, control.networkPending⟩,
    socketPair s turn control.holder, control.transportPending⟩
  let lower : Network R MB := ⟨l1, i2, control.networkPending⟩
  have netPull : (networkTakes R MB).pull before.lower now =
      ok (.Taken, ⟨l1, i1, control.networkPending⟩) :=
    chain_pull_up_done (ipTakes R MB) (ipTakes R MB).LayerInst linkTakes linkTold
      (ipLearns R MB) pull (deliver_link_up_notice_true_to_arrive delivered) rfl
  have netRead : (networkTakes R MB).LayerInst.take_failed_v6
      ⟨l1, i1, control.networkPending⟩ = ok (some hop, lower) :=
    chain_take_failed_v6 (ipTakes R MB) (ipTakes R MB).LayerInst linkTakes linkTold
      (ipLearns R MB) read
  obtain ⟨udpAfter, failed, steps⟩ :=
    socket_failed_v6_drain tcp udp entries turn control.holder callback
  let pair : TransportPair TM UM B G C O U P Rows Addr :=
    { socketPair middle turn control.holder with second := udpAfter }
  have notified : PollReachAt tcp udp (openPollApi tcp udp deviceMtu) (· = now) initial
      ⟨lower, pair, control.transportPending⟩ :=
    .step (show PollReachAt tcp udp (openPollApi tcp udp deviceMtu) (· = now) initial before from prior)
      rfl (.call (q := .inr (.failedPull now)) (x := .inr true)
        ⟨_, hop, _, netPull, netRead⟩ (chainScheduleApi.call_failed_pull netPull netRead failed))
  have reports := udp_error_drain_reaches_at (tcp := tcp) (udp := udp) (deviceMtu := deviceMtu)
    (joined := ⟨lower, pair, control.transportPending⟩) steps
  have drained := notified.append reports
  have unblocked := (pair_unblocked_socket_eq tcp udp turn control.holder resume).1
  exact .step drained rfl (.call (q := .inr .unblock) (x := .inr true) trivial
    (chainScheduleApi.call_unblock unblocked))

private theorem idle_link_pull_reaches_at {initial joined : Layers} {deviceMtu : U32}
    {tick : U64} {next : StackDriven.LinkState}
    (prior : PollReachAt tcp udp (openPollApi tcp udp deviceMtu) (· = tick) initial joined)
    (pull : StackEffect.linkPull joined.lower.lower tick = ok (.Nothing, next)) :
    PollReachAt tcp udp (openPollApi tcp udp deviceMtu) (· = tick) initial
      { joined with lower := { joined.lower with lower := next } } := by
  have lower : (networkTakes R MB).pull joined.lower tick =
      ok (.Nothing, { joined.lower with lower := next }) := by
    rcases joined with ⟨⟨link, ip, pending⟩, upper, outer⟩
    exact network_pull_nothing_of_link_pull (ip := ip) (inner := pending) pull
  exact .step prior rfl (.call (q := .inr (.pull tick)) (x := .inr true)
    ⟨_, lower⟩ (chainScheduleApi.call_idle_pull lower))

/-- Include every scheduled pull and callback, including the final idle read, in
the exact native drain replay at the input stack's clock. -/
theorem drain_link_up_reaches_at_current_time
    {initial : Layers} {deviceMtu : U32}
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s : iface.InterfaceOf R MB} {next : Stack R MB} {before after : Socks} {control : Control}
    (prior : PollReachAt tcp udp (openPollApi tcp udp deviceMtu) (· = s.stack.last_now) initial
      (joinedView s before control))
    (ran : Stack.drain_link_up (socketUpper tcp udp) s.stack before = ok (next, after)) :
    PollReachAt tcp udp (openPollApi tcp udp deviceMtu) (· = s.stack.last_now) initial
        (joinedView { s with stack := next } after control) ∧
      next.last_now = s.stack.last_now ∧ next.turn = s.stack.turn ∧
      next.link_due.val = min next.link.due.val next.link.arp_due.val ∧
      after.tcp.host.too_big = before.tcp.host.too_big ∧
      after.udp.udp.too_big = before.udp.udp.too_big := by
  obtain ⟨_, drained, stopped, clock, turn, due, tcpNotice, udpNotice⟩ :=
    drain_link_up_replays tcp udp (control := control)
      (Inv := fun tick => PollReachAt tcp udp (openPollApi tcp udp deviceMtu) (· = tick) initial)
      (fun live read => .step live rfl (.pull read))
      prior ran (failed_v6_report_replays_at entries)
  exact ⟨idle_link_pull_reaches_at drained stopped, clock, turn, due, tcpNotice, udpNotice⟩

private theorem udp_error_reports_keep_ceiling
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {joined : Layers} {tick : U64} {next : fictionet_layer_udp.Udp UM U P Rows Addr}
    (drain : UdpSendErrorDrain Udp tick joined.upper.second next)
    (live : OuterChainInvAtIpCeiling bundle tick joined) :
    OuterChainInvAtIpCeiling bundle tick { joined with upper := { joined.upper with second := next } } := by
  generalize origin : joined.upper.second = start at drain
  induction drain generalizing joined with
  | done _ => cases origin; exact live
  | @step _ mid _ _ _ _ pulled _ ih =>
    cases origin
    obtain ⟨report, read⟩ := pull_once_to_pull Udp pulled
    have called : (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp)).call
        joined.upper.second tick (.inr ()) = ok (.inr report, mid) := by
      dsimp only [udpLayerTakes] at read
      simp [read]
    have advance : ∀ {h : List UdpPullHistoryItem},
        (∃ log, Rel₄ joined.upper.second log h) →
        ∃ log, Rel₄ mid log (h ++ [.above (.call (.inr ())), .up (.answer (.inr report))]) := by
      rintro h ⟨_, component⟩
      obtain ⟨_, _, _, native, reached, _, _⟩ := bundle.m₄.call tick (.inr ()) trivial component
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (called.symm.trans native)
      exact ⟨_, reached⟩
    obtain ⟨_, chain⟩ := live
    exact ih (joined := { joined with upper := { joined.upper with second := mid } })
      (chainInv_upper_second_call chain advance) rfl

private theorem failed_v6_reports_keep_ceiling
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) :
    FailedV6ReportReplay tcp udp
      (fun tick state => tick.val < U64.max ∧ OuterChainInvAtIpCeiling bundle tick state) := by
  intro l0 l1 i0 i1 i2 s middle after control turn now hop rec
    _ _ _ ⟨cap, live⟩ pull delivered read _ _ _ callback resume
  let before : Layers := ⟨⟨l0, i0, control.networkPending⟩,
    socketPair s turn control.holder, control.transportPending⟩
  let lower : Network R MB := ⟨l1, i2, control.networkPending⟩
  have netPull : (networkTakes R MB).pull before.lower now =
      ok (.Taken, ⟨l1, i1, control.networkPending⟩) :=
    chain_pull_up_done (ipTakes R MB) (ipTakes R MB).LayerInst linkTakes linkTold
      (ipLearns R MB) pull (deliver_link_up_notice_true_to_arrive delivered) rfl
  have netRead : (networkTakes R MB).LayerInst.take_failed_v6
      ⟨l1, i1, control.networkPending⟩ = ok (some hop, lower) :=
    chain_take_failed_v6 (ipTakes R MB) (ipTakes R MB).LayerInst linkTakes linkTold
      (ipLearns R MB) read
  obtain ⟨udpAfter, failed, steps⟩ :=
    socket_failed_v6_drain tcp udp entries turn control.holder callback
  let pair : TransportPair TM UM B G C O U P Rows Addr :=
    { socketPair middle turn control.holder with second := udpAfter }
  obtain ⟨history, chain⟩ := live
  obtain ⟨actual, actualRun, notified⟩ := chain_failed_pull_at
    ((bundle.networkLawfulAtWithoutHeader now cap).unlessoned (ci := ipLessonCall) (ai := ipLessonAnswer))
    ((bundle.outerResAt now).unlessoned ipLessonCall ipLessonAnswer) rfl chain netPull netRead
  have notifiedLive : OuterChainInvAtIpCeiling bundle now
      ⟨lower, pair, control.transportPending⟩ := by
    have same := Library.ok_inj (actualRun.symm.trans failed)
    refine ⟨history, ?_⟩
    change actual = pair at same
    rw [← same]
    exact notified
  have drained := udp_error_reports_keep_ceiling (joined := ⟨lower, pair, control.transportPending⟩)
    steps notifiedLive
  have unblocked := (pair_unblocked_socket_eq tcp udp turn control.holder resume).1
  obtain ⟨_, h₁, h₂, net, transport, frame⟩ := drained
  have laws := pair_lawful (num := ipUpRouted) bundle.m₃.lawful bundle.m₄.lawful
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  obtain ⟨_, ran, reached⟩ := laws.unblocked transport
  obtain rfl := Library.ok_inj (ran.symm.trans unblocked)
  exact ⟨cap, _, h₁, h₂, net, reached, frame⟩

/-- Replay the native Link-up drain on the clock ceiling. Its final Link read
and each queued resolution report preserve the actual joined history. -/
theorem drain_link_up_keeps_ceiling
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s : iface.InterfaceOf R MB} {next : Stack R MB} {before after : Socks} {control : Control}
    (cap : s.stack.last_now.val < U64.max)
    (live : OuterChainInvAtIpCeiling bundle s.stack.last_now (joinedView s before control))
    (ran : Stack.drain_link_up (socketUpper tcp udp) s.stack before = ok (next, after)) :
    OuterChainInvAtIpCeiling bundle s.stack.last_now
      (joinedView { s with stack := next } after control) := by
  obtain ⟨_, ⟨_, _, chain⟩, stopped, _, _, _⟩ :=
    drain_link_up_replays tcp udp (control := control)
      (Inv := fun tick state => tick.val < U64.max ∧ OuterChainInvAtIpCeiling bundle tick state)
      (fun live read => ⟨live.1, bundle.outerPullAtCeiling _ live.1 live.2 read⟩)
      ⟨cap, live⟩ ran (failed_v6_reports_keep_ceiling entries)
  have native := network_pull_nothing_of_link_pull (ip := next.ip)
    (inner := control.networkPending) stopped
  exact ⟨_, chain_lower_pull_none_at
    ((bundle.networkLawfulAtWithoutHeader s.stack.last_now cap).unlessoned
      (ci := ipLessonCall) (ai := ipLessonAnswer)) rfl chain native⟩

/-- Replay native Link-up maintenance under admitted history, retaining staging
on the unchanged idle branch and recovering it at the first bridged pull. -/
theorem admitted_staged_outer_drain_link_up
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s : iface.InterfaceOf R MB} {next : Stack R MB} {before after : Socks} {control : Control}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s before control joined)
    (ready : AdmittedNativePollReady udp s before)
    (live : AdmittedStagedOuter bundle linkLaws s.stack joined)
    (ran : Stack.drain_link_up (socketUpper tcp udp) s.stack before = ok (next, after)) :
    ∃ final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows { s with stack := next } after control final ∧
      AdmittedNativePollReady udp { s with stack := next } after ∧
      next.last_now = s.stack.last_now ∧ next.turn = s.stack.turn ∧
      next.link.medium = s.stack.link.medium ∧
      after.tcp.host.too_big = before.tcp.host.too_big ∧
      after.udp.udp.too_big = before.udp.udp.too_big ∧
      AdmittedStagedOuter bundle linkLaws next final := by
  obtain ⟨written, native, kept⟩ := drain_link_up_rows tcpRows related.1 ran
  have initialView : joined = joinedView s (socketWithRows before joined.upper.first.rows) control := related.2
  let final := joinedView { s with stack := next } (socketWithRows after written) control
  have entryReach : PollReachAt tcp udp (openPollApi tcp udp deviceMtu) (· = s.stack.last_now)
      joined (joinedView s (socketWithRows before joined.upper.first.rows) control) := by
    rw [← initialView]
    exact .start
  obtain ⟨fixed, clock, turn, _, tcpNotice, udpNotice⟩ :=
    drain_link_up_reaches_at_current_time entries entryReach native
  have reachable : PollReach tcp udp (openPollApi tcp udp deviceMtu) joined final :=
    (reachAt_weaken_sized (fun request _ _ => by cases request <;> trivial) fixed).toReach
  have ipClock : joined.lower.upper.host.now.val ≤ s.stack.last_now.val := by
    rw [related.2]
    exact ready.lowerReady.ipClock
  have cap := Nat.lt_of_le_of_lt ready.lastNowLeMax max_instant_lt_u64_max
  have history : AdmittedStagedOuter bundle linkLaws next final := by
    rcases live with stable | ⟨target, bounded, staged⟩
    · left
      have ceiling := OuterChainInvAtIpCeiling.of_outer_of_cap stable ipClock cap
      rw [initialView] at ceiling
      exact (drain_link_up_keeps_ceiling entries cap ceiling native).to_outer
    · have stagedKept := staged
      have targetLive := AdmittedOuterChainInvAtLinkStage.at_target staged
      obtain ⟨_, _, _, ⟨_, ⟨_, _, ⟨_, linkStage⟩, _, _, _⟩, _⟩, _, _⟩ := staged
      have linkEq : joined.lower.lower = s.stack.link := by rw [related.2]; rfl
      rw [linkEq] at linkStage
      have reached : target.val ≤ (Machines.callNow s.stack.last_now).val := by
        rw [(callNow_eq_of_le_max_instant_ms ready.lastNowLeMax).2]
        exact bounded
      rcases linkLaws.pull_bridge linkStage reached with idle | advances
      · obtain ⟨linkSame, ipSame, turnSame, socketsSame⟩ := drain_link_up_idle_keeps_layers idle native
        have finalEq : final = joined := by
          dsimp only [final]
          rw [initialView, ← socketsSame]
          simp only [joinedView, linkSame, ipSame, turnSame]
        rw [finalEq]
        exact Or.inr ⟨target, clock.symm ▸ bounded, stagedKept⟩
      · left
        let shifted : iface.InterfaceOf R MB :=
          { s with stack := { s.stack with link := linkLaws.atTarget s.stack.link target } }
        have nativeAtTarget : Stack.drain_link_up (socketUpper tcp udp) shifted.stack
            (socketWithRows before joined.upper.first.rows) = ok (next, socketWithRows after written) :=
          drain_link_up_of_first_pull_eq advances native
        have same : joinedWithLinkStage linkLaws joined target =
            joinedView shifted (socketWithRows before joined.upper.first.rows) control := by
          rw [related.2]; rfl
        have ceiling := OuterChainInvAtIpCeiling.of_outer_of_cap targetLive ipClock cap
        rw [same] at ceiling
        exact (drain_link_up_keeps_ceiling (s := shifted) entries cap ceiling nativeAtTarget).to_outer
  obtain ⟨sources, addresses⟩ := drain_link_up_keeps_udp_source_fields (socketUpper tcp udp) ran
  have nextReady : AdmittedNativePollReady udp { s with stack := next } after :=
    ⟨PrefixUdp.drain_link_ready udpRows entries ready.socketsReady ran,
      (drain_link_up_keeps_ready (socketUpper tcp udp) ran ready.lowerReady).1,
      clock.symm ▸ ready.lastNowLeMax, ready.udpSources.of_cache_eq sources addresses⟩
  exact ⟨final, prior.append (with_addressed_config_api reachable allowTcp), ⟨kept, rfl⟩,
    nextReady, clock, turn, drain_link_up_keeps_medium ran, tcpNotice, udpNotice, history⟩

#print axioms drain_link_up_reaches_at_current_time
#print axioms admitted_staged_outer_drain_link_up

end StackGlue.Poll
