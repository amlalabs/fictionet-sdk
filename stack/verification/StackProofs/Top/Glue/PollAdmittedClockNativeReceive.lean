import StackProofs.Top.Glue.PollAdmittedClockNativeSyncSteps
import StackProofs.Top.Glue.PollUdpSourceCacheIngress

/-! Native receive-loop replay through admitted histories at the actual poll clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open UdpLayerSim (Ab)
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackDriven.Prepare (networkTakes transportsTakes)
open LinkLayerState LinkLayerTop LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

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
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem admitted_ceiling_of_arrive_run
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {now : U64} {before after : Layers} {frames : List (Slice U8)}
    (cap : now.val < U64.max)
    (outer : OuterChainInvAtIpCeiling bundle now before)
    (run : JoinArriveRun Tcp Udp now before frames after) :
    OuterChainInvAtIpCeiling bundle now after := by
  induction run with
  | nil => exact outer
  | @cons current middle _ frame _ answer step _ ih =>
    have nonHeld := iface_arrive_ne_held Tcp Udp step
    obtain ⟨_, chain⟩ := outer
    obtain ⟨a, s, ran, _, arrived⟩ :=
      (bundle.outerLawfulAt now cap).arrive now rfl { bytes := frame } trivial chain
    change StackGlue.ifaceArrive Tcp Udp R MB current now { bytes := frame } = ok (a, s) at ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans step)
    rcases arrived with ⟨_, kept, _⟩ | ⟨_, kept⟩
    · exact ih ⟨_, kept nonHeld⟩
    · exact ih ⟨_, kept⟩

/-- Replay the exact native receive loop, preserving readiness and reaching ordinary
admitted history on the first frame of a nonempty device trace. -/
theorem admitted_staged_outer_receive_frames
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {isIp acquiring : Bool} {tick : time.Instant}
    {s next : iface.InterfaceOf R MB} {before after : Socks} {d d' : D}
    {received : Bool} {control : Control}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    (tcpRows : RowsLawful TcpRows) (tcpArrival : TcpArrivalRows tcp)
    (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (medium : acquiring = false → (isIp = true → s.stack.link.medium = .Ip) ∧
      (isIp = false → s.stack.link.medium = .Ethernet))
    (related : RelatedByRows TcpRows s before control joined)
    (quiet : before.tcp.host.too_big = none ∧ before.udp.udp.too_big = none)
    (ready : AdmittedNativePollReady udp s before)
    (st : AdmittedStagedOuter bundle laws.linkLaws s.stack joined)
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
      next.stack.link.medium = s.stack.link.medium ∧ AdmittedNativePollReady udp next after ∧
      AdmittedStagedOuter bundle laws.linkLaws next.stack final := by
  have lowerReady := (receive_frames_keeps_ready isIp acquiring driver tcp udp run ready.lowerReady).1
  obtain ⟨primary, addresses⟩ := receive_frames_keeps_udp_source_fields isIp acquiring driver tcp udp run
  have native := (receive_frames_loop_iff isIp acquiring driver tcp udp tick s d before false _).mp run
  obtain ⟨frames, control', final, trace, flag, joinedRun, kept, quietTcp, quietUdp,
    networkPending, transportPending, nowEq, contextEq, changedEq, clockEq, turnEq,
    mediumAfter, readyAfter, _⟩ :=
    receive_loop_joined_by_rows tcpRows tcpArrival udpRows entries native medium related quiet
      ready.socketsReady ready.lowerReady.linkDue
  have hReach := join_arrive_run_reaches tcp udp prior joinedRun
  have maxAfter : next.stack.last_now ≤ facade.MAX_INSTANT_MS := clockEq.symm ▸ ready.lastNowLeMax
  have nativeAfter : AdmittedNativePollReady udp next after :=
    ⟨readyAfter, lowerReady, maxAfter, ready.udpSources.of_cache_eq primary addresses⟩
  have cap := Nat.lt_of_le_of_lt ready.lastNowLeMax max_instant_lt_u64_max
  have ipClock : joined.lower.upper.host.now.val ≤ s.stack.last_now.val := by
    rw [related.2]
    exact ready.lowerReady.ipClock
  have hSt' : AdmittedStagedOuter bundle laws.linkLaws next.stack final := by
    cases joinedRun with
    | nil =>
      have hClkEq : next.stack.last_now = s.stack.last_now := clockEq
      rcases st with hOut | ⟨t₀, ht₀, hClk⟩
      · exact Or.inl hOut
      · exact Or.inr ⟨t₀, by rw [hClkEq]; exact ht₀, hClk⟩
    | @cons _ j₁ _ frame rest answer step tail =>
      left
      rcases st with hOut | ⟨t₀, ht₀, hClk⟩
      · have ceiling := OuterChainInvAtIpCeiling.of_outer_of_cap hOut ipClock cap
        exact (admitted_ceiling_of_arrive_run cap ceiling (.cons step tail)).to_outer
      · have hOuterT := AdmittedOuterChainInvAtLinkStage.at_target hClk
        obtain ⟨_, _, _, ⟨_, ⟨_, _, ⟨_, hL⟩, _, _, _⟩, _⟩, _, _⟩ := hClk
        have hCallEq : Machines.callNow s.stack.last_now = s.stack.last_now :=
          (callNow_eq_of_le_max_instant_ms ready.lastNowLeMax).2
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
        have ceiling := OuterChainInvAtIpCeiling.of_outer_of_cap hOuterT ipClock cap
        exact (admitted_ceiling_of_arrive_run cap ceiling (.cons stepT tail)).to_outer
  exact ⟨frames, control', final, trace, by simpa only [Bool.false_or] using flag,
    hReach, kept, quietTcp, quietUdp, networkPending, transportPending,
    nowEq, contextEq, changedEq, clockEq, turnEq, mediumAfter, nativeAfter, hSt'⟩

#print axioms admitted_staged_outer_receive_frames

end StackGlue.Poll
