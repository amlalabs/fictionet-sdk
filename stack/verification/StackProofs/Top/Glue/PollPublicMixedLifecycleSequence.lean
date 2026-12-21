import StackProofs.Top.Glue.PollPublicMixedLifecycleTrace

/-! # Inductive sequence and final-poll preservation for mixed TCP + UDP traces

Proves that `PublicMixedLifecycleSequence` preserves
`AdmittedEmptySixFitStagedLive`, `EmptySixFitContext`, `UdpSocketTableInv`,
`RelatedByRows`, and `PollReach`, and wires the final `InterfaceOf.poll` with
the same step-local `MixedPollSyncAdmission` witness for both native-TX and
exact-TX drivers. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ### Inductive sequence and final-poll preservation over `UdpSocketTableInv` -/

section MixedLifecycleSequenceInduction

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ : Type}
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
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem mixed_staged_outer_tcp_live
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃
      (udpConfiguredForm facts c) UdpLayerTop.udpPullReading Udp.maxLength
      (UdpConfiguredStableRel UdpMem c facts n) al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {stack : Stack R MB} {j : Layers}
    (st : AdmittedStagedOuter bundle linkLaws stack j) :
    ∃ g₃ h₃, Rel₃ j.upper.first g₃ h₃ := by
  rcases st with outer | ⟨_, _, staged⟩
  · obtain ⟨_, _, _, _, ⟨_, _, ⟨g₃, liveTcp⟩, _, _⟩, _⟩ := outer; exact ⟨g₃, _, liveTcp⟩
  · obtain ⟨_, _, _, _, ⟨_, _, ⟨g₃, liveTcp⟩, _, _⟩, _⟩ := staged; exact ⟨g₃, _, liveTcp⟩

private theorem mixed_iface_configure_step
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃
      (udpConfiguredForm facts c) UdpLayerTop.udpPullReading Udp.maxLength
      (UdpConfiguredStableRel UdpMem c facts n) al₄ ev₄ bundleInitial}
    (lawsNoSync : EmptySixFitBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃
      (UdpConfiguredStableRel UdpMem c facts n) (fun _ => False))
    {s after : iface.InterfaceOf R MB} {ss : Socks} {control : Control}
    {addressing : iface.Addressing} {applied : Bool}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedEmptySixFitStagedLive bundle lawsNoSync.linkLaws socketPred) initial s ss control joined)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ipMtuEq : ∀ {ip log h}, Rel₂ ip log h → ip.host.config.mtu.val = s.cx.device_ip_mtu.val)
    (hFitAddr : applied = true → EmptySixFitAddressing s.cx.device_ip_mtu addressing)
    (ran : iface.InterfaceOf.configure s addressing = ok (applied, after)) :
    ∃ final,
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedEmptySixFitStagedLive bundle lawsNoSync.linkLaws socketPred) initial after ss control final ∧
      EmptySixFitContext after.cx := by
  cases applied with
  | false =>
    have hEq := iface_configure_false_eq ran; subst hEq
    exact ⟨joined, stateInv, stateInv.startLive.2.2.1⟩
  | true =>
    unfold iface.InterfaceOf.configure at ran
    obtain ⟨⟨b, stack⟩, wrote, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at ran; cases (Library.ok_pair_inj ran).1
    | true =>
      simp only [↓reduceIte] at ran; cases (Library.ok_pair_inj ran).2
      let sAddr : iface.InterfaceOf R MB := { s with cx := { s.cx with addressing } }
      have hRelAddr : RelatedByRows TcpRows sAddr ss control joined := stateInv.related
      have hReadyStack := stack_configure_keeps_ready wrote stateInv.startLive.1.lowerReady
      have hFields := (stack_configure_return_fields wrote).2 rfl
      obtain ⟨current, reached, rows, upperEq, _⟩ :=
        routes_applied_reaches_in_addressed_config_by_rows stateInv.prior hRelAddr wrote
      have linkEq : joined.lower.lower = s.stack.link := by rw [stateInv.related.2]; rfl
      have ipEq : joined.lower.upper = s.stack.ip := by rw [stateInv.related.2]; rfl
      have currentEq : current =
          { joined with lower := { joined.lower with lower := stack.link, upper := stack.ip } } := by
        have turn := (stack_configure_factor wrote).2.2.2.1
        have rowsEq : current.upper.first.rows = joined.upper.first.rows := by rw [upperEq]
        rw [rows.2, hRelAddr.2]; simp [joinedView, withTcpRows, turn, rowsEq, sAddr]
      obtain ⟨_, _, ipBeforeLive⟩ := emptyRoutes_staged_outer_ip_live stateInv.startLive.2.2.2.2 ipEq
      have hMtuBefore := ipMtuEq ipBeforeLive
      have hAddr := hFitAddr rfl
      have staged := emptySixFit_staged_outer_stack_configure lawsNoSync linkEq ipEq
        stateInv.startLive.1.lowerReady.linkClock hAddr.1 hAddr.2.1
        (fun hne => by rw [hMtuBefore]; exact hAddr.2.2 hne) wrote stateInv.startLive.2.2.2.2
      rw [← currentEq] at staged
      obtain ⟨_, _, ipLive⟩ := emptyRoutes_staged_outer_ip_live staged (by rw [currentEq])
      have sources := stateInv.startLive.1.udpSources.configure wrote (fun same copied => by
        rw [← same] at ipLive; exact copyValid ipLive copied)
      have maxBound : stack.last_now ≤ facade.MAX_INSTANT_MS :=
        hReadyStack.2.symm ▸ stateInv.ifaceInvariants.lastNowLeMax
      have clockMicros : fictionet_core.clock.micros_to_ms s.now.micros = ok stack.last_now := by
        rw [hReadyStack.2]; exact stateInv.ifaceInvariants.clockMicros
      have invAfter : PollIfaceInvariants { sAddr with stack := stack, changed := false } :=
        ⟨maxBound, clockMicros, hFields.2.2.1⟩
      have readyAfter : AdmittedNativePollReady udp { sAddr with stack := stack, changed := false } ss :=
        ⟨stateInv.startLive.1.socketsReady, hReadyStack.1, maxBound, sources⟩
      exact ⟨current, PollLiveStateByRows.of_parts rows reached invAfter stateInv.quiet
        ⟨readyAfter, stateInv.startLive.2.1, hAddr, stateInv.startLive.2.2.2.1, staged⟩, hAddr⟩

private theorem tcp_lift_tableInv
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {bundleInitial initial joined : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃
      (udpConfiguredForm facts c) UdpLayerTop.udpPullReading Udp.maxLength
      (UdpConfiguredStableRel UdpMem c facts n) al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {control : Control}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedEmptySixFitStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial s ss control joined) :
    PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss control joined :=
  PollLiveStateByRows.of_parts live.related live.prior live.ifaceInvariants live.quiet
    ⟨live.startLive.1, live.startLive.2.1, live.startLive.2.2.1.1, live.startLive.2.2.2.2⟩

private theorem tcp_unlift_tableInv
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {bundleInitial initial joined : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃
      (udpConfiguredForm facts c) UdpLayerTop.udpPullReading Udp.maxLength
      (UdpConfiguredStableRel UdpMem c facts n) al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {control : Control}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss control joined)
    (hSix : EmptySixFitContext s.cx) (hTbl : UdpSocketTableInv udp ss.udp) :
    PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedEmptySixFitStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial s ss control joined :=
  PollLiveStateByRows.of_parts live.related live.prior live.ifaceInvariants live.quiet
    ⟨live.startLive.1, live.startLive.2.1, hSix, hTbl, live.startLive.2.2.2⟩

/-- Arbitrary interleaved `PublicMixedLifecycleSequence` starting from
`InterfaceOf.new` and `SocketSet.new` preserves `AdmittedEmptySixFitStagedLive`,
`EmptySixFitContext`, `UdpSocketTableInv`, `RelatedByRows`, and `PollReach`,
with ZERO global `RetainedSyncExclusionObligation`. -/
theorem admitted_mixed_lifecycle_sequence
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State} {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃
      (udpConfiguredForm facts c) UdpLayerTop.udpPullReading Udp.maxLength
      (UdpConfiguredStableRel UdpMem c facts n) al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (lawsNoSync : EmptySixFitBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃
      (UdpConfiguredStableRel UdpMem c facts n) (fun _ => False))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c facts)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ipMtuEq : ∀ {ip log h}, Rel₂ ip log h → ip.host.config.mtu.val = s.cx.device_ip_mtu.val)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (seq : PublicMixedLifecycleSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ out) :
    ∃ controlOut final,
      dev' = dev ∧
      EmptySixFitContext out.ifaceState.cx ∧
      UdpSocketTableInv udp out.sockets.udp ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedEmptySixFitStagedLive bundle lawsNoSync.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        (joinedView s ss initControl) out.ifaceState out.sockets controlOut final ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final := by
  have hInitTbl := (udpSocketTableInv_of_new udpLaws.rows entries startUdp sockNew).1
  obtain ⟨hDevEq, _, hInitLive, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := AdmittedEmptySixFitStagedLive bundle lawsNoSync.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
    tcpRows udpLaws.rows ifaceNew startTcp installed onDevice startUdp sockNew
    ⟨admittedNativePollReady_of_new ifaceNew (hInitTbl.toSocketReady (_tcp := tcp)), rfl,
      emptySixFitContext_of_iface_new ifaceNew, hInitTbl, Or.inl seed.outerInv⟩
  have hRun : ∀ {a b : State} {ctrl : Control} {j : Layers},
      PublicMixedLifecycleSequence driver tcp udp s.cx.device_ip_mtu a b →
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedEmptySixFitStagedLive bundle lawsNoSync.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        (joinedView s ss initControl) a.ifaceState a.sockets ctrl j →
      ∃ ctrlOut fin,
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
          (AdmittedEmptySixFitStagedLive bundle lawsNoSync.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
          (joinedView s ss initControl) b.ifaceState b.sockets ctrlOut fin := by
    intro a b ctrl j hSeq
    induction hSeq generalizing ctrl j with
    | nil _ => exact fun hInv => ⟨ctrl, j, hInv⟩
    | @cons s₁ s₂ s₃ step _ ih =>
      intro hInv
      cases step with
      | configure addressing applied sixFit ran devEq sockEq =>
        obtain ⟨jMid, hMid, _⟩ := mixed_iface_configure_step lawsNoSync hInv copyValid
          (fun rel => by rw [ipMtuEq rel, hInv.startLive.2.1]) sixFit ran
        exact ih (sockEq ▸ hMid)
      | poll timestamp answer syncAdm ran =>
        have hTrim := poll_trimmed_of_native (start := s₁) (out := s₂) ran
        obtain ⟨ctrlMid, jMid, _, _, hMid, _⟩ :=
          admitted_mixed_poll_step_dispatch (driver := trimmedDriver driver) (bundle := bundle)
            lawsNoSync (PollFrameInvariant.of_tableInv udp) tcpRows udpLaws entries udpAddresses
            layerFacts copyValid ipMtuEq sizeBound ipHeaderBound
            (fun t => trimmedDriver_exactTxGrant driver t)
            linkMediumStable ipPayloadFits bareIpMtus ethCoherent hInv syncAdm.toTrimmed hTrim
        exact ih hMid
      | add_tcp res ran ifaceEq devEq =>
        have hMid := tcp_unlift_tableInv
          (public_tcp_add_preserves_live (bundle := bundle) (tcp_lift_tableInv hInv) ran)
          hInv.startLive.2.2.1 (by rw [socketSet_add_tcp_keeps_udp ran]; exact hInv.startLive.2.2.2.1)
        exact ih (ifaceEq ▸ hMid)
      | listen h ep res ts' ran ifaceEq devEq sockEq =>
        obtain ⟨jMid, hMid⟩ := public_tcp_listen_preserves_live (bundle := bundle) tcpRows (tcp_lift_tableInv hInv) ran
        exact ih (ifaceEq ▸ sockEq ▸ tcp_unlift_tableInv hMid hInv.startLive.2.2.1 hInv.startLive.2.2.2.1)
      | connect h remote ep res ts' cx' v6Adm ran ifaceEq devEq sockEq =>
        obtain ⟨hMtu, hAddr⟩ := tcpSockets_connect_keeps_addressing_and_mtu ran
        obtain ⟨jMid, hMid⟩ := public_tcp_connect_preserves_live (bundle := bundle) tcpRows
          (lawsNoSync.fixedTcp rfl) v6Adm (tcp_lift_tableInv hInv) ran
        exact ih (ifaceEq ▸ sockEq ▸ tcp_unlift_tableInv hMid
          (emptySixFitContext_of_eq hInv.startLive.2.2.1 hMtu hAddr) hInv.startLive.2.2.2.1)
      | set_options h opts res ts' ran ifaceEq devEq sockEq =>
        obtain ⟨jMid, hMid⟩ := public_tcp_set_options_preserves_live (bundle := bundle) tcpRows (tcp_lift_tableInv hInv) ran
        exact ih (ifaceEq ▸ sockEq ▸ tcp_unlift_tableInv hMid hInv.startLive.2.2.1 hInv.startLive.2.2.2.1)
      | send_inplace h first payload back res ts' hNonempty hFits hRoom hWritten hSent ifaceEq devEq sockEq =>
        obtain ⟨jMid, hMid⟩ := public_tcp_send_inplace_preserves_live (bundle := bundle) tcpRows tcpEntriesLaw
          hNonempty hFits (tcp_lift_tableInv hInv) hRoom hWritten hSent
        exact ih (ifaceEq ▸ sockEq ▸ tcp_unlift_tableInv hMid hInv.startLive.2.2.1 hInv.startLive.2.2.2.1)
      | consume h n res ts' ran ifaceEq devEq sockEq =>
        obtain ⟨jMid, hMid⟩ := public_tcp_consume_preserves_live (bundle := bundle) tcpRows (tcp_lift_tableInv hInv) ran
        exact ih (ifaceEq ▸ sockEq ▸ tcp_unlift_tableInv hMid hInv.startLive.2.2.1 hInv.startLive.2.2.2.1)
      | send_slice h data res ts' hRowPos ran ifaceEq devEq sockEq =>
        obtain ⟨g₃, h₃, hTcpLive⟩ := mixed_staged_outer_tcp_live hInv.startLive.2.2.2.2
        have hRowReady : ∀ at_ row,
            layer.Rows.row TcpRows s₁.sockets.tcp.host.rows at_ = ok (some row) →
            TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
            (∀ n, res = .Ok n → 0 < n.val →
              row.orphaned = false ∧ s₁.sockets.tcp.host.clock.val ≤ row.now.val) := by
          intro at_ row hRow
          have hRowJ : layer.Rows.row TcpRows j.upper.first.rows at_ = ok (some row) :=
            (hInv.related.1.2 at_).symm.trans hRow
          exact ⟨(tcpRingWf hTcpLive hRowJ).1, hRowPos at_ row hRow⟩
        obtain ⟨jMid, hMid⟩ := public_tcp_send_slice_preserves_live (bundle := bundle) tcpRows
          tcpBufLw tcpBufInj (tcp_lift_tableInv hInv) hRowReady ran
        exact ih (ifaceEq ▸ sockEq ▸ tcp_unlift_tableInv hMid hInv.startLive.2.2.1 hInv.startLive.2.2.2.1)
      | recv_slice h out out' res ts' hRowPos ran ifaceEq devEq sockEq =>
        obtain ⟨g₃, h₃, hTcpLive⟩ := mixed_staged_outer_tcp_live hInv.startLive.2.2.2.2
        have hRowReady : ∀ at_ row,
            layer.Rows.row TcpRows s₁.sockets.tcp.host.rows at_ = ok (some row) →
            TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer ∧
            (∀ n, res = .Ok n → 0 < n.val → s₁.sockets.tcp.host.clock.val ≤ row.now.val) := by
          intro at_ row hRow
          have hRowJ : layer.Rows.row TcpRows j.upper.first.rows at_ = ok (some row) :=
            (hInv.related.1.2 at_).symm.trans hRow
          exact ⟨(tcpRingWf hTcpLive hRowJ).2, hRowPos at_ row hRow⟩
        obtain ⟨jMid, hMid⟩ := public_tcp_recv_slice_preserves_live (bundle := bundle) tcpRows
          tcpBufLw (tcp_lift_tableInv hInv) hRowReady ran
        exact ih (ifaceEq ▸ sockEq ▸ tcp_unlift_tableInv hMid hInv.startLive.2.2.1 hInv.startLive.2.2.2.1)
      | close h res ts' ran ifaceEq devEq sockEq =>
        obtain ⟨jMid, hMid⟩ := public_tcp_close_preserves_live (bundle := bundle) tcpRows (tcp_lift_tableInv hInv) ran
        exact ih (ifaceEq ▸ sockEq ▸ tcp_unlift_tableInv hMid hInv.startLive.2.2.1 hInv.startLive.2.2.2.1)
      | abort h res ts' ran ifaceEq devEq sockEq =>
        obtain ⟨jMid, hMid⟩ := public_tcp_abort_preserves_live (bundle := bundle) tcpRows (tcp_lift_tableInv hInv) ran
        exact ih (ifaceEq ▸ sockEq ▸ tcp_unlift_tableInv hMid hInv.startLive.2.2.1 hInv.startLive.2.2.2.1)
      | remove_tcp h res ran ifaceEq devEq =>
        obtain ⟨jMid, hMid⟩ := public_tcp_remove_preserves_live (bundle := bundle) tcpRows (tcp_lift_tableInv hInv) ran
        exact ih (ifaceEq ▸ tcp_unlift_tableInv hMid hInv.startLive.2.2.1
          (by rw [socketSet_remove_tcp_keeps_udp ran]; exact hInv.startLive.2.2.2.1))
      | release_tcp h res ran ifaceEq devEq =>
        obtain ⟨jMid, hMid⟩ := public_tcp_release_preserves_live (bundle := bundle) tcpRows (tcp_lift_tableInv hInv) ran
        exact ih (ifaceEq ▸ tcp_unlift_tableInv hMid hInv.startLive.2.2.1
          (by rw [socketSet_release_tcp_keeps_udp ran]; exact hInv.startLive.2.2.2.1))
      | add_udp res ran ifaceEq devEq =>
        exact ih (ifaceEq ▸ public_mixed_udp_add_preserves_live entries hInv ran)
      | udp_facade_stutter tcpEq udpEq tablePres ifaceEq devEq =>
        have hTbl' := tablePres hInv.startLive.2.2.2.1
        exact ih (ifaceEq ▸ public_mixed_udp_stutter_preserves_live hInv tcpEq udpEq
          (hTbl'.toSocketReady (_tcp := tcp)) hTbl')
      | permit_ipv4_bootstrap h res ran ifaceEq devEq =>
        obtain ⟨_, hMid⟩ := public_mixed_udp_permit_bootstrap_preserves_live udpLaws.rows hInv ran
        exact ih (ifaceEq ▸ hMid)
      | end_ipv4_bootstrap h res hNz ran ifaceEq devEq =>
        obtain ⟨_, hMid⟩ := public_mixed_udp_end_bootstrap_preserves_live udpLaws.rows entries hNz hInv ran
        exact ih (ifaceEq ▸ hMid)
      | udp_layer_call now cmd scratch scratch' ans ran tcpEq tooBigAfter tablePres ifaceEq devEq =>
        have hTbl' := tablePres hInv.startLive.2.2.2.1
        exact ih (ifaceEq ▸ public_mixed_udp_matched_call_preserves_live hInv tcpEq tooBigAfter
          (hTbl'.toSocketReady (_tcp := tcp)) hTbl' ran)
  obtain ⟨controlOut, final, hFinal⟩ := hRun seq hInitLive
  exact ⟨controlOut, final, hDevEq, hFinal.startLive.2.2.1, hFinal.startLive.2.2.2.1,
    hFinal, hFinal.related, hFinal.prior⟩

/-- Interleaved `PublicMixedLifecycleSequence` followed by a public
`InterfaceOf.poll` carrying the same step-local `MixedPollSyncAdmission`
witness (arbitrary native-TX driver). -/
theorem admitted_mixed_lifecycle_then_poll_native_tx
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State} {answer : iface.PollResult}
    {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃
      (udpConfiguredForm facts c) UdpLayerTop.udpPullReading Udp.maxLength
      (UdpConfiguredStableRel UdpMem c facts n) al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (lawsNoSync : EmptySixFitBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃
      (UdpConfiguredStableRel UdpMem c facts n) (fun _ => False))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c facts)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ipMtuEq : ∀ {ip log h}, Rel₂ ip log h → ip.host.config.mtu.val = s.cx.device_ip_mtu.val)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (prefixSeq : PublicMixedLifecycleSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver tcp udp mid timestamp)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicGrantPollStepObservation driver tcp udp mid out timestamp answer ∧
      EmptySixFitContext out.ifaceState.cx ∧
      UdpSocketTableInv udp out.sockets.udp ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧ Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧ UdpConfiguredStableRel UdpMem c facts n final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃
          (udpConfiguredForm facts c) UdpLayerTop.udpPullReading ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨_, _, devEq, _, _, hMidInv, _, _⟩ :=
    admitted_mixed_lifecycle_sequence tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj tcpRingWf
      ifaceNew startTcp installed onDevice startUdp sockNew lawsNoSync entries udpAddresses
      layerFacts copyValid ipMtuEq sizeBound ipHeaderBound linkMediumStable ipPayloadFits
      bareIpMtus ethCoherent seed prefixSeq
  have hTrim := poll_trimmed_of_native (start := mid) (out := out) returned
  obtain ⟨controlOut, final, _, _, hOutInv, hFinalLayers⟩ :=
    admitted_mixed_poll_step_dispatch (driver := trimmedDriver driver) (bundle := bundle)
      lawsNoSync (PollFrameInvariant.of_tableInv udp) tcpRows udpLaws entries udpAddresses
      layerFacts copyValid ipMtuEq sizeBound ipHeaderBound
      (fun t => trimmedDriver_exactTxGrant driver t)
      linkMediumStable ipPayloadFits bareIpMtus ethCoherent hMidInv finalSyncAdm.toTrimmed hTrim
  exact ⟨controlOut, final, devEq, public_grant_poll_step_observation_iff.1 returned,
    hOutInv.startLive.2.2.1, hOutInv.startLive.2.2.2.1, hOutInv.related, hOutInv.prior,
    hFinalLayers, hFinalLayers.unpacked⟩

/-- Interleaved `PublicMixedLifecycleSequence` followed by a public
`InterfaceOf.poll` carrying the same step-local `MixedPollSyncAdmission`
witness (exact-TX driver: `LoopbackStorageSpec` / `FixedLoopbackStorageSpec`). -/
theorem admitted_mixed_lifecycle_then_poll_exact_tx
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State} {answer : iface.PollResult}
    {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃
      (udpConfiguredForm facts c) UdpLayerTop.udpPullReading Udp.maxLength
      (UdpConfiguredStableRel UdpMem c facts n) al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (lawsNoSync : EmptySixFitBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃
      (UdpConfiguredStableRel UdpMem c facts n) (fun _ => False))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c facts)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ipMtuEq : ∀ {ip log h}, Rel₂ ip log h → ip.host.config.mtu.val = s.cx.device_ip_mtu.val)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (prefixSeq : PublicMixedLifecycleSequence driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver tcp udp mid timestamp)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicPollStepObservation driver tcp udp mid out timestamp answer ∧
      PollStepTrace driver tcp udp mid out timestamp ∧
      EmptySixFitContext out.ifaceState.cx ∧
      UdpSocketTableInv udp out.sockets.udp ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧ Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧ UdpConfiguredStableRel UdpMem c facts n final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃
          (udpConfiguredForm facts c) UdpLayerTop.udpPullReading ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨_, _, devEq, _, _, hMidInv, _, _⟩ :=
    admitted_mixed_lifecycle_sequence tcpRows udpLaws tcpEntriesLaw tcpBufLw tcpBufInj tcpRingWf
      ifaceNew startTcp installed onDevice startUdp sockNew lawsNoSync entries udpAddresses
      layerFacts copyValid ipMtuEq sizeBound ipHeaderBound linkMediumStable ipPayloadFits
      bareIpMtus ethCoherent seed prefixSeq
  obtain ⟨controlOut, final, hObs, hTr, hOutInv, hFinalLayers⟩ :=
    admitted_mixed_poll_step_dispatch (driver := driver) (bundle := bundle)
      lawsNoSync (PollFrameInvariant.of_tableInv udp) tcpRows udpLaws entries udpAddresses
      layerFacts copyValid ipMtuEq sizeBound ipHeaderBound exactTx
      linkMediumStable ipPayloadFits bareIpMtus ethCoherent hMidInv finalSyncAdm returned
  exact ⟨controlOut, final, devEq, hObs, hTr,
    hOutInv.startLive.2.2.1, hOutInv.startLive.2.2.2.1, hOutInv.related, hOutInv.prior,
    hFinalLayers, hFinalLayers.unpacked⟩

end MixedLifecycleSequenceInduction

#print axioms PublicMixedLifecycleSequence.append
#print axioms PublicMixedLifecycleStep.of_udp_bind_admissible
#print axioms PublicMixedLifecycleStep.of_udp_close_empty_reset
#print axioms PublicMixedLifecycleStep.of_udp_remove_empty_reset
#print axioms PublicMixedLifecycleStep.of_udp_set_options
#print axioms PublicMixedLifecycleStep.of_udp_take_icmp_error
#print axioms admitted_mixed_lifecycle_sequence
#print axioms admitted_mixed_lifecycle_then_poll_native_tx
#print axioms admitted_mixed_lifecycle_then_poll_exact_tx

end StackGlue.Poll
