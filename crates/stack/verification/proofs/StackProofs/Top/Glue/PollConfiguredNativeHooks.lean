import StackProofs.Top.Glue.PollPullDue
import StackProofs.Top.Glue.PollClosingSweep
import TcpLayer.Top.Join.ReportPullReadback
import UdpLayer.Top.Join.ReportPullForm
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollFixedDeviceContext
import StackProofs.Top.Glue.PollLayerLiveHistoryParametricCore
import StackProofs.Top.Glue.PollEgressTx
import StackProofs.Top.Glue.PollEntryMedium
import StackProofs.Top.Glue.PollEntryIpConfigSpec
import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import LinkLayer.Top.Form.Ethernet.Rel
import StackProofs.Effect.Iface.RoutesDue

/-! Derived static hook premises (`TcpActiveNetworkHooks`, `UdpActiveNetworkHooks`)
and unconditional `pollBeforeEgress` medium preservation for configured poll
egress, discharging every packet-size bound, clock bound, Link/IP invariant,
row-agreement transfer, and bare-IP MTU check directly from constructor facts
and `LinkRelShape` without re-listing hook fields. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls Machines.Storage
open StackEffect.Tx (ipMem)
open LinkLayerForm

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

section DerivedBoundsAndRelations

/-! ## Section 1: Packet-size, clock, Link/IP, and `pollBeforeEgress` medium lemmas -/

/-- Ethernet header size fits inside the device's maximum frame length bound. -/
theorem configured_linkBound (deviceMtu : U32) :
    fictionet_layer_link.HEADER.val ≤ _root_.Link.Calls.linkMaxFrameFor deviceMtu := by
  have hHdr : fictionet_layer_link.HEADER.val = 14 := by
    simp [fictionet_layer_link.HEADER]
  unfold _root_.Link.Calls.linkMaxFrameFor
  omega

/-- TCP's configured maximum IP payload fits inside the 16-bit IP length bound. -/
theorem configured_tcpMaxPayload :
    TcpProtoSpec.maxIpPayload ≤ 65535 := by
  unfold TcpProtoSpec.maxIpPayload
  decide

/-- IP's configured maximum packet length fits inside `U32.max`. -/
theorem configured_ipHeaderBound :
    RfcFormIpReading.ipMaxPacketLen ≤ U32.max := by
  unfold RfcFormIpReading.ipMaxPacketLen
  rw [U32.max_eq]
  omega

/-- Combined Ethernet header, IP packet bound, and UDP payload bound fit inside `Usize.max`. -/
theorem configured_udp_frameBound :
    fictionet_layer_link.HEADER.val + RfcFormIpReading.ipMaxPacketLen + Udp.maxLength ≤ Usize.max := by
  have h1 := configured_linkBound 0#u32
  have h2 := StackHeadlineJoin.iface_bounds_le_usize_max 0#u32 (by decide)
  omega

/-- `InterfaceOf.new` initializes `stack.link.device_mtu` and `stack.ip.host.config.mtu`
to the same byte value. -/
theorem iface_new_device_mtu_eq_ip_mtu {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {D : Type}
    {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev₀ dev₀' : D} {now₀ : fictionet_core.Time} {s₀ : ifaceOn! lm im}
    (hNew : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev₀ now₀ = ok (some s₀, dev₀')) :
    s₀.stack.link.device_mtu.val = s₀.stack.ip.host.config.mtu.val := by
  have f := iface_new_initial_facts driver address linkSources ports ipv4Ids dev₀ dev₀' now₀ s₀ hNew
  obtain ⟨caps, medium, linkAddr, mtu, link0, _, _, _,
      _, _, hLinkNew, hLinkEq, _, _, hMtuVal, _, _, _, _, _, hIpCfgEq, _⟩ := f.readback
  have hLink0Mtu : link0.device_mtu = s₀.cx.device_ip_mtu := by
    match LinkEffect.link_new_to_run lm.mem _
        arenas medium linkAddr linkSources s₀.cx.device_ip_mtu (some link0) hLinkNew with
    | .created (fields := lf) .. => exact lf.deviceMtuEq
  have hLinkMtu : s₀.stack.link.device_mtu = link0.device_mtu := by
    rw [hLinkEq]
    rfl
  rw [hLinkMtu, hLink0Mtu, hMtuVal, hIpCfgEq]
  rfl

/-- Derive `bareIpFits` for any reachable `(link, ip)` pair from `InterfaceOf.new`,
`LinkRelShape`, and `IpRelHosts`. -/
theorem configured_bareIpFits_of_iface_new {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {D : Type}
    {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev₀ dev₀' : D} {now₀ : fictionet_core.Time} {s₀ : ifaceOn! lm im}
    {Rel₁ : lm.State → List _root_.Link.Calls.Ev → List PollLinkEv → Prop}
    {ipHosts : FictionetSpec.Ip.Host.Whole.Hosts} {ipCfg : fictionet_layer_ip.Config}
    {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : FictionetSpec.Ip.Host.Whole.State → Prop}
    {link : lm.State} {l₁ h₁} {ip : StackDriven.IpState im} {l₂ h₂}
    (hNew : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev₀ now₀ = ok (some s₀, dev₀'))
    (shape : LinkRelShape Rel₁)
    (start₁ : Rel₁ s₀.stack.link [] [])
    (start₂ : IpLayerTop.IpRelHosts (ipMem im) ipHosts ipCfg e4 g4 g6 ct s₀.stack.ip [] [])
    (live₁ : Rel₁ link l₁ h₁)
    (live₂ : IpLayerTop.IpRelHosts (ipMem im) ipHosts ipCfg e4 g4 g6 ct ip l₂ h₂)
    (bare : link.medium = .Ip) :
    link.device_mtu.val = ip.host.config.mtu.val ∧
      link.nd.link_mtu.val = ip.host.config.mtu.val := by
  have hInitMtu : s₀.stack.link.device_mtu.val = ipCfg.mtu.val := by
    obtain ⟨_, _, _, -, -, hIpMtu, -⟩ := ipInv_of_ipRelHosts start₂
    rw [iface_new_device_mtu_eq_ip_mtu hNew, hIpMtu]
  exact ip_fits_link_of_rfc_rels shape start₁ live₁ live₂ (fun _ => hInitMtu) bare

/-- Evolving Ethernet `LinkConfigRel` always implies `LinkLayerArp.LinkCoherent`. -/
theorem linkCoherent_of_linkConfigRel {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (live : LinkConfigRel c₀ s l h) :
    LinkLayerArp.LinkCoherent s := by
  obtain ⟨_, body⟩ := live
  exact LinkLayerArp.LinkCoherent.of_stateInv body.inv

/-- A stable-mode `IpConfigRelBody` directly supplies `IpLayerSend.IpInv`. -/
theorem ipInv_of_ipConfigRel_stable {im : IpMemory}
    {hosts : FictionetSpec.Ip.Host.Whole.Hosts}
    {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}
    {ip : StackDriven.IpState im} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    {q : FictionetSpec.Ip.Host.Whole.State} {liveOwed : List StackBoundary.Frame}
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {e6 : IpLayerHost.Addresses6} {g4 : List U32} {g6 : List U128}
    {atIp : IpControlAt hosts c e4 e6 g4 g6 ctor ip (ipConfigHostLog g₂) h₂ q}
    {owedEq : liveOwed = q.owed}
    (body : IpConfigRelBody hosts ctor ip g₂ h₂ q liveOwed)
    (_stable : body.mode = .stable c e4 e6 g4 g6 atIp owedEq) :
    ∃ cfg v4 v6 rg4 rg6 rq, IpLayerSend.IpInv (ipMem im) cfg v4 v6 rg4 rg6 ip rq :=
  ⟨c, e4, e6, g4, g6, q, atIp.inv⟩

/-- Equivalence between `isIpMediumBool` and the Ethernet/bare-IP medium branch. -/
theorem medium_of_isIpMediumBool {m : fictionet_layer_link.Medium} {isIp : Bool}
    (h : isIp = isIpMediumBool m) :
    (isIp = true → m = .Ip) ∧
    (isIp = false → m = .Ethernet) ∧
    m = if isIp then .Ip else .Ethernet := by
  cases m with
  | Ethernet =>
    simp only [isIpMediumBool] at h
    subst h
    exact ⟨(fun hc => by cases hc), (fun _ => rfl), rfl⟩
  | Ip =>
    simp only [isIpMediumBool] at h
    subst h
    exact ⟨(fun _ => rfl), (fun hc => by cases hc), rfl⟩

theorem routes_due_keeps_medium {im : IpMemory}
    {s s' : ifaceOn! lm im}
    (run : iface.InterfaceOf.routes_due lm.mem im.mem s = ok s') :
    s'.stack.link.medium = s.stack.link.medium := by
  rw [StackEffect.routes_due_eq] at run
  obtain ⟨⟨applied, st'⟩, hcfg, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  cases applied with
  | false =>
    rw [(stack_configure_native_refused hcfg).1]
  | true =>
    exact (stack_configure_factor hcfg).2.1.1

theorem set_acquiring4_keeps_medium {im : IpMemory}
    {st st' : stackOn! lm im} {active : Bool}
    (run : Stack.set_acquiring4 lm.mem im.mem st active = ok st') :
    st'.link.medium = st.link.medium := by
  unfold Stack.set_acquiring4 at run
  cases hm : st.link.medium with
  | Ethernet =>
    rw [hm] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact hm
  | Ip =>
    rw [hm] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact hm

theorem pull_phase_keeps_medium {im : IpMemory}
    {TM UM TE UE B G C O U P Rows Addr : Type}
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {b : Bool}
    (run : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s ss = ok (b, s', ss')) :
    s'.stack.link.medium = s.stack.link.medium := by
  have hrun := run
  unfold iface.InterfaceOf.pull_phase at hrun
  obtain ⟨⟨changed, st1, ss1⟩, hmaint, _⟩ := Library.bind_ok_inv hrun
  have hMed : st1.link.medium = s.stack.link.medium :=
    maintenance_keeps_medium tcp udp hmaint
  rw [pull_phase_eq tcp udp s ss hmaint] at run
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2.1]
    exact hMed
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨needs, _, run⟩ := Library.bind_ok_inv run
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      rw [← run.2.1]
      exact hMed
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      simp only [ok.injEq, Prod.mk.injEq] at run
      rw [← run.2.1]
      exact hMed

private theorem receive_frames_keeps_medium {im : IpMemory}
    {D TM UM TE UE B G C O U P Rows Addr : Type}
    {IS_IP ACQUIRING : Bool}
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {now : fictionet_core.Time} {d d' : D}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {received : Bool}
    (run : iface.ingress.InterfaceOf.receive_frames IS_IP ACQUIRING lm.mem im.mem driver tcp udp s now d ss =
      ok (received, s', d', ss'))
    (hMatch : ACQUIRING = false → IS_IP = isIpMediumBool s.stack.link.medium) :
    s'.stack.link.medium = s.stack.link.medium := by
  unfold iface.ingress.InterfaceOf.receive_frames at run
  have hLoop := (receive_frames_loop_iff IS_IP ACQUIRING driver tcp udp now s d ss false
    (received, s', d', ss')).1 run
  have hInd : ∀ {s0 : ifaceOn! lm im} {d0 ss0 r0 res},
      ReceiveLoopRun (im := im) IS_IP ACQUIRING driver tcp udp now s0 d0 ss0 r0 res →
      (ACQUIRING = false → IS_IP = isIpMediumBool s0.stack.link.medium) →
      res.2.1.stack.link.medium = s0.stack.link.medium := by
    intro s0 d0 ss0 r0 res steps
    induction steps with
    | stop _ =>
      intro _
      rfl
    | @step s1 st1 _ _ _ ss1 ss2 _ frame _ _ delivered _ tail ih =>
      intro hM
      have hDel : Stack.deliver_frame lm.mem im.mem (socketUpper tcp udp) s1.stack ss1 frame = ok (st1, ss2) := by
        rw [← deliver_branch_eq IS_IP ACQUIRING tcp udp s1.stack ss1 frame (fun hAcq => by
          obtain ⟨hIp, hEth, _⟩ := medium_of_isIpMediumBool (hM hAcq)
          exact ⟨hIp, hEth⟩)]
        exact delivered
      have hSt1 : st1.link.medium = s1.stack.link.medium :=
        (deliver_frame_keeps_fields (socketUpper tcp udp) hDel).2.2
      exact (ih (fun hAcq => by rw [hSt1]; exact hM hAcq)).trans hSt1
  exact hInd hLoop hMatch

/-- Unconditional medium preservation and `isIp` readout across `pollBeforeEgress`
on both non-acquiring and acquisition paths. -/
theorem pollBeforeEgress_medium_and_isIp {im : IpMemory}
    {D TM UM TE UE B G C O U P Rows Addr : Type}
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
    {timestamp : fictionet_core.Time}
    {input : PollEgressInput lm im D TM UM TE UE B G C O U P Rows Addr}
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    input.state.ifaceState.stack.link.medium = start.ifaceState.stack.link.medium ∧
    input.isIp = isIpMediumBool start.ifaceState.stack.link.medium ∧
    input.state.ifaceState.stack.link.medium = if input.isIp then .Ip else .Ethernet := by
  unfold pollBeforeEgress at run
  obtain ⟨isIp, hIsIp, run⟩ := Library.bind_ok_inv run
  have hIsIpEq : isIp = isIpMediumBool start.ifaceState.stack.link.medium :=
    Library.ok_inj (hIsIp.symm.trans (stack_is_ip_medium_spec start.ifaceState.stack).1)
  obtain ⟨⟨now, st1, ss1⟩, hClk, run⟩ := Library.bind_ok_inv run
  have hAdv := (advance_clocks_inv hClk).1
  obtain ⟨_, st1', hAdv', _, _, _, hSt1Stack, _, _, _, _⟩ :=
    advance_time_related start.ifaceState timestamp start.sockets (control := initControl)
      (joined := joinedView start.ifaceState start.sockets initControl) rfl
  have hSt1Eq : st1 = st1' := (Prod.mk.inj (Library.ok_inj (hAdv.symm.trans hAdv'))).2
  have hMed1 : st1.stack.link.medium = start.ifaceState.stack.link.medium := by
    rw [hSt1Eq, hSt1Stack]
  obtain ⟨st2, hRoutes, run⟩ := Library.bind_ok_inv run
  have hMed2 : st2.stack.link.medium = start.ifaceState.stack.link.medium := by
    cases hCh : st1.changed with
    | false =>
      simp only [hCh, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hRoutes
      rw [← hRoutes]
      exact hMed1
    | true =>
      simp only [hCh, ↓reduceIte] at hRoutes
      exact (routes_due_keeps_medium hRoutes).trans hMed1
  obtain ⟨gen, _, run⟩ := Library.bind_ok_inv run
  have hRecvPull : ∀ {ss0},
      (do
        let (_, state, sockets) ← iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp st2 ss0
        let (received, state, dev, sockets) ←
          iface.ingress.InterfaceOf.receive_frames isIp false lm.mem im.mem driver tcp udp state now start.dev sockets
        let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp state sockets
        ok ⟨⟨state, dev, sockets⟩, now, isIp, received, udpEmpty⟩) = ok input →
      input.state.ifaceState.stack.link.medium = start.ifaceState.stack.link.medium ∧
      input.isIp = isIpMediumBool start.ifaceState.stack.link.medium := by
    intro ss0 hRP
    obtain ⟨⟨_, st2p, _⟩, hPull0, hRP⟩ := Library.bind_ok_inv hRP
    obtain ⟨⟨_, st3, _, _⟩, hRx, hRP⟩ := Library.bind_ok_inv hRP
    obtain ⟨⟨_, st4, _⟩, hPull, hRP⟩ := Library.bind_ok_inv hRP
    cases Library.ok_inj hRP
    have hMed2p : st2p.stack.link.medium = st2.stack.link.medium := pull_phase_keeps_medium tcp udp hPull0
    have hMed3 : st3.stack.link.medium = st2p.stack.link.medium :=
      receive_frames_keeps_medium driver tcp udp hRx (fun _ => by rw [hMed2p, hMed2]; exact hIsIpEq)
    exact ⟨(pull_phase_keeps_medium tcp udp hPull).trans (hMed3.trans (hMed2p.trans hMed2)), hIsIpEq⟩
  have hCore : input.state.ifaceState.stack.link.medium = start.ifaceState.stack.link.medium ∧
      input.isIp = isIpMediumBool start.ifaceState.stack.link.medium := by
    by_cases hGen : (ss1.config_gen != gen) = true
    · simp only [hGen, ↓reduceIte] at run
      obtain ⟨boot, _, run⟩ := Library.bind_ok_inv run
      cases boot with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        exact hRecvPull run
      | true =>
        simp only [↓reduceIte] at run
        obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, st3, _⟩, hPull1, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨sAcq, hSet1, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, st4, _, _⟩, hRx, run⟩ := Library.bind_ok_inv run
        obtain ⟨sReset, hSet2, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, st5, _⟩, hPull2, run⟩ := Library.bind_ok_inv run
        obtain ⟨isIpOut, hIsIpOut, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        have hM3 : st3.stack.link.medium = start.ifaceState.stack.link.medium :=
          (pull_phase_keeps_medium tcp udp hPull1).trans hMed2
        have hMAcq : sAcq.link.medium = start.ifaceState.stack.link.medium :=
          (set_acquiring4_keeps_medium hSet1).trans hM3
        have hM4 : st4.stack.link.medium = start.ifaceState.stack.link.medium :=
          (receive_frames_keeps_medium driver tcp udp hRx (fun hc => by cases hc)).trans hMAcq
        have hMReset : sReset.link.medium = start.ifaceState.stack.link.medium :=
          (set_acquiring4_keeps_medium hSet2).trans hM4
        have hM5 : st5.stack.link.medium = start.ifaceState.stack.link.medium :=
          (pull_phase_keeps_medium tcp udp hPull2).trans hMReset
        have hOutEq : isIpOut = isIpMediumBool st5.stack.link.medium :=
          Library.ok_inj (hIsIpOut.symm.trans (stack_is_ip_medium_spec st5.stack).1)
        exact ⟨hM5, hOutEq.trans (congrArg isIpMediumBool hM5)⟩
    · simp only [hGen] at run
      exact hRecvPull run
  refine ⟨hCore.1, hCore.2, ?_⟩
  rw [hCore.1]
  exact (medium_of_isIpMediumBool hCore.2).2.2

end DerivedBoundsAndRelations

#print axioms configured_linkBound
#print axioms configured_tcpMaxPayload
#print axioms configured_ipHeaderBound
#print axioms configured_udp_frameBound
#print axioms iface_new_device_mtu_eq_ip_mtu
#print axioms configured_bareIpFits_of_iface_new
#print axioms linkCoherent_of_linkConfigRel
#print axioms ipInv_of_ipConfigRel_stable
#print axioms medium_of_isIpMediumBool
#print axioms pollBeforeEgress_medium_and_isIp

end StackGlue.Poll
