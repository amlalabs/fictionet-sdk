import StackProofs.Top.Glue.PollConfiguredNetworkHistory
import StackProofs.Top.Glue.PollEntryMedium
import StackProofs.Top.Glue.PollEntryLinkConfigSpec
import StackProofs.Top.Glue.PollEntryIpConfigSpec

/-! Derived static hook premises (`TcpActiveNetworkHooks`, `UdpActiveNetworkHooks`)
and unconditional `pollBeforeEgress` medium preservation for configured poll
egress, discharging every packet-size bound, clock bound, Link/IP invariant,
row-agreement transfer, and bare-IP MTU check directly from constructor facts
and `LinkRelShape` without re-listing hook fields. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls Machines.Storage
open StackEffect.Tx (ipMem)

set_option autoImplicit false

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

/-- Ready lower stack under `MAX_INSTANT_MS` satisfies the bare-IP Link clock bound. -/
theorem configured_bareLinkClock {R MB : Usize} {stack : Stack R MB}
    (ready : LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS) :
    stack.link.now.val ≤ Machines.callTime stack.last_now :=
  bareLinkClock_of_lowerStackReadyUnderMax (lowerStackReadyUnderMax_of_maxInstant ready.1 ready.2)

/-- `InterfaceOf.new` initializes `stack.link.device_mtu` and `stack.ip.host.config.mtu`
to the same byte value. -/
theorem iface_new_device_mtu_eq_ip_mtu {R MB : Usize} {D : Type}
    {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource}
    {dev₀ dev₀' : D} {now₀ : time.Instant} {s₀ : iface.InterfaceOf R MB}
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports dev₀ now₀ = ok (some s₀, dev₀')) :
    s₀.stack.link.device_mtu.val = s₀.stack.ip.host.config.mtu.val := by
  have f := iface_new_initial_facts driver address linkSources ports dev₀ dev₀' now₀ s₀ hNew
  obtain ⟨caps, medium, linkAddr, mtu, larenas, link0, _, _, _,
      _, _, _, hLinkNew, hLinkEq, _, _, hMtuVal, _, _, _, _, _, hIpCfgEq, _⟩ := f.readback
  have hLink0Mtu : link0.device_mtu = s₀.cx.device_ip_mtu := by
    match LinkEffect.link_new_to_run StackEffect.Tx.linkMem fictionet_layer_link.memory.Config.DEFAULT
        larenas medium linkAddr linkSources s₀.cx.device_ip_mtu (some link0) hLinkNew with
    | .created (fields := lf) .. => exact lf.deviceMtuEq
  have hLinkMtu : s₀.stack.link.device_mtu = link0.device_mtu := by
    rw [hLinkEq]
    rfl
  rw [hLinkMtu, hLink0Mtu, hMtuVal, hIpCfgEq]
  rfl

/-- Derive `bareIpFits` for any reachable `(link, ip)` pair from `InterfaceOf.new`,
`LinkRelShape`, and `IpRelHosts`. -/
theorem configured_bareIpFits_of_iface_new {R MB : Usize} {D : Type}
    {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource}
    {dev₀ dev₀' : D} {now₀ : time.Instant} {s₀ : iface.InterfaceOf R MB}
    {Rel₁ : StackDriven.LinkState → List _root_.Link.Calls.Ev → List PollLinkEv → Prop}
    {ipHosts : FictionetSpec.Ip.Host.Whole.Hosts} {ipCfg : fictionet_layer_ip.Config}
    {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : FictionetSpec.Ip.Host.Whole.State → Prop}
    {link : StackDriven.LinkState} {l₁ h₁} {ip : StackDriven.IpState R MB} {l₂ h₂}
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports dev₀ now₀ = ok (some s₀, dev₀'))
    (shape : LinkRelShape Rel₁)
    (start₁ : Rel₁ s₀.stack.link [] [])
    (start₂ : IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct s₀.stack.ip [] [])
    (live₁ : Rel₁ link l₁ h₁)
    (live₂ : IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct ip l₂ h₂)
    (bare : link.medium = .Ip) :
    link.device_mtu.val = ip.host.config.mtu.val ∧
      link.nd.link_mtu.val = ip.host.config.mtu.val := by
  have hInitMtu : s₀.stack.link.device_mtu.val = ipCfg.mtu.val := by
    obtain ⟨_, _, _, -, -, hIpMtu, -⟩ := ipInv_of_ipRelHosts start₂
    rw [iface_new_device_mtu_eq_ip_mtu hNew, hIpMtu]
  exact ip_fits_link_of_rfc_rels shape start₁ live₁ live₂ (fun _ => hInitMtu) bare

/-- Evolving Ethernet `LinkConfigRel` always implies `LinkLayerArp.LinkCoherent`. -/
theorem linkCoherent_of_linkConfigRel {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (live : LinkConfigRel c₀ s l h) :
    LinkLayerArp.LinkCoherent s := by
  obtain ⟨_, body⟩ := live
  exact LinkLayerArp.LinkCoherent.of_stateInv body.inv

/-- A stable-mode `IpConfigRelBody` directly supplies `IpLayerSend.IpInv`. -/
theorem ipInv_of_ipConfigRel_stable {R MB : Usize}
    {hosts : FictionetSpec.Ip.Host.Whole.Hosts}
    {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    {q : FictionetSpec.Ip.Host.Whole.State} {liveOwed : List StackBoundary.Frame}
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128}
    {atIp : IpControlAt hosts c e4 e6 g4 g6 ctor ip (ipConfigHostLog g₂) h₂ q}
    {owedEq : liveOwed = q.owed}
    (body : IpConfigRelBody hosts ctor ip g₂ h₂ q liveOwed)
    (_stable : body.mode = .stable c e4 e6 g4 g6 atIp owedEq) :
    ∃ cfg v4 v6 rg4 rg6 rq, IpLayerSend.IpInv (ipMem R MB) cfg v4 v6 rg4 rg6 ip rq :=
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

private theorem routes_due_keeps_medium {R MB : Usize}
    {s s' : iface.InterfaceOf R MB}
    (run : iface.InterfaceOf.routes_due s = ok s') :
    s'.stack.link.medium = s.stack.link.medium := by
  unfold iface.InterfaceOf.routes_due at run
  obtain ⟨⟨applied, st'⟩, hcfg, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  cases applied with
  | false =>
    unfold Stack.configure at hcfg
    obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨valid, _, hcfg⟩ := Library.bind_ok_inv hcfg
    cases valid with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hcfg
      rw [← hcfg.2]
    | true =>
      simp only [↓reduceIte] at hcfg
      obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
      obtain ⟨⟨_, _, _, _⟩, _, hcfg⟩ := Library.bind_ok_inv hcfg
      obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
      obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
      obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
      obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
      obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
      obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
      obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
      obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
      obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
      obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
      cases (Prod.mk.inj (Library.ok_inj hcfg)).1
  | true =>
    exact (stack_configure_factor hcfg).2.1.1

private theorem set_acquiring4_keeps_medium {R MB : Usize}
    {st st' : Stack R MB} {active : Bool}
    (run : Stack.set_acquiring4 st active = ok st') :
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

private theorem pull_phase_keeps_medium {R MB : Usize}
    {TM UM TE UE B G C O U P Rows Addr : Type}
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {b : Bool}
    (run : iface.InterfaceOf.pull_phase tcp udp s ss = ok (b, s', ss')) :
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

private theorem receive_frames_keeps_medium {R MB : Usize}
    {D TM UM TE UE B G C O U P Rows Addr : Type}
    {IS_IP ACQUIRING : Bool}
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {now : time.Instant} {d d' : D}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {received : Bool}
    (run : iface.ingress.InterfaceOf.receive_frames IS_IP ACQUIRING driver tcp udp s now d ss =
      ok (received, s', d', ss'))
    (hMatch : ACQUIRING = false → IS_IP = isIpMediumBool s.stack.link.medium) :
    s'.stack.link.medium = s.stack.link.medium := by
  unfold iface.ingress.InterfaceOf.receive_frames at run
  have hLoop := (receive_frames_loop_iff IS_IP ACQUIRING driver tcp udp now s d ss false
    (received, s', d', ss')).1 run
  have hInd : ∀ {s0 : iface.InterfaceOf R MB} {d0 ss0 r0 res},
      ReceiveLoopRun (R := R) (MB := MB) IS_IP ACQUIRING driver tcp udp now s0 d0 ss0 r0 res →
      (ACQUIRING = false → IS_IP = isIpMediumBool s0.stack.link.medium) →
      res.2.1.stack.link.medium = s0.stack.link.medium := by
    intro s0 d0 ss0 r0 res steps
    induction steps with
    | stop _ =>
      intro _
      rfl
    | @step s1 st1 _ _ _ ss1 ss2 _ frame _ _ delivered _ tail ih =>
      intro hM
      have hDel : Stack.deliver_frame (socketUpper tcp udp) s1.stack ss1 frame = ok (st1, ss2) := by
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
theorem pollBeforeEgress_medium_and_isIp {R MB : Usize}
    {D TM UM TE UE B G C O U P Rows Addr : Type}
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {timestamp : time.Instant}
    {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    input.state.ifaceState.stack.link.medium = start.ifaceState.stack.link.medium ∧
    input.isIp = isIpMediumBool start.ifaceState.stack.link.medium ∧
    input.state.ifaceState.stack.link.medium = if input.isIp then .Ip else .Ethernet := by
  unfold pollBeforeEgress at run
  obtain ⟨isIp, hIsIp, run⟩ := Library.bind_ok_inv run
  have hIsIpEq : isIp = isIpMediumBool start.ifaceState.stack.link.medium :=
    Library.ok_inj (hIsIp.symm.trans (stack_is_ip_medium_spec start.ifaceState.stack).1)
  obtain ⟨⟨now, st1⟩, hAdv, run⟩ := Library.bind_ok_inv run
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
        let (received, state, dev, sockets) ←
          iface.ingress.InterfaceOf.receive_frames isIp false driver tcp udp st2 now start.dev ss0
        let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
        ok ⟨⟨state, dev, sockets⟩, now, isIp, received, udpEmpty⟩) = ok input →
      input.state.ifaceState.stack.link.medium = start.ifaceState.stack.link.medium ∧
      input.isIp = isIpMediumBool start.ifaceState.stack.link.medium := by
    intro ss0 hRP
    obtain ⟨⟨_, st3, _, _⟩, hRx, hRP⟩ := Library.bind_ok_inv hRP
    obtain ⟨⟨_, st4, _⟩, hPull, hRP⟩ := Library.bind_ok_inv hRP
    cases Library.ok_inj hRP
    have hMed3 : st3.stack.link.medium = st2.stack.link.medium :=
      receive_frames_keeps_medium driver tcp udp hRx (fun _ => by rw [hMed2]; exact hIsIpEq)
    exact ⟨(pull_phase_keeps_medium tcp udp hPull).trans (hMed3.trans hMed2), hIsIpEq⟩
  have hCore : input.state.ifaceState.stack.link.medium = start.ifaceState.stack.link.medium ∧
      input.isIp = isIpMediumBool start.ifaceState.stack.link.medium := by
    by_cases hGen : (start.sockets.config_gen != gen) = true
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

section LivePrefixMedium

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
variable {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
variable {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
variable {r₁ : Rfc _root_.Link.Calls.Ev B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List _root_.Link.Calls.Ev → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {initial joined : Joined R MB TM UM B G C O U P Rows Addr}

/-- Derive `input.isIp` and the `Rel₁` medium invariant directly from a live
reachable poll state (`PollLiveStateByRows`), `LayerStatesLive` extraction,
`LinkRelShape`, and `pollBeforeEgress`. -/
theorem input_isIp_of_live_prefix
    {Q A : Type}
    {api : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {live : iface.InterfaceOf R MB →
      sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → Control →
      Joined R MB TM UM B G C O U P Rows Addr → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {control : Control} {timestamp : time.Instant}
    {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    (state : PollLiveStateByRows tcp udp api live initial start.ifaceState start.sockets control joined)
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (linkShape : LinkRelShape Rel₁)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    start.ifaceState.stack.link.medium = initial.lower.lower.medium ∧
    input.isIp = isIpMediumBool initial.lower.lower.medium ∧
    ∀ {link : StackDriven.LinkState} {log history},
      Rel₁ link log history → link.medium = if input.isIp then .Ip else .Ethernet := by
  obtain ⟨g₁, h₁, _, _, _, _, _, _, _, hLinkLive, _⟩ := (extract state.prior).unpacked
  have hLinkEq : joined.lower.lower = start.ifaceState.stack.link :=
    congrArg (fun j : Joined R MB TM UM B G C O U P Rows Addr => j.lower.lower) state.related.2
  have hStartMed : start.ifaceState.stack.link.medium = initial.lower.lower.medium := by
    have hInitMed : initial.lower.lower.medium =
        if isIpMediumBool initial.lower.lower.medium then .Ip else .Ethernet :=
      (medium_of_isIpMediumBool (isIp := isIpMediumBool initial.lower.lower.medium) rfl).2.2
    have hJoinedMed : joined.lower.lower.medium =
        if isIpMediumBool initial.lower.lower.medium then .Ip else .Ethernet :=
      linkMedium_of_linkRelShape linkShape bundle.start₁ hInitMed hLinkLive
    rw [← hLinkEq, hJoinedMed]
    exact hInitMed.symm
  obtain ⟨_, hIsIp, _⟩ := pollBeforeEgress_medium_and_isIp run
  have hInputIsIp : input.isIp = isIpMediumBool initial.lower.lower.medium := by
    rw [hIsIp, hStartMed]
  refine ⟨hStartMed, hInputIsIp, ?_⟩
  exact linkMedium_of_linkRelShape linkShape bundle.start₁
    (medium_of_isIpMediumBool hInputIsIp).2.2

end LivePrefixMedium

section ConfiguredActiveHooks

/-! ## Section 2: Configured TCP and UDP active-network hooks -/

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {B₁ U₁ W₁ D₁ B₂ U₂ W₂ D₂ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₄ A₄ : Type}
variable {deviceMtu : U32}
variable {r₁ : Rfc _root_.Link.Calls.Ev B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List _root_.Link.Calls.Ev → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {ipHosts : FictionetSpec.Ip.Host.Whole.Hosts} {ipCfg : fictionet_layer_ip.Config}
variable {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
variable {ct : FictionetSpec.Ip.Host.Whole.State → Prop}
variable {r₂ : Rfc FictionetSpec.Ip.Host.Whole.Ev B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
variable {r₃ : Rfc TcpLayerTopJoin.TcpSettleEv B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
variable {tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
variable {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
variable {cookieKey : Option TcpCookieKey}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {initial : Joined R MB TM UM B G C O U P Rows Addr}
variable {address : Option (Std.Array U8 6#usize)}
variable {linkSources : fictionet_layer_link.Sources}
variable {ports : fictionet_core.entropy.PortSource}
variable {dev₀ dev₀' : D} {now₀ : time.Instant} {s₀ : iface.InterfaceOf R MB}

/-- Construct `TcpActiveNetworkHooks` for the configured poll bundle directly
from `InterfaceOf.new`, `LinkRelShape`, `RowsLawful`, `ExactTxGrant`, and the
initial medium readout (zero hook fields re-listed). -/
theorem configured_tcp_active_network_hooks
    {isIp : Bool}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ (_root_.Link.Calls.linkMaxFrameFor deviceMtu) bk₁ Rel₁ sz₁ sz₁d
      r₂ rd₂ RfcFormIpReading.ipMaxPacketLen bk₂
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct)
      (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
      al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports dev₀ now₀ = ok (some s₀, dev₀'))
    (hInitLink : initial.lower.lower = s₀.stack.link) (hInitIp : initial.lower.upper = s₀.stack.ip)
    (linkShape : LinkRelShape Rel₁)
    (tcpRows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (exactTx : ExactTxGrant driver now) (hIsIp : isIp = isIpMediumBool s₀.stack.link.medium) :
    TcpActiveNetworkHooks driver now tcp udp isIp bundle
      (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS) := by
  have hStart₁ : Rel₁ s₀.stack.link [] [] := hInitLink ▸ bundle.start₁
  have hStart₂ : IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct s₀.stack.ip [] [] :=
    hInitIp ▸ bundle.start₂
  exact
    { rowsLaw := tcpRows, exactTx
      tcpRowsRel := fun hAgree hRel => openResolutionRelWithSettle_of_rowsAgree hAgree hRel
      linkMedium := linkMedium_of_linkRelShape linkShape hStart₁ (medium_of_isIpMediumBool hIsIp).2.2
      ipPayloadFits := fun _ {_ _ _} live => by
        obtain ⟨_, _, _, -, hInv, -, -⟩ := ipInv_of_ipRelHosts live
        exact IpPayloadFitsMtu.of_ipInv hInv
      coherent := fun eth live => linkCoherent_of_linkRelShape linkShape live eth
      bareIpFits := fun _ _ _ _ _ _ _ bare live₁ live₂ =>
        configured_bareIpFits_of_iface_new hNew linkShape hStart₁ hStart₂ live₁ live₂ bare
      bareLinkClock := fun _ _ ready => configured_bareLinkClock ready
      toLowerReady := fun ready => ready.1
      linkBound := configured_linkBound deviceMtu
      tcpMaxPayload := configured_tcpMaxPayload
      ipHeaderBound := configured_ipHeaderBound }

/-- Construct `TcpActiveNetworkHooks` at a `pollBeforeEgress` output from start
medium agreement with `s₀`. -/
theorem configured_tcp_active_network_hooks_of_start_medium
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ (_root_.Link.Calls.linkMaxFrameFor deviceMtu) bk₁ Rel₁ sz₁ sz₁d
      r₂ rd₂ RfcFormIpReading.ipMaxPacketLen bk₂
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct)
      (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
      al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {timestamp : time.Instant} {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports dev₀ now₀ = ok (some s₀, dev₀'))
    (hInitLink : initial.lower.lower = s₀.stack.link) (hInitIp : initial.lower.upper = s₀.stack.ip)
    (linkShape : LinkRelShape Rel₁)
    (tcpRows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (exactTx : ExactTxGrant driver input.now)
    (hStartMed : start.ifaceState.stack.link.medium = s₀.stack.link.medium)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    TcpActiveNetworkHooks driver input.now tcp udp input.isIp bundle
      (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS) :=
  configured_tcp_active_network_hooks hNew hInitLink hInitIp linkShape tcpRows exactTx
    ((pollBeforeEgress_medium_and_isIp run).2.1.trans (congrArg isIpMediumBool hStartMed))

/-- Construct `UdpActiveNetworkHooks` for the configured poll bundle directly
from `InterfaceOf.new`, `LinkRelShape`, `RowsLawful`, `ExactTxGrant`, and the
initial medium readout (zero hook fields re-listed). -/
theorem configured_udp_active_network_hooks
    {isIp : Bool}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ (_root_.Link.Calls.linkMaxFrameFor deviceMtu) bk₁ Rel₁ sz₁ sz₁d
      r₂ rd₂ RfcFormIpReading.ipMaxPacketLen bk₂
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct)
      (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
      al₃ ev₃ r₄ rd₄ Udp.maxLength Rel₄ al₄ ev₄ initial}
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports dev₀ now₀ = ok (some s₀, dev₀'))
    (hInitLink : initial.lower.lower = s₀.stack.link) (hInitIp : initial.lower.upper = s₀.stack.ip)
    (linkShape : LinkRelShape Rel₁)
    (tcpRows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (exactTx : ExactTxGrant driver now) (hIsIp : isIp = isIpMediumBool s₀.stack.link.medium) :
    UdpActiveNetworkHooks driver now bundle isIp
      (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS) := by
  have hStart₁ : Rel₁ s₀.stack.link [] [] := hInitLink ▸ bundle.start₁
  have hStart₂ : IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct s₀.stack.ip [] [] :=
    hInitIp ▸ bundle.start₂
  exact
    { tcpRows, udpRows, exactTx
      linkMedium := linkMedium_of_linkRelShape linkShape hStart₁ (medium_of_isIpMediumBool hIsIp).2.2
      ipPayloadFits := fun _ {_ _ _} live => by
        obtain ⟨_, _, _, -, hInv, -, -⟩ := ipInv_of_ipRelHosts live
        exact IpPayloadFitsMtu.of_ipInv hInv
      coherent := fun eth live => linkCoherent_of_linkRelShape linkShape live eth
      bareIpFits := fun _ _ _ _ _ _ _ bare live₁ live₂ =>
        configured_bareIpFits_of_iface_new hNew linkShape hStart₁ hStart₂ live₁ live₂ bare
      bareLinkClock := fun _ _ ready => configured_bareLinkClock ready
      toLowerReady := fun ready => ready.1
      frameBound := configured_udp_frameBound
      ipHeaderBound := configured_ipHeaderBound }

/-- Construct `UdpActiveNetworkHooks` at a `pollBeforeEgress` output from start
medium agreement with `s₀`. -/
theorem configured_udp_active_network_hooks_of_start_medium
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ (_root_.Link.Calls.linkMaxFrameFor deviceMtu) bk₁ Rel₁ sz₁ sz₁d
      r₂ rd₂ RfcFormIpReading.ipMaxPacketLen bk₂
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct)
      (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
      al₃ ev₃ r₄ rd₄ Udp.maxLength Rel₄ al₄ ev₄ initial}
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {timestamp : time.Instant} {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports dev₀ now₀ = ok (some s₀, dev₀'))
    (hInitLink : initial.lower.lower = s₀.stack.link) (hInitIp : initial.lower.upper = s₀.stack.ip)
    (linkShape : LinkRelShape Rel₁)
    (tcpRows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (exactTx : ExactTxGrant driver input.now)
    (hStartMed : start.ifaceState.stack.link.medium = s₀.stack.link.medium)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    UdpActiveNetworkHooks driver input.now bundle input.isIp
      (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS) :=
  configured_udp_active_network_hooks hNew hInitLink hInitIp linkShape tcpRows udpRows exactTx
    ((pollBeforeEgress_medium_and_isIp run).2.1.trans (congrArg isIpMediumBool hStartMed))

/-- Construct both `TcpActiveNetworkHooks` and `UdpActiveNetworkHooks` directly
from a live poll start (`PollLiveStateByRows`) and `pollBeforeEgress`, deriving
the input medium from `extract` and `LinkRelShape` with zero explicit medium
hypothesis and only external row-store and device-grant parameters. -/
theorem configured_active_network_hooks_of_live_prefix
    {Q A : Type} {api : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {live : iface.InterfaceOf R MB → sockets.SocketSet TM UM TE B G C O UE U P Rows Addr →
      Control → Joined R MB TM UM B G C O U P Rows Addr → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ (_root_.Link.Calls.linkMaxFrameFor deviceMtu) bk₁ Rel₁ sz₁ sz₁d
      r₂ rd₂ RfcFormIpReading.ipMaxPacketLen bk₂
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct)
      (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
      al₃ ev₃ r₄ rd₄ Udp.maxLength Rel₄ al₄ ev₄ initial}
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {control : Control} {joined : Joined R MB TM UM B G C O U P Rows Addr}
    {timestamp : time.Instant} {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    (extract : ∀ {final}, PollReach tcp udp api initial final → LayerStatesLive bundle final)
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports dev₀ now₀ = ok (some s₀, dev₀'))
    (hInitLink : initial.lower.lower = s₀.stack.link) (hInitIp : initial.lower.upper = s₀.stack.ip)
    (linkShape : LinkRelShape Rel₁)
    (tcpRows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (exactTx : ExactTxGrant driver input.now)
    (state : PollLiveStateByRows tcp udp api live initial start.ifaceState start.sockets control joined)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    TcpActiveNetworkHooks driver input.now tcp udp input.isIp bundle
      (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS) ∧
    UdpActiveNetworkHooks driver input.now bundle input.isIp
      (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS) := by
  obtain ⟨-, hInputIsIp, -⟩ := input_isIp_of_live_prefix state extract linkShape run
  have hIsIp : input.isIp = isIpMediumBool s₀.stack.link.medium := by rw [hInputIsIp, hInitLink]
  exact ⟨configured_tcp_active_network_hooks hNew hInitLink hInitIp linkShape tcpRows exactTx hIsIp,
    configured_udp_active_network_hooks hNew hInitLink hInitIp linkShape tcpRows udpRows exactTx hIsIp⟩

/-- Direct consumer compatibility check: feeds `configured_active_network_hooks_of_live_prefix`
straight into `PollStepReceiptsOf.of_bounded_configured_scheduled_network` with
only the external row-store, entry-slice, and device-grant contracts. -/
def configured_poll_step_receipts_of_native_hooks
    {rd₄' : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
    {Rel₄' : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ (_root_.Link.Calls.linkMaxFrameFor deviceMtu) bk₁ Rel₁ sz₁ sz₁d
      r₂ rd₂ RfcFormIpReading.ipMaxPacketLen bk₂
      (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct)
      (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey deviceMtu)
      al₃ ev₃ r₄ rd₄' Udp.maxLength Rel₄' al₄ ev₄ initial}
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports dev₀ now₀ = ok (some s₀, dev₀'))
    (hInitLink : initial.lower.lower = s₀.stack.link) (hInitIp : initial.lower.upper = s₀.stack.ip)
    (linkShape : LinkRelShape Rel₁)
    (tcpRows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (exactTx : ∀ ts, ExactTxGrant driver ts)
    (extract : ∀ {joined}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial joined →
      LayerStatesLive bundle joined) :
    PollStepReceiptsOf driver tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (fun s sockets _ joined => PrefixUdp.socketReady udp sockets ∧
        NetworkReadyHistory Rel₁ (IpLayerTop.IpRelHosts (ipMem R MB) ipHosts ipCfg e4 g4 g6 ct)
          (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS)
          s.stack joined.lower) :=
  PollStepReceiptsOf.of_bounded_configured_scheduled_network tcpRows udpRows entries extract
    (fun state run => configured_active_network_hooks_of_live_prefix extract hNew hInitLink hInitIp
      linkShape tcpRows udpRows (exactTx _) state run)

end ConfiguredActiveHooks

#print axioms configured_linkBound
#print axioms configured_tcpMaxPayload
#print axioms configured_ipHeaderBound
#print axioms configured_udp_frameBound
#print axioms configured_bareLinkClock
#print axioms iface_new_device_mtu_eq_ip_mtu
#print axioms configured_bareIpFits_of_iface_new
#print axioms linkCoherent_of_linkConfigRel
#print axioms ipInv_of_ipConfigRel_stable
#print axioms medium_of_isIpMediumBool
#print axioms pollBeforeEgress_medium_and_isIp
#print axioms input_isIp_of_live_prefix
#print axioms configured_tcp_active_network_hooks
#print axioms configured_tcp_active_network_hooks_of_start_medium
#print axioms configured_udp_active_network_hooks
#print axioms configured_udp_active_network_hooks_of_start_medium
#print axioms configured_active_network_hooks_of_live_prefix
#print axioms configured_poll_step_receipts_of_native_hooks

end StackGlue.Poll
