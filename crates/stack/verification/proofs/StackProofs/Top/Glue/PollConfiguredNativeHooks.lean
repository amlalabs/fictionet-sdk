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
import StackProofs.Effect.Iface.RoutesDue

/-! Derived static hook premises (`TcpActiveNetworkHooks`, `UdpActiveNetworkHooks`)
and unconditional `pollBeforeEgress` medium preservation for configured poll
egress, discharging every packet-size bound, clock bound, IP invariant,
and row-agreement transfer directly from constructor facts without re-listing hook fields. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls Machines.Storage
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section DerivedBoundsAndRelations

/-! ## Section 1: Packet-size, clock, IP, and `pollBeforeEgress` medium lemmas -/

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
        (deliver_frame_keeps_fields (socketUpper tcp udp) hDel).2.2.2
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
#print axioms ipInv_of_ipConfigRel_stable
#print axioms medium_of_isIpMediumBool
#print axioms pollBeforeEgress_medium_and_isIp

end StackGlue.Poll
