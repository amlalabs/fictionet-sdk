import StackProofs.Top.Glue.PollPublicRouteLifecycleRoutes
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedBatch

/-! # Route-capable staged batch laws and prefix building blocks

Replaces `EmptySixFitBatchLaws`'s empty-route commit field with the general
`IpConfigureCommitStep` (supporting arbitrary nonempty IPv4/IPv6 static routes
and IPv6 address tables) together with `ipCommitReadback` for exact native
post-commit route/address readbacks, and carries `InstalledContextRoutes s` and
`s.changed = false` in `AdmittedRouteLifecycleStagedLive`. -/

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

section RouteLifecycleStagedBatch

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

/-- Route-capable native batch laws with general (nonempty-route) IP
configuration commit (`IpConfigureCommitStep`), live IP commit-readback
witnesses, staged link clock laws, and socket-aware UDP synchronization. -/
structure RouteLifecycleBatchLaws
    (R MB : Usize) (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) (allowTcp : Bool)
    (Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop)
    (Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop)
    (Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop)
    (Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List UdpPullHistoryItem → Prop)
    (socketPred : Socks → Prop) where
  event : Bool → E₂
  ipAcquire : IpAcquireStep
    (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
      fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip
        (acquiringEnabled link.medium active))
    (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
    event RfcFormIpReading.IpCall.acquiring Rel₂
  ipConfigure : IpConfigureCommitStep (R := R) (MB := MB) Rel₂
  ipCommitReadback : ∀ {ip log history}, Rel₂ ip log history →
    IpNativeLiveBounds ip ∧ ∃ frames, IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp frames
  linkLaws : LinkStagedClockLaws R MB Rel₁
  udpSyncBatch : StagedUdpSyncBatchStepWhenSocket (R := R) (MB := MB) tcp udp
    (fun st ss => StackUdpSourcesValid st ∧ socketPred ss) Rel₄
  fixedTcp : allowTcp = false → ∀ {state log history}, Rel₃ state log history → state.device_mtu = deviceMtu
  tcpSync : allowTcp = true → TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
    (fun state history => ∃ log, Rel₃ state log history)

/-- Helper adapter with trivial IP and UDP relations for reusing
`native_socket_sync_rows_and_component_history` on TCP and reachability. -/
def RouteLifecycleBatchLaws.toTcpReachSyncLaws
    {deviceMtu : U32} {allowTcp : Bool} {socketPred : Socks → Prop}
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ socketPred) :
    NativeConfigBatchLaws (E₂ := Unit) (E₄ := Unit) R MB tcp udp deviceMtu allowTcp Rel₁
      (fun _ _ _ => True) Rel₃ (fun _ _ _ => True) StackUdpSourcesValid where
  event _ := ()
  ipAcquire link ip _ _ active _ := by
    refine ⟨{ ip with host := { ip.host with
      acquiring4 := if acquiringEnabled link.medium active then .OnLink else .No } }, ?_, trivial⟩
    dsimp only; unfold fictionet_layer_ip.Ip.set_acquiring4
    cases acquiringEnabled link.medium active <;> rfl
  ipConfigure _ _ := ⟨[], trivial⟩
  linkLaws := laws.linkLaws
  udpSyncBatch _ _ _ _ _ := ⟨[], [], trivial⟩
  fixedTcp := laws.fixedTcp
  tcpSync := laws.tcpSync

/-- Poll-boundary live predicate for route-capable lifecycles, carrying
`socketPred ss` alongside `AdmittedNativePollLive`. -/
def AdmittedRouteLifecyclePollLive
    {bundleInitial : Layers} {deviceMtu : U32}
    (bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial)
    (socketPred : Socks → Prop)
    (s : iface.InterfaceOf R MB) (ss : Socks) (c : Control) (j : Layers) : Prop :=
  AdmittedNativePollLive bundle deviceMtu s ss c j ∧ socketPred ss

/-- Staged live predicate preserved across accepted nonempty-route
`InterfaceOf.configure`, refused `InterfaceOf.configure`, and public
`InterfaceOf.poll` calls. -/
def AdmittedRouteLifecycleStagedLive
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial : Layers} {deviceMtu : U32}
    (bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard)
    (linkLaws : LinkStagedClockLaws R MB Rel₁)
    (socketPred : Socks → Prop)
    (s : iface.InterfaceOf R MB) (ss : Socks) (_ : Control) (j : Layers) : Prop :=
  AdmittedNativePollReady udp s ss ∧ s.cx.device_ip_mtu = deviceMtu ∧
    socketPred ss ∧ AdmittedStagedOuter bundle linkLaws s.stack j

theorem AdmittedRouteLifecyclePollLive.toStaged
    {bundleInitial : Layers} {deviceMtu : U32} {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {c : Control} {j : Layers}
    (h : AdmittedRouteLifecyclePollLive bundle socketPred s ss c j) :
    AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred s ss c j :=
  ⟨h.1.1, h.1.2.1, h.2, Or.inl h.1.2.2⟩

theorem routeLifecycle_staged_outer_stack_configure
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial : Layers} {deviceMtu : U32} {allowTcp : Bool} {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {pre : Layers}
    (hLinkEq : pre.lower.lower = before.link) (hIpEq : pre.lower.upper = before.ip)
    (hClk : before.link.now.val ≤ before.last_now.val)
    (hcfg : Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (st : AdmittedStagedOuter bundle laws.linkLaws before pre) :
    AdmittedStagedOuter bundle laws.linkLaws out
      { pre with lower := { pre.lower with lower := out.link, upper := out.ip } } := by
  obtain ⟨t₀, ht₀, H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁, hL⟩, ⟨g₂, hI⟩, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩ :=
    AdmittedStagedOuter.to_stage st hLinkEq hClk
  rw [hLinkEq] at hL; rw [hIpEq] at hI
  obtain ⟨t₁, es₁, ht₁, hL'⟩ := laws.linkLaws.configure_batch hL ht₀ hClk hcfg
  obtain ⟨es₂, hI'⟩ := laws.ipConfigure hI hcfg
  exact Or.inr ⟨t₁, ht₁, H, hNet, hTrans,
    ⟨hC', ⟨h₁, h₂, ⟨g₁ ++ es₁, hL'⟩, ⟨g₂ ++ es₂, hI'⟩, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩

theorem routeLifecycle_staged_outer_set_acquiring4
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial : Layers} {deviceMtu : U32} {allowTcp : Bool} {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    {before after : Stack R MB} {active : Bool} {pre : Layers}
    (hLinkEq : pre.lower.lower = before.link) (hIpEq : pre.lower.upper = before.ip)
    (hClk : before.link.now.val ≤ before.last_now.val)
    (hrun : Stack.set_acquiring4 before active = ok after)
    (st : AdmittedStagedOuter bundle laws.linkLaws before pre) :
    AdmittedStagedOuter bundle laws.linkLaws after
      { pre with lower := { pre.lower with upper := after.ip } } := by
  have hEqIp : fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) before.ip
      (acquiringEnabled before.link.medium active) = ok after.ip ∧
      after.link = before.link ∧ after.last_now = before.last_now := by
    unfold Stack.set_acquiring4 at hrun
    cases hmed : before.link.medium with
    | Ethernet =>
      simp only [hmed, acquiringEnabled, Bool.and_true] at hrun ⊢
      obtain ⟨ip', hip, hrun⟩ := Library.bind_ok_inv hrun
      cases Library.ok_inj hrun; exact ⟨hip, rfl, rfl⟩
    | Ip =>
      simp only [hmed, acquiringEnabled, Bool.and_false] at hrun ⊢
      obtain ⟨ip', hip, hrun⟩ := Library.bind_ok_inv hrun
      cases Library.ok_inj hrun; exact ⟨hip, rfl, rfl⟩
  obtain ⟨hSetIp, _, hLastAfter⟩ := hEqIp
  obtain ⟨t₀, ht₀, H, hOuter⟩ := AdmittedStagedOuter.to_stage st hLinkEq hClk
  refine Or.inr ⟨t₀, hLastAfter.symm ▸ ht₀, H, ?_⟩
  exact chain_outer_ip_routes_step (ci := ipLessonCall) (ai := ipLessonAnswer)
    (oq := some (RfcFormIpReading.IpCall.acquiring (acquiringEnabled before.link.medium active)))
    (fun _ hq => by cases hq; rfl) hOuter (fun h₂ ⟨g₂, hI⟩ => by
      rw [hIpEq] at hI
      obtain ⟨ip', hSet', hI'⟩ := laws.ipAcquire before.link before.ip g₂ h₂ active hI
      cases Library.ok_inj (hSetIp.symm.trans hSet')
      exact ⟨g₂ ++ [laws.event (acquiringEnabled before.link.medium active)], hI'⟩)

theorem routeLifecycle_staged_outer_sync_sockets_slow
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (tcpRows : RowsLawful TcpRows)
    {s : iface.InterfaceOf R MB} {ss next : Socks} {control : Control}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ready : AdmittedNativePollReady udp s ss)
    (hSock : socketPred ss)
    (contextMtu : allowTcp = false → s.cx.device_ip_mtu = deviceMtu)
    (st : AdmittedStagedOuter bundle laws.linkLaws s.stack joined)
    (ran : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok next) :
    ∃ final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows s next control final ∧
      AdmittedStagedOuter bundle laws.linkLaws s.stack final := by
  have admission : allowTcp = true ∨ s.cx.device_ip_mtu = ss.tcp.host.device_mtu := by
    cases hAllow : allowTcp with
    | true => exact Or.inl rfl
    | false =>
      right
      have live : ∃ g₃ h₃, Rel₃ joined.upper.first g₃ h₃ := by
        rcases st with stable | ⟨_, _, staged⟩
        · obtain ⟨_, _, _, _, ⟨_, _, ⟨log, tcpLive⟩, _, _⟩, _⟩ := stable; exact ⟨log, _, tcpLive⟩
        · obtain ⟨_, _, _, _, ⟨_, _, ⟨log, tcpLive⟩, _, _⟩, _⟩ := staged; exact ⟨log, _, tcpLive⟩
      obtain ⟨_, _, hRel₃⟩ := live
      have hMtuJoined : joined.upper.first.device_mtu = deviceMtu := laws.fixedTcp hAllow hRel₃
      have hMtuEq : joined.upper.first.device_mtu = ss.tcp.host.device_mtu :=
        congrArg (fun j : Layers => j.upper.first.device_mtu) related.2
      exact (contextMtu hAllow).trans (hMtuJoined.symm.trans hMtuEq)
  obtain ⟨t, u, reach, rows, tcpStep, _⟩ :=
    native_socket_sync_rows_and_component_history laws.toTcpReachSyncLaws tcpRows
      (fun rel => bundle.m₃.unblocked rel) prior related ready.lowerReady ready.socketsReady
      ready.udpSources admission ran
  have hUdpBefore : joined.upper.second = ss.udp.udp := by rw [related.2]; rfl
  have hUdpAfter : u = next.udp.udp := congrArg (fun j : Layers => j.upper.second) rows.2
  have udpStep : ∀ {h₄}, (∃ l, Rel₄ joined.upper.second l h₄) →
      ∃ reports, ∃ l', Rel₄ u l' (h₄ ++ pullHistoryOfReports reports) := by
    intro h₄ hRel₄
    rw [hUdpBefore] at hRel₄; rw [hUdpAfter]
    exact laws.udpSyncBatch ready.lowerReady ready.socketsReady ⟨ready.udpSources, hSock⟩ hRel₄ ran
  refine ⟨_, reach, rows, ?_⟩
  rcases st with ⟨H, hChain⟩ | ⟨t₀, ht₀, H, hChain⟩
  · exact Or.inl (chainInv_upper_reports_step hChain tcpStep udpStep)
  · exact Or.inr ⟨t₀, ht₀, chainInv_upper_reports_step hChain tcpStep udpStep⟩

theorem routeLifecycle_staged_outer_prepare_bootstrap
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    {s : iface.InterfaceOf R MB} {ss next : Socks} {control : Control} {active : Bool}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ready : AdmittedNativePollReady udp s ss)
    (hSock : socketPred ss)
    (contextMtu : allowTcp = false → s.cx.device_ip_mtu = deviceMtu)
    (st : AdmittedStagedOuter bundle laws.linkLaws s.stack joined)
    (ran : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp s ss = ok (active, next)) :
    ∃ final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows s next control final ∧
      PrefixUdp.socketReady udp next ∧
      facade.has_aux_flag next.config_gen = ok active ∧
      next.tcp.host.too_big = ss.tcp.host.too_big ∧
      next.udp.udp.too_big = ss.udp.udp.too_big ∧
      next.udp.count = ss.udp.count ∧
      AdmittedStagedOuter bundle laws.linkLaws s.stack final := by
  have hCount := prepare_sockets_bootstrap_keeps_udp_count udpRows ready.socketsReady ran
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
      AdmittedStagedOuter bundle laws.linkLaws s.stack joined' := by
    cases needs with
    | false =>
      cases Library.ok_inj synced
      exact ⟨joined, prior, related, ready.socketsReady, rfl, rfl, st⟩
    | true =>
      obtain ⟨joined', reached, byRows, st'⟩ :=
        routeLifecycle_staged_outer_sync_sockets_slow laws tcpRows prior related ready hSock contextMtu st synced
      obtain ⟨ready', count, _, _, udpNotice, tcpNotice, _, _⟩ := sync_socket_fields udpRows ready.socketsReady synced
      have hReadyMid : PrefixUdp.socketReady udp middle := by
        unfold PrefixUdp.socketReady; rw [count]; exact ready'
      exact ⟨joined', reached, byRows, hReadyMid, tcpNotice, udpNotice, st'⟩
  obtain ⟨joined', reached, byRows, ready', tcpNotice, udpNotice, st'⟩ := kept
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at ran
  obtain ⟨bit, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨gen, set, flag⟩ := has_aux_flag_aux_gen_set middle.config_gen bit
  rw [set, Std.bind_ok] at ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  exact ⟨joined', reached, byRows, ready', flag, tcpNotice, udpNotice, hCount, st'⟩

end RouteLifecycleStagedBatch

#print axioms AdmittedRouteLifecyclePollLive.toStaged
#print axioms routeLifecycle_staged_outer_stack_configure
#print axioms routeLifecycle_staged_outer_set_acquiring4
#print axioms routeLifecycle_staged_outer_sync_sockets_slow
#print axioms routeLifecycle_staged_outer_prepare_bootstrap

end StackGlue.Poll
