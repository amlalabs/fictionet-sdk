import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveSpec
import StackProofs.Top.Glue.PollAdmittedClockNativePrefix
import StackProofs.Top.Glue.PollAdmittedClockNativeGrantHeadline

/-! # Empty-route native prefix, configure step, and poll-sequence replay

Replaces the unguarded `IpConfigureCommitStep` field of `NativeConfigBatchLaws`
with `IpConfigureEmptyCommitStep`, carrying `EmptyContextRoutes s.cx` alongside
`AdmittedNativePollLive` / `AdmittedStagedOuter`:
1. `EmptyRouteConfigBatchLaws` and `AdmittedNativeEmptyRoutesStagedLive` /
   `AdmittedNativeEmptyRoutesPollLive`.
2. Staged prefix replays (`emptyRoutes_staged_outer_stack_configure`,
   `emptyRoutes_staged_outer_set_acquiring4`, `emptyRoutes_staged_outer_sync_sockets_slow`,
   `emptyRoutes_staged_outer_prepare_bootstrap`, `emptyRoutes_staged_outer_receive_frames`,
   `emptyRoutes_staged_outer_pull_phase`, `emptyRoutes_prefix_advance_and_routes`,
   `emptyRoutes_poll_before_egress_native`) reusing `admitted_staged_outer_drain_link_up`,
   `admitted_staged_outer_pull_transports`, and `native_socket_sync_rows_and_component_history`.
3. `emptyRoutes_iface_configure_step`: completed empty-route `InterfaceOf.configure`
   (and rejected `false` returns) preserve `AdmittedNativeEmptyRoutesStagedLive`,
   `EmptyContextRoutes`, `PollReach`, `RelatedByRows`, and `AdmittedStagedOuter`.
   Used by the prefix, configure, and public poll sequence replay modules. -/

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

section EmptyRoutesStagedPrefix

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

/-- Native batch laws with empty-route IP configuration commit (`IpConfigureEmptyCommitStep`). -/
structure EmptyRouteConfigBatchLaws
    (R MB : Usize) (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) (allowTcp : Bool)
    (Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop)
    (Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop)
    (Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop)
    (Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List UdpPullHistoryItem → Prop)
    (sourceReady : Stack R MB → Prop := fun _ => True) where
  event : Bool → E₂
  ipAcquire : IpAcquireStep
    (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
      fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip
        (acquiringEnabled link.medium active))
    (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
    event RfcFormIpReading.IpCall.acquiring Rel₂
  ipConfigureEmpty : IpConfigureEmptyCommitStep (R := R) (MB := MB) Rel₂
  linkLaws : LinkStagedClockLaws R MB Rel₁
  udpSyncBatch : StagedUdpSyncBatchStepWhen tcp udp sourceReady Rel₄
  fixedTcp : allowTcp = false → ∀ {state log history}, Rel₃ state log history → state.device_mtu = deviceMtu
  tcpSync : allowTcp = true → TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
    (fun state history => ∃ log, Rel₃ state log history)

/-- Adapter supplying a `NativeConfigBatchLaws` with a trivial IP relation for
transport-only sync lemmas (`native_socket_sync_rows_and_component_history`). -/
def EmptyRouteConfigBatchLaws.toTransportSyncLaws
    {deviceMtu : U32} {allowTcp : Bool} {sourceReady : Stack R MB → Prop}
    (laws : EmptyRouteConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ sourceReady) :
    NativeConfigBatchLaws (E₂ := Unit) R MB tcp udp deviceMtu allowTcp Rel₁
      (fun _ _ _ => True) Rel₃ Rel₄ sourceReady where
  event _ := ()
  ipAcquire link ip _ _ active _ := by
    refine ⟨{ ip with host := { ip.host with
      acquiring4 := if acquiringEnabled link.medium active then .OnLink else .No } }, ?_, trivial⟩
    dsimp only
    unfold fictionet_layer_ip.Ip.set_acquiring4
    cases acquiringEnabled link.medium active <;> rfl
  ipConfigure _ _ := ⟨[], trivial⟩
  linkLaws := laws.linkLaws
  udpSyncBatch := laws.udpSyncBatch
  fixedTcp := laws.fixedTcp
  tcpSync := laws.tcpSync

/-- Admitted poll-boundary live predicate carrying `EmptyContextRoutes s.cx`. -/
def AdmittedNativeEmptyRoutesPollLive
    {bundleInitial : Layers} {deviceMtu : U32}
    (bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial)
    (s : iface.InterfaceOf R MB) (ss : Socks) (c : Control) (j : Layers) : Prop :=
  AdmittedNativePollLive bundle deviceMtu s ss c j ∧ EmptyContextRoutes s.cx

/-- Staged live predicate preserved across both completed empty-route
`InterfaceOf.configure` calls and public `InterfaceOf.poll` calls. -/
def AdmittedNativeEmptyRoutesStagedLive
    {bundleInitial : Layers} {deviceMtu : U32}
    (bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial)
    (linkLaws : LinkStagedClockLaws R MB Rel₁)
    (s : iface.InterfaceOf R MB) (ss : Socks) (_ : Control) (j : Layers) : Prop :=
  AdmittedNativePollReady udp s ss ∧ s.cx.device_ip_mtu = deviceMtu ∧
    EmptyContextRoutes s.cx ∧ AdmittedStagedOuter bundle linkLaws s.stack j

theorem AdmittedNativeEmptyRoutesPollLive.toStaged
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {c : Control} {j : Layers}
    (h : AdmittedNativeEmptyRoutesPollLive bundle s ss c j) :
    AdmittedNativeEmptyRoutesStagedLive bundle linkLaws s ss c j :=
  ⟨h.1.1, h.1.2.1, h.2, Or.inl h.1.2.2⟩

theorem emptyRoutes_staged_outer_ip_live
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {stack : Stack R MB} {joined : Layers}
    (staged : AdmittedStagedOuter bundle linkLaws stack joined)
    (ipEq : joined.lower.upper = stack.ip) :
    ∃ log history, Rel₂ stack.ip log history := by
  rcases staged with stable | ⟨_, _, stable⟩
  · obtain ⟨_, _, _, ⟨_, ⟨_, _, _, ⟨log, atIp⟩, _⟩, _⟩, _, _⟩ := stable
    exact ⟨log, _, ipEq ▸ atIp⟩
  · obtain ⟨_, _, _, ⟨_, ⟨_, _, _, ⟨log, atIp⟩, _⟩, _⟩, _, _⟩ := stable
    exact ⟨log, _, ipEq ▸ atIp⟩

theorem emptyRoutes_staged_outer_stack_configure
    {bundleInitial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : EmptyRouteConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    {pre : Layers}
    (hLinkEq : pre.lower.lower = before.link) (hIpEq : pre.lower.upper = before.ip)
    (hClk : before.link.now.val ≤ before.last_now.val)
    (hEmpty : EmptyRouting routing)
    (hcfg : Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (st : AdmittedStagedOuter bundle laws.linkLaws before pre) :
    AdmittedStagedOuter bundle laws.linkLaws out
      { pre with lower := { pre.lower with lower := out.link, upper := out.ip } } := by
  obtain ⟨t₀, ht₀, H, hNet, hTrans, ⟨hC', ⟨h₁, h₂, ⟨g₁, hL⟩, ⟨g₂, hI⟩, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩ :=
    AdmittedStagedOuter.to_stage st hLinkEq hClk
  rw [hLinkEq] at hL
  rw [hIpEq] at hI
  obtain ⟨t₁, es₁, ht₁, hL'⟩ := laws.linkLaws.configure_batch hL ht₀ hClk hcfg
  obtain ⟨es₂, hI'⟩ := laws.ipConfigureEmpty hI hEmpty hcfg
  exact Or.inr ⟨t₁, ht₁, H, hNet, hTrans,
    ⟨hC', ⟨h₁, h₂, ⟨g₁ ++ es₁, hL'⟩, ⟨g₂ ++ es₂, hI'⟩, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩

theorem emptyRoutes_staged_outer_set_acquiring4
    {bundleInitial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : EmptyRouteConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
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
      cases Library.ok_inj hrun
      exact ⟨hip, rfl, rfl⟩
    | Ip =>
      simp only [hmed, acquiringEnabled, Bool.and_false] at hrun ⊢
      obtain ⟨ip', hip, hrun⟩ := Library.bind_ok_inv hrun
      cases Library.ok_inj hrun
      exact ⟨hip, rfl, rfl⟩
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

theorem emptyRoutes_staged_outer_sync_sockets_slow
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : EmptyRouteConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    (tcpRows : RowsLawful TcpRows)
    {s : iface.InterfaceOf R MB} {ss next : Socks} {control : Control}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ready : AdmittedNativePollReady udp s ss)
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
        · obtain ⟨_, _, _, _, ⟨_, _, ⟨log, tcpLive⟩, _, _⟩, _⟩ := stable
          exact ⟨log, _, tcpLive⟩
        · obtain ⟨_, _, _, _, ⟨_, _, ⟨log, tcpLive⟩, _, _⟩, _⟩ := staged
          exact ⟨log, _, tcpLive⟩
      obtain ⟨_, _, hRel₃⟩ := live
      have hMtuJoined : joined.upper.first.device_mtu = deviceMtu := laws.fixedTcp hAllow hRel₃
      have hMtuEq : joined.upper.first.device_mtu = ss.tcp.host.device_mtu :=
        congrArg (fun j : Layers => j.upper.first.device_mtu) related.2
      exact (contextMtu hAllow).trans (hMtuJoined.symm.trans hMtuEq)
  obtain ⟨_, _, reach, rows, tcpStep, udpStep⟩ :=
    native_socket_sync_rows_and_component_history laws.toTransportSyncLaws tcpRows
      (fun rel => bundle.m₃.unblocked rel) prior related ready.lowerReady ready.socketsReady
      ready.udpSources admission ran
  refine ⟨_, reach, rows, ?_⟩
  rcases st with ⟨H, hChain⟩ | ⟨t₀, ht₀, H, hChain⟩
  · exact Or.inl (chainInv_upper_reports_step hChain tcpStep udpStep)
  · exact Or.inr ⟨t₀, ht₀, chainInv_upper_reports_step hChain tcpStep udpStep⟩

theorem emptyRoutes_staged_outer_prepare_bootstrap
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : EmptyRouteConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    {s : iface.InterfaceOf R MB} {ss next : Socks} {control : Control} {active : Bool}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ready : AdmittedNativePollReady udp s ss)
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
      AdmittedStagedOuter bundle laws.linkLaws s.stack final := by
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
        emptyRoutes_staged_outer_sync_sockets_slow laws tcpRows prior related ready contextMtu st synced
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
  exact ⟨joined', reached, byRows, ready', flag, tcpNotice, udpNotice, st'⟩

private theorem emptyRoutes_ceiling_of_arrive_run
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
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

theorem emptyRoutes_staged_outer_receive_frames
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {isIp acquiring : Bool} {tick : time.Instant}
    {s next : iface.InterfaceOf R MB} {before after : Socks} {d d' : D}
    {received : Bool} {control : Control}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (linkLaws : LinkStagedClockLaws R MB Rel₁)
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
    (st : AdmittedStagedOuter bundle linkLaws s.stack joined)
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
      AdmittedStagedOuter bundle linkLaws next.stack final := by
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
    rw [related.2]; exact ready.lowerReady.ipClock
  have hSt' : AdmittedStagedOuter bundle linkLaws next.stack final := by
    cases joinedRun with
    | nil =>
      rcases st with hOut | ⟨t₀, ht₀, hClk⟩
      · exact Or.inl hOut
      · exact Or.inr ⟨t₀, by rw [clockEq]; exact ht₀, hClk⟩
    | @cons _ j₁ _ frame rest answer step tail =>
      left
      rcases st with hOut | ⟨t₀, ht₀, hClk⟩
      · have ceiling := OuterChainInvAtIpCeiling.of_outer_of_cap hOut ipClock cap
        exact (emptyRoutes_ceiling_of_arrive_run cap ceiling (.cons step tail)).to_outer
      · have hOuterT := AdmittedOuterChainInvAtLinkStage.at_target hClk
        obtain ⟨_, _, _, ⟨_, ⟨_, _, ⟨_, hL⟩, _, _, _⟩, _⟩, _, _⟩ := hClk
        have hCallEq : Machines.callNow s.stack.last_now = s.stack.last_now :=
          (callNow_eq_of_le_max_instant_ms ready.lastNowLeMax).2
        have hArrEq := linkLaws.arrive_bridge { bytes := frame } hL (by rw [hCallEq]; exact ht₀)
        have stepT : StackGlue.ifaceArrive Tcp Udp R MB (joinedWithLinkStage linkLaws joined t₀)
            s.stack.last_now { bytes := frame } = ok (answer, j₁) := by
          dsimp only [joinedWithLinkStage]
          rw [← ifaceArrive_eq_of_linkArrive_eq (tcp := tcp) (udp := udp) hArrEq]
          exact step
        have ceiling := OuterChainInvAtIpCeiling.of_outer_of_cap hOuterT ipClock cap
        exact (emptyRoutes_ceiling_of_arrive_run cap ceiling (.cons stepT tail)).to_outer
  exact ⟨frames, control', final, trace, by simpa only [Bool.false_or] using flag,
    hReach, kept, quietTcp, quietUdp, networkPending, transportPending,
    nowEq, contextEq, changedEq, clockEq, turnEq, mediumAfter, nativeAfter, hSt'⟩

theorem emptyRoutes_staged_outer_pull_phase
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : EmptyRouteConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s next : iface.InterfaceOf R MB} {ss after : Socks} {control : Control} {udpEmpty : Bool}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ready : AdmittedNativePollReady udp s ss)
    (contextMtu : allowTcp = false → s.cx.device_ip_mtu = deviceMtu)
    (st : AdmittedStagedOuter bundle laws.linkLaws s.stack joined)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ran : iface.InterfaceOf.pull_phase tcp udp s ss = ok (udpEmpty, next, after)) :
    ∃ final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows next after control final ∧
      AdmittedNativePollReady udp next after ∧
      next.now = s.now ∧ next.cx = s.cx ∧ next.changed = s.changed ∧
      next.stack.last_now = s.stack.last_now ∧ next.stack.turn = s.stack.turn ∧
      next.stack.link.medium = s.stack.link.medium ∧
      next.stack.link_due.val = min next.stack.link.due.val next.stack.link.arp_due.val ∧
      after.tcp.host.reports_owed = false ∧
      after.tcp.host.too_big = ss.tcp.host.too_big ∧ after.udp.udp.too_big = ss.udp.udp.too_big ∧
      (udpEmpty = true →
        after.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp after.udp = ok false) ∧
      AdmittedStagedOuter bundle laws.linkLaws next.stack final := by
  have readyAfter := PrefixUdp.pull_phase_ready udpRows entries ready.socketsReady ran
  have readyStackAfter := (pull_phase_keeps_ready tcp udp ran ready.lowerReady).1
  have native := ran
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, stack, middle⟩, maintained, _⟩ := Library.bind_ok_inv native
  have medium := maintenance_keeps_medium tcp udp (self := s) maintained
  have maintStep : ∃ reached,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial reached ∧
      RelatedByRows TcpRows { s with stack := stack } middle control reached ∧
      stack.last_now = s.stack.last_now ∧ stack.turn = s.stack.turn ∧
      StackUdpSourcesValid stack ∧
      middle.tcp.host.reports_owed = false ∧
      middle.tcp.host.too_big = ss.tcp.host.too_big ∧
      middle.udp.udp.too_big = ss.udp.udp.too_big ∧
      (middle.udp_quiet = true →
        middle.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp middle.udp = ok false) ∧
      AdmittedStagedOuter bundle laws.linkLaws stack reached := by
    have mEq := maintained
    rw [poll_maintenance_now_eq] at mEq
    obtain ⟨⟨lower, afterLink⟩, drain, mEq⟩ := Library.bind_ok_inv mEq
    obtain ⟨afterPull, pulled, mEq⟩ := Library.bind_ok_inv mEq
    obtain ⟨⟨_, synced⟩, syncedRun, mEq⟩ := Library.bind_ok_inv mEq
    have result := Library.ok_inj mEq
    simp only [Prod.mk.injEq] at result
    obtain ⟨rfl, rfl, rfl⟩ := result
    have lowerReady : ∃ current,
        PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial current ∧
        RelatedByRows TcpRows { s with stack := lower } afterLink control current ∧
        AdmittedNativePollReady udp { s with stack := lower } afterLink ∧
        lower.last_now = s.stack.last_now ∧ lower.turn = s.stack.turn ∧
        afterLink.tcp.host.too_big = ss.tcp.host.too_big ∧
        afterLink.udp.udp.too_big = ss.udp.udp.too_big ∧
        AdmittedStagedOuter bundle laws.linkLaws lower current := by
      split at drain
      · obtain ⟨cur, rCur, relCur, readyCur, clk, trn, _, tNot, uNot, stCur⟩ :=
          admitted_staged_outer_drain_link_up (linkLaws := laws.linkLaws) tcpRows udpRows entries
            prior related ready st drain
        exact ⟨cur, rCur, relCur, readyCur, clk, trn, tNot, uNot, stCur⟩
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj drain
        exact ⟨joined, prior, related, ready, rfl, rfl, rfl, rfl, st⟩
    obtain ⟨cur, rCur, relCur, readyCur, clk, trn, tNot, uNot, stCur⟩ := lowerReady
    obtain ⟨final, rPull, relPull, _, reports, tcpPull, udpPull, udpQuiet, stPull⟩ :=
      admitted_staged_outer_pull_transports (linkLaws := laws.linkLaws) tcpRows udpRows
        rCur relCur readyCur stCur pulled
    have ipEq : cur.lower.upper = lower.ip := by rw [relCur.2]; rfl
    obtain ⟨_, _, ipLive⟩ := emptyRoutes_staged_outer_ip_live stCur ipEq
    have sources := readyCur.udpSources.sync6 syncedRun (fun copied => copyValid ipLive copied)
    obtain ⟨linkSame, ipSame, turnSame, clockSame, _, _, _⟩ :=
      sync6_related { s with stack := lower } afterPull syncedRun (control := control) rfl
    refine ⟨final, rPull, ⟨relPull.1, ?_⟩, clockSame.trans clk, turnSame.trans trn,
      sources, reports, tcpPull.trans tNot, udpPull.trans uNot, udpQuiet, ?_⟩
    · calc final = _ := relPull.2
        _ = _ := by simp only [joinedView, linkSame, ipSame, turnSame]
    · rcases stPull with hOut | ⟨t₀, ht₀, hClk0⟩
      · exact Or.inl hOut
      · exact Or.inr ⟨t₀, by rw [clockSame]; exact ht₀, hClk0⟩
  obtain ⟨reached, phaseReach, maintainedRows, clock, turn, sources, reports, tcpNotice, udpNotice, udpQuiet, stMaint⟩ :=
    maintStep
  have readyFinal (clockEq : next.stack.last_now = s.stack.last_now) (sourceEq : next.stack = stack) :
      AdmittedNativePollReady udp next after :=
    ⟨readyAfter, readyStackAfter, clockEq.symm ▸ ready.lastNowLeMax, sourceEq.symm ▸ sources⟩
  rw [pull_phase_eq tcp udp s ss maintained] at ran
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl, rfl⟩ := ran
    exact ⟨reached, phaseReach, maintainedRows, readyFinal clock rfl, rfl, rfl, rfl,
      clock, turn, medium, readyStackAfter.linkDue, reports, tcpNotice, udpNotice, udpQuiet, stMaint⟩
  | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨needs, _, ran⟩ := Library.bind_ok_inv ran
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl, rfl⟩ := ran
      exact ⟨reached, phaseReach, maintainedRows, readyFinal clock rfl, rfl, rfl, rfl,
        clock, turn, medium, readyStackAfter.linkDue, reports, tcpNotice, udpNotice, udpQuiet, stMaint⟩
    | true =>
      simp only [↓reduceIte] at ran
      obtain ⟨_, synced, ran⟩ := Library.bind_ok_inv ran
      have result := Library.ok_inj ran
      simp only [Prod.mk.injEq] at result
      obtain ⟨rfl, rfl, rfl⟩ := result
      have readyMiddle := PrefixUdp.maintenance_ready udpRows entries (s := s) ready.socketsReady maintained
      obtain ⟨final, finalReach, finalRows, stFinal⟩ :=
        emptyRoutes_staged_outer_sync_sockets_slow laws tcpRows phaseReach maintainedRows
          ⟨readyMiddle, readyStackAfter, clock.symm ▸ ready.lastNowLeMax, sources⟩ contextMtu stMaint synced
      obtain ⟨_, _, _, empty, syncUdp, syncTcp, syncReports, _⟩ := sync_socket_fields udpRows readyMiddle synced
      refine ⟨final, finalReach, finalRows, readyFinal clock rfl, rfl, rfl, rfl,
        clock, turn, medium, readyStackAfter.linkDue, syncReports.trans reports, syncTcp.trans tcpNotice,
        syncUdp.trans udpNotice, fun quiet => ⟨empty, ?_⟩, stFinal⟩
      exact sync_preserves_waiting_false udpRows readyMiddle synced (udpQuiet quiet).2


end EmptyRoutesStagedPrefix

#print axioms EmptyRouteConfigBatchLaws.toTransportSyncLaws
#print axioms emptyRoutes_staged_outer_stack_configure
#print axioms emptyRoutes_staged_outer_set_acquiring4
#print axioms emptyRoutes_staged_outer_sync_sockets_slow
#print axioms emptyRoutes_staged_outer_prepare_bootstrap
#print axioms emptyRoutes_staged_outer_receive_frames
#print axioms emptyRoutes_staged_outer_pull_phase

end StackGlue.Poll
