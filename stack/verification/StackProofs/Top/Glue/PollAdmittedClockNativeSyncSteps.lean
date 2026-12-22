import StackProofs.Top.Glue.PollAdmittedClockFirstLower
import StackProofs.Top.Glue.PollConfiguredNativeEntryParts
import StackProofs.Top.Glue.PollConfiguredEvolvingUdpSync
import StackProofs.Effect.Stack.ConfigGen

/-! Atomic configuration and socket-sync lifting for the admitted poll prefix. -/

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

/-- Atomic whole-batch lift of native `Stack.configure = ok (true, out)` on
the admitted staged history using `laws.linkLaws.configure_batch` and `laws.ipConfigure`
with zero `LinkRoutesStep`, zero `IpRoutesStep`, and zero `clockAligned`. -/
theorem admitted_staged_outer_stack_configure
    {bundleInitial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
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
  rw [hLinkEq] at hL
  rw [hIpEq] at hI
  obtain ⟨t₁, es₁, ht₁, hL'⟩ := laws.linkLaws.configure_batch hL ht₀ hClk hcfg
  obtain ⟨es₂, hI'⟩ := laws.ipConfigure hI hcfg
  exact Or.inr ⟨t₁, ht₁, H, hNet, hTrans,
    ⟨hC', ⟨h₁, h₂, ⟨g₁ ++ es₁, hL'⟩, ⟨g₂ ++ es₂, hI'⟩, hLk1, hF1⟩, hEq⟩, hUp, hRest⟩

/-- Native `Stack.set_acquiring4` preserves the admitted staged history across both aligned
and clock-lagged Link stages via `laws.ipAcquire`. -/
theorem admitted_staged_outer_set_acquiring4
    {bundleInitial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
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
  obtain ⟨hSetIp, hLinkAfter, hLastAfter⟩ := hEqIp
  obtain ⟨t₀, ht₀, H, hOuter⟩ := AdmittedStagedOuter.to_stage st hLinkEq hClk
  refine Or.inr ⟨t₀, hLastAfter.symm ▸ ht₀, H, ?_⟩
  exact chain_outer_ip_routes_step (ci := ipLessonCall) (ai := ipLessonAnswer)
    (oq := some (RfcFormIpReading.IpCall.acquiring (acquiringEnabled before.link.medium active)))
    (fun _ hq => by cases hq; rfl) hOuter (fun h₂ ⟨g₂, hI⟩ => by
      rw [hIpEq] at hI
      obtain ⟨ip', hSet', hI'⟩ := laws.ipAcquire before.link before.ip g₂ h₂ active hI
      cases Library.ok_inj (hSetIp.symm.trans hSet')
      exact ⟨g₂ ++ [laws.event (acquiringEnabled before.link.medium active)], hI'⟩)

/-- Replay native socket sync across either admitted Link stage using the exact
row writebacks and appended UDP reports. -/
theorem admitted_staged_outer_sync_sockets_slow
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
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
      obtain ⟨g₃, h₃, hRel₃⟩ := live
      have hMtuJoined : joined.upper.first.device_mtu = deviceMtu := laws.fixedTcp hAllow hRel₃
      have hMtuEq : joined.upper.first.device_mtu = ss.tcp.host.device_mtu :=
        congrArg (fun j : Layers => j.upper.first.device_mtu) related.2
      exact (contextMtu hAllow).trans (hMtuJoined.symm.trans hMtuEq)
  obtain ⟨_, _, reach, rows, tcpStep, udpStep⟩ :=
    native_socket_sync_rows_and_component_history laws tcpRows (fun rel => bundle.m₃.unblocked rel)
      prior related ready.lowerReady ready.socketsReady ready.udpSources admission ran
  refine ⟨_, reach, rows, ?_⟩
  rcases st with ⟨H, hChain⟩ | ⟨t₀, ht₀, H, hChain⟩
  · exact Or.inl (chainInv_upper_reports_step hChain tcpStep udpStep)
  · exact Or.inr ⟨t₀, ht₀, chainInv_upper_reports_step hChain tcpStep udpStep⟩

/-- Native `prepare_sockets_bootstrap` preserves the admitted staged history across both
aligned and clock-lagged Link stages. -/
theorem admitted_staged_outer_prepare_bootstrap
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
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
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at ran
  simp only [StackEffect.config_gen_eq] at ran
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
        admitted_staged_outer_sync_sockets_slow laws tcpRows prior related ready contextMtu st synced
      obtain ⟨ready', count, _, _, udpNotice, tcpNotice, _, _⟩ := sync_socket_fields udpRows ready.socketsReady synced
      have hReadyMid : PrefixUdp.socketReady udp middle := by
        unfold PrefixUdp.socketReady
        rw [count]
        exact ready'
      exact ⟨joined', reached, byRows, hReadyMid, tcpNotice, udpNotice, st'⟩
  obtain ⟨joined', reached, byRows, ready', tcpNotice, udpNotice, st'⟩ := kept
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at ran
  obtain ⟨bit, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨gen, set, flag⟩ := has_aux_flag_aux_gen_set middle.config_gen bit
  rw [set, Std.bind_ok] at ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  exact ⟨joined', reached, byRows, ready', flag, tcpNotice, udpNotice, st'⟩

/-- Read the IP relation at the actual native point from either Link stage. -/
theorem AdmittedStagedOuter.ip_live
    {bundleInitial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    {stack : Stack R MB} {joined : Layers}
    (staged : AdmittedStagedOuter bundle laws.linkLaws stack joined)
    (ipEq : joined.lower.upper = stack.ip) :
    ∃ log history, Rel₂ stack.ip log history := by
  rcases staged with stable | ⟨_, _, stable⟩
  · obtain ⟨_, _, _, ⟨_, ⟨_, _, _, ⟨log, atIp⟩, _⟩, _⟩, _, _⟩ := stable
    exact ⟨log, _, ipEq ▸ atIp⟩
  · obtain ⟨_, _, _, ⟨_, ⟨_, _, _, ⟨log, atIp⟩, _⟩, _⟩, _, _⟩ := stable
    exact ⟨log, _, ipEq ▸ atIp⟩

/-- Replay the successful native clock advance and optional route batch through
the actual interface and joined readbacks. -/
theorem admitted_prefix_advance_and_routes
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    {before timed configured : iface.InterfaceOf R MB} {ss : Socks}
    {timestamp effective : time.Instant} {control : Control}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows before ss control joined)
    (native : AdmittedNativePollReady udp before ss)
    (ifaceInv : PollIfaceInvariants before)
    (outer : AdmittedOuterChainInv bundle joined)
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
  have timedReady := (advance_time_keeps_ready advance native.lowerReady).1
  have timedSources : StackUdpSourcesValid timed.stack :=
    native.udpSources.of_cache_eq (by rw [sameStack]) (by rw [sameStack])
  have timedDue : timed.stack.link_due.val = min timed.stack.link.due.val timed.stack.link.arp_due.val := by
    rw [sameStack]; exact ifaceInv.linkDue
  have timedMedium : timed.stack.link.medium = before.stack.link.medium := by rw [sameStack]
  cases changed : timed.changed with
  | false =>
    simp only [changed, Bool.false_eq_true, ↓reduceIte, ok.injEq] at routes
    subst configured
    exact ⟨joined, prior, timedRows, ⟨bounded, nowEq.symm ▸ clock, timedDue⟩,
      ⟨native.socketsReady, timedReady, bounded, timedSources⟩,
      nowEq, changed, context, timedMedium, Or.inl outer⟩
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
        nowEq, rfl, context, timedMedium, Or.inl outer⟩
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
      have staged := admitted_staged_outer_stack_configure laws linkEq ipEq timedReady.linkClock wrote (Or.inl outer)
      rw [← currentEq] at staged
      obtain ⟨log, h, ipLive⟩ := AdmittedStagedOuter.ip_live laws staged (by rw [currentEq])
      have sources := timedSources.configure wrote (fun same copied => by
        rw [← same] at ipLive
        exact copyValid ipLive copied)
      have maxBound : stack.last_now ≤ facade.MAX_INSTANT_MS := by rw [finalClock]; exact bounded
      exact ⟨current, reached, rows, ⟨maxBound, by rw [nowEq, finalClock]; exact clock, finalDue⟩,
        ⟨native.socketsReady, configuredReady, maxBound, sources⟩,
        nowEq, rfl, context, finalMedium.trans timedMedium, staged⟩

#print axioms admitted_staged_outer_prepare_bootstrap
#print axioms admitted_prefix_advance_and_routes
#print axioms AdmittedStagedOuter.ip_live
#print axioms admitted_staged_outer_stack_configure
#print axioms admitted_staged_outer_set_acquiring4
#print axioms admitted_staged_outer_sync_sockets_slow

end StackGlue.Poll
