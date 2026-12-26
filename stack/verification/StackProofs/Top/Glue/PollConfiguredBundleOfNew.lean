import TcpLayer.Top.Calls.HeldTextWaits
import StackProofs.Top.Glue.PollConfiguredBundleMediaPacks
import StackProofs.Top.Glue.PollConfiguredNetworkHistory

/-! # Concrete evolved-bundle factory and constructor alignment

Constructs `ParametricJoinedBundle` and arbitrary-clock `OuterChainInv` /
`LayerStatesLive` initialization seeds at `joinedView s ss initControl` from
actual `InterfaceOf.new`, `Tcp.new` + `InstallsCookieKey` + `Tcp.set_device_mtu`
at fixed `s.cx.device_ip_mtu`, `Udp.new`, and `SocketSet.new`:
1. Dependency-parametric factories (`configured_joined_bundle_of_boundary`,
   `configured_joined_bundle_of_new`, `configured_init_seed_of_new`) aligned
   with the evolving Link, IP, UDP, and boundary-lesson packs, plus a
   seed-propagating configured-transport reach extractor
   (`layerStatesLive_of_reach_configured_transport_from_seed`).
2. Arbitrary-`now` initialization witness (`ConfiguredInitSeed`) keeping the
   constructor's native `Link.advance link0 s.stack.last_now = ok s.stack.link`
   and its silent RFC chronology explicit, without requiring a zero origin
   timestamp.
3. Ready IPv6-capable Ethernet evolving-Link factory
   (`configured_eth_v6_init_seed_of_new`) for arbitrary `now`, parametric over
   evolving IP and UDP packs. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls Machines.Storage
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (linkMem ipMem)
open StackDriven.Prepare (ipTakes networkTakes transportsTakes)
open LinkLayerForm

open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

namespace StackGlue.Poll

section CoreFactory

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-- Pre-advance joined state matching `InterfaceOf.new`'s fresh `Link.new`
state `link0` before `Stack.new`'s initial `Link.advance`, paired with the
constructed IP, TCP, UDP, turn, and initial join control. -/
def preAdvanceView (s : iface.InterfaceOf R MB) (ss : Sockets)
    (link0 : StackDriven.LinkState) : Layers :=
  ⟨⟨link0, s.stack.ip, .Nothing⟩, (joinedView s ss initControl).upper, .Nothing⟩

theorem preAdvanceView_eq_joinedView_of_eq {s : iface.InterfaceOf R MB} {ss : Sockets}
    {link0 : StackDriven.LinkState} (hEq : s.stack.link = link0) :
    preAdvanceView s ss link0 = joinedView s ss initControl := by
  simp only [preAdvanceView, joinedView, initControl, hEq]

/-- Propagate an `OuterChainInv` seed from any starting joined state `pre`
(including `joinedView s ss initControl` after constructor `Link.advance`)
across `openPollAddressedConfigApi` reach steps into `LayerStatesLive`. -/
theorem layerStatesLive_of_reach_configured_transport_from_seed
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
    {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
    {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
    {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
    {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
    {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
    {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
    {bk₂ : fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
    {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
    {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
    {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
    {initial pre final : Layers}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {event : Bool → E₂} {allowTcp : Bool}
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring Rel₂)
    (tcpSync : allowTcp = true → TcpSyncStep Tcp
      (fun state history => ∃ log, Rel₃ state log history))
    (udpSync : UdpSyncStep Udp
      (fun state history => ∃ log, Rel₄ state log history))
    {callOf : IpRoutesCall → Option RfcFormIpReading.IpCall}
    (linkStep : LinkRoutesStep applyLinkRoutesCall Rel₁)
    (ipStep : IpRoutesStep applyIpRoutesCall callOf Rel₂)
    (internalCall : ∀ ic q, callOf ic = some q → ipLessonCall q = true)
    (seed : OuterChainInv bundle pre)
    (run : PollReach tcp udp
      (pollAddressedTransportApi tcp udp
        (chainRoutesApi (chainSocketSyncApi tcp udp
          (chainAcquireApi (chainScheduleApi (networkTakes R MB) (transportsTakes Tcp Udp).LayerInst
            (chainApi (pairApi a₃ a₄)))) allowTcp)))
      pre final) :
    LayerStatesLive bundle final := by
  have hRoutes : ∀ {before after},
      PollReach tcp udp
        (chainRoutesApi (chainSocketSyncApi tcp udp
          (chainAcquireApi (chainScheduleApi (networkTakes R MB) (transportsTakes Tcp Udp).LayerInst
            (chainApi (pairApi a₃ a₄)))) allowTcp))
        before after →
      OuterChainInv bundle before → OuterChainInv bundle after :=
    fun baseRan outer => outerChainInv_of_routes_from
      (fun syncRun beforeSync => outerChainInv_of_admitted_socket_sync_from
        (fun acquireRun beforeAcquire => (layerStatesLive_of_acquire_from acquire
          (layerStatesLive_of_outerChainInv beforeAcquire) acquireRun).outerInv)
        tcpSync udpSync beforeSync syncRun)
      linkStep ipStep internalCall outer baseRan
  have hChoice : ∀ {before after},
      PollReach tcp udp
        (pollTransportChoiceApi
          (chainRoutesApi (chainSocketSyncApi tcp udp
            (chainAcquireApi (chainScheduleApi (networkTakes R MB) (transportsTakes Tcp Udp).LayerInst
              (chainApi (pairApi a₃ a₄)))) allowTcp)))
        before after →
      OuterChainInv bundle before → OuterChainInv bundle after :=
    fun ran outer => poll_transport_choice_invariant (Invariant := OuterChainInv bundle) ran outer
      hRoutes (fun _ turn live =>
        (layerStatesLive_choose_transport (layerStatesLive_of_outerChainInv live) turn).outerInv)
      (fun clock ended live => OuterChainInv.expire clock ended live)
  obtain ⟨H₀, hSeed⟩ := seed
  obtain ⟨H, hInv⟩ := chain_transport_idle_reach_of bundle.m₃.lawful bundle.m₄.lawful bundle.textWaits bundle.runTimers
    (fun one inv => hChoice one ⟨_, inv⟩) run hSeed
  exact layerStatesLive_of_outerChainInv ⟨H, hInv⟩

/-- Direct bundle factory from a `ConfiguredBoundaryPack` and per-layer packs,
fixing TCP at `s.cx.device_ip_mtu` and aligning all four start states with an
arbitrary Link start state `initLink` (`link0` or `s.stack.link`). -/
theorem configured_joined_bundle_of_boundary
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    {initLink : StackDriven.LinkState} {E₁ E₂ E₄ : Type}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (linkPack : LinkBundlePack initLink s.cx.device_ip_mtu E₁)
    (ipPack : IpBundlePack R MB s.stack.ip s.cx.device_ip_mtu E₂)
    (udpPack : UdpBundlePack Udp udpState E₄)
    (boundary : ConfiguredBoundaryPack R MB tcp udp s.cx.device_ip_mtu linkPack.Rel₁ ipPack.Rel₂
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack.Rel₄) :
    ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      ipPack.r₂ RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      TcpProtoSpec.HostCalls.tcpBack ipPack.Rel₂ (fun rq n => n = rq.payload.val) true none
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength
      udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
      (preAdvanceView s ss initLink) ∧
      dev' = dev ∧
      68 ≤ s.cx.device_ip_mtu.val ∧ s.cx.device_ip_mtu.val ≤ 65535 ∧
      (∀ {st l h},
        TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey
          s.cx.device_ip_mtu st l h → st.device_mtu = s.cx.device_ip_mtu) := by
  have fIface := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s ifaceNew
  obtain ⟨_, _, _, _, larenas, link0, _, _, _, _, _, _, hLinkNew, _⟩ := fIface.readback
  have hMin := LinkEffect.link_new_device_mtu_min linkMem fictionet_layer_link.memory.Config.DEFAULT
    larenas _ _ linkSources s.cx.device_ip_mtu link0 hLinkNew
  have hMax := (LinkEffect.link_new_device_mtu linkMem fictionet_layer_link.memory.Config.DEFAULT
    larenas _ _ linkSources s.cx.device_ip_mtu link0 hLinkNew).2
  have fSock := socket_set_new_fields sockNew
  have hStart₃ := (tcp_new_open_resolution_with_settle_start tcpLaws.buf tcpLaws.runs tcpLaws.rows
    tcpLaws.owed startTcp installed onDevice (Or.inr ⟨hMin, hMax⟩)).2.2
  have hm₃ := meetsRfc_strengthen_sizedDown_noUnit
    (TcpLayerTopJoin.tcp_meets_open_resolution_with_settle (laws := tcpLaws) (config := tcpCfg)
      (key := tcpKey) (cookieKey := cookieKey) (deviceMtu := s.cx.device_ip_mtu))
    TcpLayerTopJoin.tcpReadingWithSettle_down_len
  refine ⟨
    { m₁ := linkPack.m₁
      m₂ := ipPack.m₂
      m₃ := hm₃
      m₄ := udpPack.m₄
      hand₁ := fun _ _ _ _ _ => trivial
      hand := boundary.hand
      p₂ := fun t pr rq hd _ h => IpLayerPads.pads_nothing (ipMem R MB) t pr rq hd trivial h
      p₃ := fun t pr rq hd _ h => TcpLayerTop.pads_nothing Tcp t pr rq hd trivial h
      p₄ := UdpLayerTop.pads_nothing Udp _
      textWaits := TcpTop.held_text_waits_keeps_rel
      runTimers := fun ⟨_, rel⟩ run =>
        let ⟨_, _, ran, kept, -⟩ := TcpLayerTopJoin.run_timers_keeps_settle _ rel
        ⟨_, Library.ok_inj (ran.symm.trans run) ▸ kept⟩
      hb := iface_bounds_le_usize_max s.cx.device_ip_mtu hMax
      joini := boundary.joini
      join := boundary.join
      insideRetry := boundary.insideRetry
      retries := boundary.retries
      resi := boundary.resi
      res := boundary.res
      expires₂ := ipPack.expires₂
      start₁ := linkPack.start₁
      start₂ := ipPack.start₂
      start₃ := by simpa only [preAdvanceView, joinedView, fSock.tcpHostEq] using hStart₃
      start₄ := by simpa only [preAdvanceView, joinedView, fSock.udpLayerEq] using udpPack.start₄ },
    fIface.devEq, hMin, hMax, fun hrel => by
      obtain ⟨_, _, hbase⟩ := hrel
      exact hbase.1.clock_inv.device_mtu_eq⟩

/-- Dependency-parametric factory building `ParametricJoinedBundle` directly at
actual `joinedView s ss initControl` whenever `linkPack` starts at `s.stack.link`. -/
theorem configured_joined_bundle_of_new
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets} {E₁ E₂ E₄ : Type}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (linkPack : LinkBundlePack s.stack.link s.cx.device_ip_mtu E₁)
    (ipPack : IpBundlePack R MB s.stack.ip s.cx.device_ip_mtu E₂)
    (udpPack : UdpBundlePack Udp udpState E₄) :
    ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      ipPack.r₂ RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      TcpProtoSpec.HostCalls.tcpBack ipPack.Rel₂ (fun rq n => n = rq.payload.val) true none
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength
      udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
      (joinedView s ss initControl) ∧
      dev' = dev ∧
      68 ≤ s.cx.device_ip_mtu.val ∧ s.cx.device_ip_mtu.val ≤ 65535 ∧
      (∀ {st l h},
        TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey
          s.cx.device_ip_mtu st l h → st.device_mtu = s.cx.device_ip_mtu) := by
  have boundary := configured_boundary_pack_of_packs (tcp := tcp) (udp := udp)
    (tcpLaws := tcpLaws) (tcpCfg := tcpCfg) (tcpKey := tcpKey) (cookieKey := cookieKey)
    linkPack ipPack udpPack
  obtain ⟨bundle, hDev, hMin, hMax, hMtu⟩ := configured_joined_bundle_of_boundary tcpLaws
    ifaceNew startTcp installed onDevice sockNew linkPack ipPack udpPack boundary
  rw [preAdvanceView_eq_joinedView_of_eq rfl] at bundle
  exact ⟨bundle, hDev, hMin, hMax, hMtu⟩

/-! ## Section 2: Arbitrary-`now` initialization witness with explicit silent Link advance -/

end CoreFactory

/-- Arbitrary-clock initialization witness at actual `joinedView s ss initControl`:
keeps the constructor's `Link.new` state `link0`, the native `Link.advance`
transition to `s.stack.link`, the explicit silent RFC chronology `advance`,
the pre-advance `ParametricJoinedBundle`, and the resulting `OuterChainInv`,
`LayerStatesLive`, and `ConfiguredNetworkLive` seeds at `joinedView s ss initControl`. -/
structure ConfiguredInitSeed
    (R MB : Usize) {D TM UM TE UE B G C O U P Rows Addr : Type}
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config) (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    (dev dev' : D) (s : iface.InterfaceOf R MB)
    (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    {E₁ E₂ E₄ : Type}
    (link0 : StackDriven.LinkState)
    (linkPack : LinkBundlePack link0 s.cx.device_ip_mtu E₁)
    (ipPack : IpBundlePack R MB s.stack.ip s.cx.device_ip_mtu E₂)
    (udpPack : UdpBundlePack udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp E₄) : Prop where
  devEq : dev' = dev
  mtuMin : 68 ≤ s.cx.device_ip_mtu.val
  mtuMax : s.cx.device_ip_mtu.val ≤ 65535
  linkAdvance : fictionet_layer_link.Link.advance linkMem link0 s.stack.last_now = ok s.stack.link
  linkEq : s.stack.link = LinkEffect.advancedLink link0 s.stack.last_now
  bundle : ParametricJoinedBundle R MB tcp udp
    (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst s.cx.device_ip_mtu)
    (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
      (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
    linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
    RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
    (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
    ipPack.r₂ RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
    TcpProtoSpec.HostCalls.tcpBack ipPack.Rel₂ (fun rq n => n = rq.payload.val) true none
    (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
    TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
    (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
    false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
    udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength
    udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
    (preAdvanceView s ss link0)
  advance : ∃ es, LinkSilentAdvance linkPack.r₁ linkPack.Rel₁ link0 s.stack.last_now es
  seedOuter : OuterChainInv bundle (joinedView s ss initControl)
  seedLive : LayerStatesLive bundle (joinedView s ss initControl)
  seedNetworkLive : ConfiguredNetworkLive linkPack.Rel₁ ipPack.Rel₂ s.stack
    (joinedView s ss initControl).lower
  fixedTcpMtu : ∀ {st l h},
    TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu st l h →
    st.device_mtu = s.cx.device_ip_mtu
  zeroClockBundle : s.stack.last_now = 0#u64 →
    ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      ipPack.r₂ RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      TcpProtoSpec.HostCalls.tcpBack ipPack.Rel₂ (fun rq n => n = rq.payload.val) true none
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength
      udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
      (joinedView s ss initControl)

section SeedFactory

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Arbitrary-`now` dependency-parametric factory producing `ConfiguredInitSeed`
at actual `joinedView s ss initControl` with zero origin-timestamp restriction. -/
theorem configured_init_seed_of_new
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    {link0 : StackDriven.LinkState} {E₁ E₂ E₄ : Type}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (hLinkEq : s.stack.link = LinkEffect.advancedLink link0 s.stack.last_now)
    (hLinkZero : s.stack.last_now = 0#u64 → s.stack.link = link0)
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (linkPack : LinkBundlePack link0 s.cx.device_ip_mtu E₁)
    (advance : ∃ es, LinkSilentAdvance linkPack.r₁ linkPack.Rel₁ link0 s.stack.last_now es)
    (ipPack : IpBundlePack R MB s.stack.ip s.cx.device_ip_mtu E₂)
    (udpPack : UdpBundlePack Udp udpState E₄) :
    let udpPack' : UdpBundlePack Udp ss.udp.udp E₄ :=
      (socket_set_new_fields sockNew).udpLayerEq.symm ▸ udpPack
    ConfiguredInitSeed R MB tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss
      link0 linkPack ipPack udpPack' := by
  have fIface := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s ifaceNew
  have fSock := socket_set_new_fields sockNew
  have hUdpEq : ss.udp.udp = udpState := fSock.udpLayerEq
  subst hUdpEq
  have boundary := configured_boundary_pack_of_packs (tcp := tcp) (udp := udp)
    (tcpLaws := tcpLaws) (tcpCfg := tcpCfg) (tcpKey := tcpKey) (cookieKey := cookieKey)
    linkPack ipPack udpPack
  obtain ⟨bundle, hDev, hMin, hMax, hMtu⟩ := configured_joined_bundle_of_boundary tcpLaws
    ifaceNew startTcp installed onDevice sockNew linkPack ipPack udpPack boundary
  have hAdv : fictionet_layer_link.Link.advance linkMem link0 s.stack.last_now = ok s.stack.link := by
    rw [LinkEffect.advance_eq, hLinkEq]
  obtain ⟨esAdv, hAdvWit⟩ := advance
  have hLinkRel : linkPack.Rel₁ s.stack.link esAdv [] := by
    rw [hLinkEq]; exact hAdvWit.rel
  have hSeedOuter : OuterChainInv bundle (joinedView s ss initControl) :=
    ⟨[], [], [], ⟨[], ⟨[], [], ⟨esAdv, hLinkRel⟩, ⟨[], bundle.start₂⟩, Linked.nil, rfl, rfl,
      rfl, rfl, rfl, Or.inl rfl, KeepsDeferrals.nil⟩, rfl⟩,
      ⟨[], [], ⟨[], bundle.start₃⟩, ⟨[], bundle.start₄⟩, .nil⟩, Linked.nil, rfl, rfl, rfl, rfl,
      rfl, Or.inl rfl, KeepsDeferrals.nil⟩
  have hSeedLive : LayerStatesLive bundle (joinedView s ss initControl) :=
    layerStatesLive_of_outerChainInv hSeedOuter
  have hOwn := fIface.own ⟨ss.tcp.host, ss.udp.udp⟩
  have hNetLive : ConfiguredNetworkLive linkPack.Rel₁ ipPack.Rel₂ s.stack
      (joinedView s ss initControl).lower :=
    hSeedLive.configuredNetworkLive
      ⟨hOwn.link_due, hOwn.link_clock.trans (Nat.min_le_left _ _), hOwn.ip_clock⟩
  exact
    { devEq := hDev
      mtuMin := hMin
      mtuMax := hMax
      linkAdvance := hAdv
      linkEq := hLinkEq
      bundle := bundle
      advance := ⟨esAdv, hAdvWit⟩
      seedOuter := hSeedOuter
      seedLive := hSeedLive
      seedNetworkLive := hNetLive
      fixedTcpMtu := hMtu
      zeroClockBundle := fun hz =>
        preAdvanceView_eq_joinedView_of_eq (ss := ss) (hLinkZero hz) ▸ bundle }

/-- Ready IPv6-capable Ethernet factory for arbitrary `now : time.Instant`:
derives the evolving `LinkConfigRel c₀` pack and silent `Link.advance` receipt
directly from `InterfaceOf.new`, parametric over evolving IP and UDP packs. -/
theorem configured_eth_v6_init_seed_of_new
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets} {E₂ E₄ : Type}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (hEth : s.stack.link.medium = .Ethernet) (h1280 : 1280 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (ipPack : IpBundlePack R MB s.stack.ip s.cx.device_ip_mtu E₂)
    (udpPack : UdpBundlePack Udp udpState E₄) :
    let udpPack' : UdpBundlePack Udp ss.udp.udp E₄ :=
      (socket_set_new_fields sockNew).udpLayerEq.symm ▸ udpPack
    ∃ (c₀ : _root_.Link.Calls.Config) (link0 : StackDriven.LinkState)
      (linkPack : LinkBundlePack link0 s.cx.device_ip_mtu LinkConfigEv),
      linkPack.r₁ = linkConfigRfc c₀ ∧
      linkPack.Rel₁ = Unlimited (LinkConfigRel c₀) ∧
      ConfiguredInitSeed R MB tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss
        link0 linkPack ipPack udpPack' := by
  have fIface := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s ifaceNew
  obtain ⟨_, medium, linkAddr, _, larenas, link0, _, _, _,
      _, _, _, hLinkNew, hLinkEq, hLinkZero, _⟩ := fIface.readback
  have hMed : medium = .Ethernet := by
    have hm : s.stack.link.medium = medium := by
      rw [hLinkEq]
      match LinkEffect.link_new_to_run linkMem fictionet_layer_link.memory.Config.DEFAULT
          larenas medium linkAddr linkSources s.cx.device_ip_mtu (some link0) hLinkNew with
      | .created (fields := lf) .. => exact lf.mediumEq
    exact hm.symm.trans hEth
  obtain ⟨linkPack, hr₁, hRel₁, hAdv⟩ := linkConfigBundlePack_of_new
    fictionet_layer_link.memory.Config.DEFAULT larenas medium linkAddr linkSources
    s.cx.device_ip_mtu link0 hMed h1280 hLinkNew
  let c₀ := _root_.Link.Calls.linkLayerConfig linkAddr linkSources.nd false
    fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
    fictionet_layer_link.memory.Config.DEFAULT.unreachable_ms
    fictionet_layer_link.memory.Config.DEFAULT.upward_notices
    fictionet_layer_link.nd.REACHABLE_TIME_MS
    (_root_.Link.Calls.linkRouterPlaces
      linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst larenas.routers6)
    s.cx.device_ip_mtu
  have hAdvPack : ∃ es, LinkSilentAdvance linkPack.r₁ linkPack.Rel₁ link0 s.stack.last_now es := by
    rw [hr₁, hRel₁]; exact hAdv s.stack.last_now
  exact ⟨c₀, link0, linkPack, hr₁, hRel₁,
    configured_init_seed_of_new tcpLaws ifaceNew hLinkEq hLinkZero startTcp installed onDevice
      sockNew linkPack hAdvPack ipPack udpPack⟩

end SeedFactory

#print axioms preAdvanceView_eq_joinedView_of_eq
#print axioms layerStatesLive_of_reach_configured_transport_from_seed
#print axioms configured_joined_bundle_of_boundary
#print axioms configured_joined_bundle_of_new
#print axioms configured_init_seed_of_new
#print axioms configured_eth_v6_init_seed_of_new

end StackGlue.Poll
