import LinkLayer.Top.Form.StartTick
import StackProofs.Top.Glue.PollIpStaticExpire
import StackProofs.Top.Glue.PollConfiguredBundlePacks
import StackProofs.Top.Glue.PollInitialIface
import IpLayer.Top.Join.Retries
import LinkLayer.Step.Driven.Advance.BareIp
import LinkLayer.Step.Driven.Advance.DisabledV6
import LinkLayer.Top.Form.Ethernet.Clock
import LinkLayer.Top.Form.Ethernet.Meets
import LinkLayer.Top.ReceiveLimit

/-! # Concrete per-medium Link, IP, and UDP pack builders

Instantiates `LinkBundlePack`, `LinkSilentAdvance`, `IpBundlePack`, and
`UdpBundlePack` directly from actual layer and interface constructors:
1. Evolving IPv6-capable Ethernet Link pack (`linkConfigBundlePack_of_new`)
   over `LinkConfigRel c₀` and `linkConfigRfc c₀`, with its arbitrary-clock
   silent `Link.advance` chronology receipt.
2. Static IPv6-disabled Ethernet (`disabledV6LinkBundlePack_of_new`) and
   bare-IP (`bareIpLinkBundlePack_of_new`) Link packs with their silent
   `Link.advance` receipts.
3. Static IP pack (`staticIpBundlePack_of_new`) from `InterfaceOf.new` under
   RFC 791's minimum IPv4 MTU (`576 ≤ device_ip_mtu`), discharging all ten
   array storage laws via `StackDriven.ipMem_laws` and preserving
   `six.changes = 1#u64`.
4. Static UDP pack (`staticUdpBundlePack_of_new`) from `Udp.new` and
   `UdpStorageLaws`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls Machines.Storage
open StackHeadlineJoin StackEffect.StorageSliceVec
open StackEffect.Tx (linkMem ipMem)

open LinkReceiveLimit (Unlimited meets_unlimited)

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-- Evolving IPv6-capable Ethernet Link pack (`LinkConfigRel c₀`) and its
arbitrary-clock silent `Link.advance` receipt directly from `Link.new`. -/
theorem linkConfigBundlePack_of_new_ticks
    (config : fictionet_layer_link.memory.Config)
    (arenas : ArrayLinkArenas)
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources)
    (deviceMtu : U32) (link0 : StackDriven.LinkState)
    (hEth : medium = .Ethernet) (h1280 : 1280 ≤ deviceMtu.val)
    (hNew : fictionet_layer_link.Link.new linkMem config arenas medium address sources deviceMtu =
      ok (some link0)) :
    let c₀ := _root_.Link.Calls.linkLayerConfig address sources.nd false
      fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
      config.unreachable_ms config.upward_notices fictionet_layer_link.nd.REACHABLE_TIME_MS
      (_root_.Link.Calls.linkRouterPlaces
        linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
      deviceMtu
    ∃ (pack : LinkBundlePack link0 deviceMtu LinkConfigEv),
      pack.r₁ = linkConfigRfc c₀ ∧
      pack.Rel₁ = Unlimited (LinkConfigRel c₀) ∧
      ∀ initMs : U64, ∃ es, LinkSilentAdvance (linkConfigRfc c₀) (Unlimited (LinkConfigRel c₀)) link0 initMs es ∧ OnlyTicks es := by
  intro c₀
  obtain ⟨_, hstart, hmeets⟩ :=
    linkConfigRel_start_of_new config arenas medium address sources deviceMtu link0 hEth h1280 hNew
  have hnow0 : link0.now = 0#u64 := by
    match LinkEffect.link_new_to_run linkMem config arenas medium address sources deviceMtu
        (some link0) hNew with
    | .created (fields := f) .. => exact f.nowEq
  refine ⟨
    { r₁ := linkConfigRfc c₀
      Rel₁ := Unlimited (LinkConfigRel c₀)
      start₁ := hstart
      m₁ := hmeets
      resolving := fun rq hrel =>
        let ⟨token, ran, after⟩ := linkConfigRel_resolving_v6 hrel.1 rq
        ⟨token, ran, after, hrel.2⟩
      handsV6 := fun hlt => (Nat.not_lt_of_ge h1280 hlt).elim },
    rfl, rfl, ?_⟩
  intro initMs
  have hle : link0.now.val ≤ (LinkEffect.advancedNow link0.now initMs).val := by
    rw [hnow0]; exact Nat.zero_le _
  obtain ⟨es_tick, onlyTime, hrel⟩ := LinkConfigRel.tick_to hstart.1 hle
  have hrel' : LinkConfigRel c₀ (LinkEffect.advancedLink link0 initMs)
      (es_tick.map LinkConfigEv.normal) [] := by
    simpa [LinkEffect.advancedLink] using hrel
  obtain ⟨cs, body⟩ := hrel'
  obtain ⟨hb, ha, hu, hd⟩ := silent_chronology_of_kept_nil body.kept
  have hlat : (linkConfigRfc c₀).latest (es_tick.map LinkConfigEv.normal) =
      (LinkEffect.advancedLink link0 initMs).now.val := by
    rw [← linkConfigRuns_clock_eq_latest body.runs, body.inv.clock_eq]
  exact ⟨_, ⟨⟨⟨cs, body⟩, hstart.2⟩, hb, ha, hu, hd, hlat⟩, onlyTicks_of_start onlyTime.1 body.runs⟩

theorem linkConfigBundlePack_of_new
    (config : fictionet_layer_link.memory.Config)
    (arenas : ArrayLinkArenas)
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources)
    (deviceMtu : U32) (link0 : StackDriven.LinkState)
    (hEth : medium = .Ethernet) (h1280 : 1280 ≤ deviceMtu.val)
    (hNew : fictionet_layer_link.Link.new linkMem config arenas medium address sources deviceMtu =
      ok (some link0)) :
    let c₀ := _root_.Link.Calls.linkLayerConfig address sources.nd false
      fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
      config.unreachable_ms config.upward_notices fictionet_layer_link.nd.REACHABLE_TIME_MS
      (_root_.Link.Calls.linkRouterPlaces
        linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
      deviceMtu
    ∃ (pack : LinkBundlePack link0 deviceMtu LinkConfigEv),
      pack.r₁ = linkConfigRfc c₀ ∧
      pack.Rel₁ = Unlimited (LinkConfigRel c₀) ∧
      ∀ initMs : U64, ∃ es, LinkSilentAdvance (linkConfigRfc c₀) (Unlimited (LinkConfigRel c₀)) link0 initMs es := by
  intro c₀
  obtain ⟨pack, form, rel, advance⟩ :=
    linkConfigBundlePack_of_new_ticks config arenas medium address sources deviceMtu link0 hEth h1280 hNew
  refine ⟨pack, form, rel, fun now => ?_⟩
  obtain ⟨events, receipt, _⟩ := advance now
  exact ⟨events, receipt⟩

/-- Static IPv6-disabled Ethernet Link pack (`DisabledV6EthRel c₀`) and its
arbitrary-clock silent `Link.advance` receipt directly from `Link.new`. -/
theorem disabledV6LinkBundlePack_of_new
    (config : fictionet_layer_link.memory.Config)
    (arenas : ArrayLinkArenas)
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources)
    (deviceMtu : U32) (link0 : StackDriven.LinkState)
    (hEth : medium = .Ethernet) (hlt : deviceMtu.val < 1280)
    (hNew : fictionet_layer_link.Link.new linkMem config arenas medium address sources deviceMtu =
      ok (some link0)) :
    let c₀ := _root_.Link.Calls.linkLayerConfig address sources.nd false
      fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
      config.unreachable_ms config.upward_notices fictionet_layer_link.nd.REACHABLE_TIME_MS
      (_root_.Link.Calls.linkRouterPlaces
        linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
      deviceMtu
    ∃ (pack : LinkBundlePack link0 deviceMtu _root_.Link.Calls.Ev),
      pack.r₁ = _root_.Link.Calls.rfc c₀ ∧
      pack.Rel₁ = Unlimited (LinkLayerDisabledV6Eth.DisabledV6EthRel c₀) ∧
      ∀ initMs : U64, ∃ es, LinkSilentAdvance (_root_.Link.Calls.rfc c₀)
        (Unlimited (LinkLayerDisabledV6Eth.DisabledV6EthRel c₀)) link0 initMs es := by
  subst hEth
  intro c₀
  have hrouters : max 2
      (_root_.Link.Calls.linkRouterPlaces
        linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6) = 2 := by
    change max 2 (max 2 arenas.routers6.to_slice.val.length) = 2
    simp [Std.Array.val_to_slice, arenas.routers6.property]
  have hstart := LinkLayerDisabledV6Eth.new_ok_disabled_v6_eth_rel config arenas address sources
    _ hrouters deviceMtu link0 hNew hlt
  have hlimit := LinkLayerTop.new_receive_limit hNew
  have hmeetsRaw := meets_unlimited (LinkLayerDisabledV6Eth.disabled_v6_eth_meets_rfc c₀ (LinkLayerNdBridge.topDeps _))
  have hbound : max 60 (14 + c₀.station.deviceMtu) = _root_.Link.Calls.linkMaxFrameFor deviceMtu := rfl
  have hdown : _root_.Link.Calls.linkSizedDownFor deviceMtu =
      (fun (_ : fictionet_interface_frames.Device) (n : Nat) =>
        n ≤ max 60 (14 + c₀.station.deviceMtu)) := rfl
  have hmeets : MeetsRfc linkTakes StackHeadlineJoin.linkApi (_root_.Link.Calls.rfc c₀)
      _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      (fun _ _ => True) RfcFormIpReading.ipBack
      (Unlimited (LinkLayerDisabledV6Eth.DisabledV6EthRel c₀))
      _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) := by
    rw [← hbound, hdown]
    exact hmeetsRaw
  refine ⟨
    { r₁ := _root_.Link.Calls.rfc c₀
      Rel₁ := Unlimited (LinkLayerDisabledV6Eth.DisabledV6EthRel c₀)
      start₁ := ⟨hstart, hlimit⟩
      m₁ := hmeets
      resolving := fun rq hrel =>
        LinkLayerTop.link_rel_resolving (Or.inr (Or.inl ⟨c₀, rfl⟩)) hrel rq
      handsV6 := fun _ =>
        StackTcpHandOff.link_hands_v6_ok (Rel := Unlimited (LinkLayerDisabledV6Eth.DisabledV6EthRel c₀))
          _ _ _ _ _ _ _ _ _ deviceMtu (fun _ _ _ r => hmeets.kept r) },
    rfl, rfl, ?_⟩
  intro initMs
  obtain ⟨es, hrel, -, -⟩ := LinkDriven.advance_keeps_disabled_v6 initMs hstart
  have hrel' : Unlimited (LinkLayerDisabledV6Eth.DisabledV6EthRel c₀)
      (LinkEffect.advancedLink link0 initMs) es [] :=
    ⟨by simpa using hrel, hlimit⟩
  obtain ⟨hb, ha, hu, hd⟩ := silent_chronology_of_kept_nil (hmeets.kept hrel')
  have hlat := (link_now_eq_latest_of_linkRelShape (Or.inr (Or.inl rfl)) hrel').symm
  exact ⟨es, hrel', hb, ha, hu, hd, hlat⟩

/-- Static bare-IP Link pack (`BareIpRel c₀`) and its arbitrary-clock silent
`Link.advance` receipt directly from `Link.new`. -/
theorem bareIpLinkBundlePack_of_new
    (config : fictionet_layer_link.memory.Config)
    (arenas : ArrayLinkArenas)
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources)
    (deviceMtu : U32) (link0 : StackDriven.LinkState)
    (hIp : medium = .Ip)
    (hNew : fictionet_layer_link.Link.new linkMem config arenas medium address sources deviceMtu =
      ok (some link0)) :
    let c₀ := _root_.Link.Calls.linkLayerConfig address sources.nd true
      fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
      config.unreachable_ms config.upward_notices fictionet_layer_link.nd.REACHABLE_TIME_MS
      (_root_.Link.Calls.linkRouterPlaces
        linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
      deviceMtu
    ∃ (pack : LinkBundlePack link0 deviceMtu _root_.Link.Calls.Ev),
      pack.r₁ = _root_.Link.Calls.rfc c₀ ∧
      pack.Rel₁ = Unlimited (LinkLayerBareIp.BareIpRel c₀) ∧
      ∀ initMs : U64, ∃ es, LinkSilentAdvance (_root_.Link.Calls.rfc c₀)
        (Unlimited (LinkLayerBareIp.BareIpRel c₀)) link0 initMs es := by
  subst hIp
  intro c₀
  have hstart := LinkLayerBareIp.new_ok_bare_ip_rel config arenas address sources deviceMtu link0
    (_root_.Link.Calls.linkRouterPlaces
      linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6) hNew
  have hlimit := LinkLayerTop.new_receive_limit hNew
  have hmeetsRaw := meets_unlimited (LinkLayerBareIp.bare_ip_meets_rfc c₀)
  have hbound : max 60 (14 + c₀.station.deviceMtu) = _root_.Link.Calls.linkMaxFrameFor deviceMtu := rfl
  have hdown : _root_.Link.Calls.linkSizedDownFor deviceMtu =
      (fun (_ : fictionet_interface_frames.Device) (n : Nat) =>
        n ≤ max 60 (14 + c₀.station.deviceMtu)) := rfl
  have hmeets : MeetsRfc linkTakes StackHeadlineJoin.linkApi (_root_.Link.Calls.rfc c₀)
      _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      (fun _ _ => True) RfcFormIpReading.ipBack
      (Unlimited (LinkLayerBareIp.BareIpRel c₀))
      _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) := by
    rw [← hbound, hdown]
    exact hmeetsRaw
  refine ⟨
    { r₁ := _root_.Link.Calls.rfc c₀
      Rel₁ := Unlimited (LinkLayerBareIp.BareIpRel c₀)
      start₁ := ⟨hstart, hlimit⟩
      m₁ := hmeets
      resolving := fun rq hrel =>
        LinkLayerTop.link_rel_resolving (Or.inr (Or.inr ⟨c₀, rfl⟩)) hrel rq
      handsV6 := fun _ =>
        StackTcpHandOff.link_hands_v6_ok (Rel := Unlimited (LinkLayerBareIp.BareIpRel c₀))
          _ _ _ _ _ _ _ _ _ deviceMtu (fun _ _ _ r => hmeets.kept r) },
    rfl, rfl, ?_⟩
  intro initMs
  obtain ⟨es, hrel, -, -⟩ := LinkDriven.advance_keeps_bare initMs hstart
  have hrel' : Unlimited (LinkLayerBareIp.BareIpRel c₀) (LinkEffect.advancedLink link0 initMs) es [] :=
    ⟨by simpa using hrel, hlimit⟩
  obtain ⟨hb, ha, hu, hd⟩ := silent_chronology_of_kept_nil (hmeets.kept hrel')
  have hlat := (link_now_eq_latest_of_linkRelShape (Or.inr (Or.inr rfl)) hrel').symm
  exact ⟨es, hrel', hb, ha, hu, hd, hlat⟩

/-- Static IP pack directly from `InterfaceOf.new` under RFC 791's minimum IPv4
MTU (`576 ≤ s.cx.device_ip_mtu.val`), discharging all ten array storage laws
via `StackDriven.ipMem_laws` and preserving `six.changes = 1#u64`. -/
theorem staticIpBundlePack_of_new {R MB : Usize} {D : Type}
    {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (hMtuLo : 576 ≤ s.cx.device_ip_mtu.val) :
    ∃ (mtu : Usize) (loopback : Bool) (g4 : List U32) (g6 : List U128)
      (pack : IpBundlePack R MB s.stack.ip s.cx.device_ip_mtu FictionetSpec.Ip.Host.Whole.Ev),
      s.cx.device_ip_mtu.val = mtu.val ∧
      pack.r₂ = IpLayerTop.ipRfcIds4 (initStackIpConfig mtu loopback ipv4Ids.seed)
        (RfcFormIpReading.ipHostsOf 0#u32 0#u128 64#u8 mtu 60000#u64 loopback [] [] [] []
          fictionet_layer_ip.reasm.SLOTS.val) ∧
      pack.Rel₂ = IpLayerTop.IpRelHosts (ipMem R MB)
        (RfcFormIpReading.ipHostsOf 0#u32 0#u128 64#u8 mtu 60000#u64 loopback [] [] [] []
          fictionet_layer_ip.reasm.SLOTS.val)
        (initStackIpConfig mtu loopback ipv4Ids.seed) [] g4 g6 (fun _ => True) := by
  have f := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s ifaceNew
  obtain ⟨caps, _, _, mtu, _, _, limits, ip0, ipCfg,
      _, _, _, _, _, _, _, hMtuVal, hLimits, hLimValid, hIpNew, hIpCfg, hIpEq, _, _⟩ := f.readback
  have hBuild := ip_build_of_stack_ip_new mtu caps.loopback limits ip0 ipCfg
    (by rw [← hMtuVal]; exact hMtuLo) hLimValid hIpNew hIpCfg
  have hLaws := StackDriven.ipMem_laws (R := R) (MB := MB)
  obtain ⟨Rel, hStart, hMeets, g4, g6, hRelEq⟩ :=
    IpLayerTop.ip_meets_rfc_with_changes (ipMem R MB)
      hLaws.law4 hLaws.law6 hLaws.lawR4 hLaws.lawR6 hLaws.lawSl hLaws.lawRe
      hLaws.lawM hLaws.lawB hLaws.lawP4 hLaws.lawP6
      (initStackIpConfig mtu caps.loopback ipv4Ids.seed) limits (StackEffect.stackIpArenas R MB)
      (initEmptySlice fictionet_layer_ip.Cidr4)
      (initEmptySlice fictionet_layer_ip.Cidr6)
      (initEmptySlice U32)
      (initEmptySlice U128)
      ipCfg hBuild 1#u64
  rw [ipBackUp_eq_pairBack] at hMeets
  subst Rel
  rw [StackDifftest.configuredIpLimits_slots hLimits] at hStart hMeets
  rw [← hIpEq] at hStart
  let pack : IpBundlePack R MB s.stack.ip s.cx.device_ip_mtu FictionetSpec.Ip.Host.Whole.Ev :=
    { r₂ := IpLayerTop.ipRfcIds4 (initStackIpConfig mtu caps.loopback ipv4Ids.seed)
        (RfcFormIpReading.ipHostsOf 0#u32 0#u128 64#u8 mtu 60000#u64 caps.loopback [] [] [] []
          fictionet_layer_ip.reasm.SLOTS.val)
      Rel₂ := IpLayerTop.IpRelHosts (ipMem R MB)
        (RfcFormIpReading.ipHostsOf 0#u32 0#u128 64#u8 mtu 60000#u64 caps.loopback [] [] [] []
          fictionet_layer_ip.reasm.SLOTS.val)
        (initStackIpConfig mtu caps.loopback ipv4Ids.seed) [] g4 g6 (fun _ => True)
      start₂ := hStart
      m₂ := hMeets
      expires₂ := ipRelHosts_expireStep
      deferredFor := fun retry d hrel => IpLayerTop.ipRelHosts_deferred_for d hrel retry
      lowerProgress := fun hrel => IpLayerTop.ipRelHosts_lower_progress hrel
      takeFailedV6 := fun hrel => hrel.take_failed_v6
      recordFailed := fun t hrel => hrel.record_failed t.val
      recordWaiting := fun t hrel => hrel.record_waiting t.val
      v6FromBelow := by
        intro _ u l h pr dg a b hrel hmem hv6
        exact IpLayerTop.ip_v6_transport_from_below
          (Rel := IpLayerTop.IpRelHosts (ipMem R MB)
            (RfcFormIpReading.ipHostsOf 0#u32 0#u128 64#u8 mtu 60000#u64 caps.loopback [] [] [] []
              fictionet_layer_ip.reasm.SLOTS.val)
            (initStackIpConfig mtu caps.loopback ipv4Ids.seed) [] g4 g6 (fun _ => True))
          (fun _ _ _ r => IpLayerTop.kept_anyIds4 (hMeets.kept r)) hrel hmem hv6 }
  exact ⟨mtu, caps.loopback, g4, g6, pack, hMtuVal, rfl, rfl⟩

/-- Static UDP pack directly from `Udp.new` and `UdpStorageLaws`. -/
theorem staticUdpBundlePack_of_new {UM U P Rows Addr : Type}
    {udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    (udpLaws : UdpStorageLaws udpMem)
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {u₀ : fictionet_layer_udp.Udp UM U P Rows Addr}
    (startUdp : fictionet_layer_udp.Udp.new udpMem udpCfg udpHost udpArenas = ok (some u₀)) :
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of udpMem.AddressListInst udpHost.source4 udpArenas.addresses)
      udpHost.source4
    let udpFacts := Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6
      udpHost.size4_max udpHost.size6_max udpCfg.payload_bytes udpHost.ephemeral_key
      (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
      fictionet_layer_udp.ephemeral_draw
    ∃ (udpC : UdpLayerSim.Cfg) (udpN : Usize)
      (pack : UdpBundlePack udpMem u₀ UdpLayerTop.UdpPullEvent),
      pack.r₄ = UdpLayerTop.udpPullForm udpFacts ∧
      pack.Rel₄ = UdpLayerTop.UdpReportPullRel udpMem udpC udpFacts udpN := by
  intro v4 v6 s4 udpFacts
  obtain ⟨udpC, udpN, facts, hfacts, -, -, ⟨q₀, tagged₀, hstart⟩, m₄raw⟩ :=
    UdpLayerTop.udp_meets_rfc_with_relation udpMem udpLaws.metas udpLaws.payload udpLaws.rows
      udpCfg udpHost udpArenas u₀ startUdp
  subst hfacts
  have m₄ := UdpLayerTop.udp_meets_rfc_with_report_pull
    (meetsRfc_strengthen_sizedDown_noUnit m₄raw udpReading_down_len)
  have hBaseStart : ∃ q tagged,
      UdpLayerTop.StableCallRel udpMem udpC udpFacts udpN u₀ [] [] q tagged :=
    ⟨q₀, tagged₀, hstart⟩
  have hStart := UdpLayerTop.udp_pull_initial
    (Rel := fun s l h => ∃ q tagged, UdpLayerTop.StableCallRel udpMem udpC udpFacts udpN s l h q tagged)
    hBaseStart (m₄raw.kept hBaseStart)
  have hRowsOk : UdpLayerSim.RowsOk udpMem.fictionet_corelayerRowsSelf_RowsSocketInst := by
    obtain ⟨agree, write, past, noneBack⟩ := udpLaws.rows
    exact ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨agree, write⟩, past, noneBack⟩
  refine ⟨udpC, udpN,
    { r₄ := UdpLayerTop.udpPullForm udpFacts
      Rel₄ := UdpLayerTop.UdpReportPullRel udpMem udpC udpFacts udpN
      start₄ := hStart
      m₄ := m₄
      keepsTooBig := fun ⟨kept, q, tagged, related, stable⟩ => by
        refine ⟨kept, q, tagged, { related with sim := ?_ }, stable⟩
        cases related.sim
        constructor <;> assumption
      failedV6 := fun now token hrel => UdpLayerTop.udp_report_pull_failed hRowsOk now token hrel
      waitingV6 := fun token hbefore hprep hv6 hrel =>
        UdpLayerTop.udp_report_pull_waiting (UdpLayerRfc.Lawful.of_chain udpLaws.metas)
          hRowsOk token hbefore hprep hv6 hrel },
    rfl, rfl⟩

#print axioms linkConfigBundlePack_of_new
#print axioms disabledV6LinkBundlePack_of_new
#print axioms bareIpLinkBundlePack_of_new
#print axioms staticIpBundlePack_of_new
#print axioms staticUdpBundlePack_of_new

end StackGlue.Poll
