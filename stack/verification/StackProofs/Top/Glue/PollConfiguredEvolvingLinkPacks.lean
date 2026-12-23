import StackProofs.Top.Glue.PollConfiguredBundleMediaPacks
import StackProofs.Top.Glue.PollEntryBareIpConfiguredLink
import LinkLayer.Top.Form.DisabledV6.Meets
import StackProofs.Top.Glue.PollEntryDisabledV6ConfiguredReplay

/-! Constructor and silent initialization receipts for the evolving Link media. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin StackEffect.StorageSliceVec
open StackEffect.Tx (linkMem)

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-- The evolving bare-IP Link bundle starts at the native constructor and
retains the constructor's silent Link advance at any initial time. -/
theorem bareIpConfigBundlePack_of_new
    (config : fictionet_layer_link.memory.Config)
    (arenas : ArrayLinkArenas)
    (address : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources)
    (deviceMtu : U32) (link : StackDriven.LinkState)
    (constructed : fictionet_layer_link.Link.new linkMem config arenas .Ip address sources deviceMtu =
      ok (some link)) :
    let routerPlaces := _root_.Link.Calls.linkRouterPlaces
      linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6
    let cfg := _root_.Link.Calls.linkLayerConfig address sources.nd true
      fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
      config.unreachable_ms config.upward_notices fictionet_layer_link.nd.REACHABLE_TIME_MS
      routerPlaces deviceMtu
    ∃ pack : LinkBundlePack link deviceMtu LinkConfigEv,
      pack.r₁ = linkConfigRfc cfg ∧ pack.Rel₁ = BareIpConfigRel cfg ∧
      ∀ now : U64, ∃ events, LinkSilentAdvance (linkConfigRfc cfg) (BareIpConfigRel cfg) link now events := by
  intro routerPlaces cfg
  have start : BareIpConfigRel cfg link [] [] :=
    new_ok_bareIpConfigRel config arenas address sources deviceMtu link routerPlaces constructed
  have meets : MeetsRfc StackDriven.Prepare.linkTakes linkApi (linkConfigRfc cfg)
      _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      (fun _ _ => True) RfcFormIpReading.ipBack (BareIpConfigRel cfg)
      _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) :=
    bareIpConfig_meets_rfc cfg
  obtain ⟨_, _, _, advance⟩ := bareIpLinkBundlePack_of_new config arenas .Ip address sources
    deviceMtu link rfl constructed
  refine ⟨{ r₁ := linkConfigRfc cfg
            Rel₁ := BareIpConfigRel cfg
            start₁ := start
            m₁ := meets
            resolving := fun request live => live.resolving_v6 request
            handsV6 := fun _ => bareIpConfig_hands_v6_ok rfl },
    rfl, rfl, ?_⟩
  intro now
  obtain ⟨events, silent⟩ := advance now
  have used : (LinkEffect.advancedLink link now).neighbours_used.val ≤ 8 := start.neighbours_used_le
  have recovered : BareIpConfigRel cfg (LinkEffect.advancedLink link now)
      (events.map LinkConfigEv.normal) [] :=
    BareIpConfigRel.of_bareIpRel silent.rel used
  obtain ⟨below, above, up, down⟩ := silent_chronology_of_kept_nil (meets.kept recovered)
  exact ⟨_, recovered, below, above, up, down, recovered.now_eq_latest.symm⟩

/-- The IPv6-disabled Ethernet bundle uses its evolving Link relation from
construction and through the initial silent native clock advance. -/
theorem disabledV6EthConfigBundlePack_of_new
    (config : fictionet_layer_link.memory.Config)
    (arenas : ArrayLinkArenas)
    (address : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources)
    (deviceMtu : U32) (link : StackDriven.LinkState)
    (mtu : deviceMtu.val < 1280)
    (constructed : fictionet_layer_link.Link.new linkMem config arenas .Ethernet address sources deviceMtu =
      ok (some link)) :
    let cfg := _root_.Link.Calls.linkLayerConfig address sources.nd false
      fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
      config.unreachable_ms config.upward_notices fictionet_layer_link.nd.REACHABLE_TIME_MS
      (_root_.Link.Calls.linkRouterPlaces
        linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6) deviceMtu
    ∃ pack : LinkBundlePack link deviceMtu LinkConfigEv,
      pack.r₁ = linkConfigRfc cfg ∧ pack.Rel₁ = DisabledV6EthConfigRel cfg ∧
      ∀ now : U64, ∃ events,
        LinkSilentAdvance (linkConfigRfc cfg) (DisabledV6EthConfigRel cfg) link now events := by
  intro cfg
  obtain ⟨_, start, meets⟩ := disabledV6EthConfigRel_start_of_new config arenas .Ethernet
    address sources deviceMtu link rfl mtu constructed
  obtain ⟨_, _, _, advance⟩ := disabledV6LinkBundlePack_of_new config arenas .Ethernet address sources
    deviceMtu link rfl mtu constructed
  refine ⟨{ r₁ := linkConfigRfc cfg
            Rel₁ := DisabledV6EthConfigRel cfg
            start₁ := start
            m₁ := meets
            resolving := fun request live => disabledV6EthConfigRel_resolving_v6 live request
            handsV6 := fun _ => disabledV6EthConfigRel_hands_v6_ok deviceMtu },
    rfl, rfl, ?_⟩
  intro now
  obtain ⟨events, silent⟩ := advance now
  have recovered : DisabledV6EthConfigRel cfg (LinkEffect.advancedLink link now)
      (events.map LinkConfigEv.normal) [] :=
    DisabledV6EthConfigRel.of_disabledV6EthRel silent.rel
  obtain ⟨below, above, up, down⟩ := silent_chronology_of_kept_nil (meets.kept recovered)
  obtain ⟨_, invariant⟩ := recovered
  have latest := (linkConfigRuns_clock_eq_latest invariant.runs).symm.trans invariant.inv.shadow.clock_eq
  exact ⟨_, ⟨_, invariant⟩, below, above, up, down, latest⟩

/-- Choose the evolving Link relation for the native interface medium and MTU. -/
def configuredLinkRelForMedium
    (cfg : _root_.Link.Calls.Config) (deviceMtu : U32) (medium : fictionet_layer_link.Medium) :
    StackDriven.LinkState → List LinkConfigEv → List PollLinkEv → Prop :=
  match medium with
  | .Ip => BareIpConfigRel cfg
  | .Ethernet => if 1280 ≤ deviceMtu.val then LinkConfigRel cfg else DisabledV6EthConfigRel cfg

/-- Link's configuration `cfg` is the one `InterfaceOf::new` makes it with: the medium and the station it picks for the
device's answer and the hardware address, the secrets given, Link's default settings, and the device's IP MTU. -/
def LinkMadeWith {D : Type} (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (sources : fictionet_layer_link.Sources) (dev : D) (medium : fictionet_layer_link.Medium) (mtu : U32)
    (cfg : _root_.Link.Calls.Config) : Prop :=
  let config := fictionet_layer_link.memory.Config.DEFAULT
  ∃ caps mac deviceMtu arenas,
    driver.capabilities dev = ok caps ∧
    iface.link_of caps address = ok (medium, mac, deviceMtu) ∧
    fictionet_layer_link.memory.ArenasArraysArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.arrays =
      ok arenas ∧
    cfg = _root_.Link.Calls.linkLayerConfig mac sources.nd (isIpMediumBool medium)
      fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
      config.unreachable_ms config.upward_notices fictionet_layer_link.nd.REACHABLE_TIME_MS
      (_root_.Link.Calls.linkRouterPlaces
        linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
      mtu

/-- The evolving Link bundle of the interface `InterfaceOf::new` made, for its medium and on the configuration it was
made with, and Link's silent advance to the start time. -/
theorem made_link_pack_of_iface_new
    {R MB : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    (constructed : iface.InterfaceOf.new R MB driver address sources ports dev now = ok (some s, dev')) :
    ∃ (cfg : _root_.Link.Calls.Config) (link : StackDriven.LinkState)
      (pack : LinkBundlePack link s.cx.device_ip_mtu LinkConfigEv),
      LinkMadeWith driver address sources dev s.stack.link.medium s.cx.device_ip_mtu cfg ∧
      cfg.deviceMtu = s.cx.device_ip_mtu.val ∧
      s.stack.link = LinkEffect.advancedLink link s.stack.last_now ∧
      (s.stack.last_now = 0#u64 → s.stack.link = link) ∧
      pack.r₁ = linkConfigRfc cfg ∧
      pack.Rel₁ = configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium ∧
      ∃ events, LinkSilentAdvance pack.r₁ pack.Rel₁ link s.stack.last_now events := by
  have ifaceFacts := iface_new_initial_facts driver address sources ports dev dev' now s constructed
  obtain ⟨caps, medium, linkAddr, _, arenas, link, _, _, _, capable, ⟨deviceMtu, linked⟩, arrays, linkNew, linkEq,
      linkZero, _⟩ :=
    ifaceFacts.readback
  let config := fictionet_layer_link.memory.Config.DEFAULT
  let cfg (bare : Bool) := _root_.Link.Calls.linkLayerConfig linkAddr sources.nd bare
    fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
    config.unreachable_ms config.upward_notices fictionet_layer_link.nd.REACHABLE_TIME_MS
    (_root_.Link.Calls.linkRouterPlaces
      linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
    s.cx.device_ip_mtu
  have actualMedium : s.stack.link.medium = medium := by
    rw [linkEq]
    match LinkEffect.link_new_to_run linkMem config arenas medium linkAddr sources
      s.cx.device_ip_mtu (some link) linkNew with
    | .created (fields := fields) .. => exact fields.mediumEq
  have madeWith : LinkMadeWith driver address sources dev s.stack.link.medium s.cx.device_ip_mtu
      (cfg (isIpMediumBool medium)) := by
    rw [actualMedium]
    exact ⟨caps, linkAddr, deviceMtu, arenas, capable, linked, arrays, rfl⟩
  cases medium with
  | Ip =>
    obtain ⟨pack, form, related, advance⟩ :=
      bareIpConfigBundlePack_of_new config arenas linkAddr sources s.cx.device_ip_mtu link linkNew
    refine ⟨cfg true, link, pack, madeWith, rfl, linkEq, linkZero, form, ?_, ?_⟩
    · simpa only [actualMedium, configuredLinkRelForMedium] using related
    · rw [form, related]
      exact advance s.stack.last_now
  | Ethernet =>
    by_cases supportsV6 : 1280 ≤ s.cx.device_ip_mtu.val
    · obtain ⟨pack, form, related, advance⟩ :=
        linkConfigBundlePack_of_new config arenas .Ethernet linkAddr sources
          s.cx.device_ip_mtu link rfl supportsV6 linkNew
      refine ⟨cfg false, link, pack, madeWith, rfl, linkEq, linkZero, form, ?_, ?_⟩
      · simpa only [actualMedium, configuredLinkRelForMedium, supportsV6, ↓reduceIte] using related
      · rw [form, related]
        exact advance s.stack.last_now
    · obtain ⟨pack, form, related, advance⟩ :=
        disabledV6EthConfigBundlePack_of_new config arenas linkAddr sources s.cx.device_ip_mtu link
          (Nat.lt_of_not_ge supportsV6) linkNew
      refine ⟨cfg false, link, pack, madeWith, rfl, linkEq, linkZero, form, ?_, ?_⟩
      · simpa only [actualMedium, configuredLinkRelForMedium, supportsV6, ↓reduceIte] using related
      · rw [form, related]
        exact advance s.stack.last_now

/-- Read the actual Link constructor and initial clock advance from
`InterfaceOf.new` and supply the evolving bundle for its native medium. -/
theorem configuredLinkBundlePack_of_iface_new
    {R MB : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    (constructed : iface.InterfaceOf.new R MB driver address sources ports dev now = ok (some s, dev')) :
    ∃ (cfg : _root_.Link.Calls.Config) (link : StackDriven.LinkState)
      (pack : LinkBundlePack link s.cx.device_ip_mtu LinkConfigEv),
      cfg.deviceMtu = s.cx.device_ip_mtu.val ∧
      s.stack.link = LinkEffect.advancedLink link s.stack.last_now ∧
      (s.stack.last_now = 0#u64 → s.stack.link = link) ∧
      pack.r₁ = linkConfigRfc cfg ∧
      pack.Rel₁ = configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium ∧
      ∃ events, LinkSilentAdvance pack.r₁ pack.Rel₁ link s.stack.last_now events :=
  let ⟨cfg, link, pack, _, rest⟩ := made_link_pack_of_iface_new constructed
  ⟨cfg, link, pack, rest⟩

#print axioms bareIpConfigBundlePack_of_new
#print axioms disabledV6EthConfigBundlePack_of_new
#print axioms configuredLinkBundlePack_of_iface_new

end StackGlue.Poll
