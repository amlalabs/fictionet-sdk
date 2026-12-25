import LinkLayer.Top.Form.DisabledV6.Clock
import LinkLayer.Top.Form.StartTick
import LinkLayer.Step.Driven.Advance.BareIp
import StackProofs.Top.Glue.PollConfiguredBundleMediaPacks
import StackProofs.Top.Glue.PollEntryBareIpConfiguredLink
import LinkLayer.Top.Form.DisabledV6.Meets
import StackProofs.Top.Glue.PollEntryDisabledV6ConfiguredReplay
import LinkLayer.Top.ReceiveLimit

/-! Constructor and silent initialization receipts for the evolving Link media. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin StackEffect.StorageSliceVec
open StackEffect.Tx (linkMem)

open LinkReceiveLimit (Unlimited meets_unlimited)

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

private theorem bareIpLog_of_exact {ahead : Prop} {cfg : _root_.Link.Calls.Config}
    {state : StackDriven.LinkState} {events : List LinkConfigEv} {crossed : LinkCrossed}
    (rel : BareIpConfigRel cfg state events crossed) : BareIpLogRel ahead cfg state events crossed := by
  obtain ⟨cs, body⟩ := rel
  exact ⟨cs, { body with inv := { body.inv with clock := ⟨body.inv.clock.1, .inr body.inv.clock_eq⟩ } }⟩

/-- The evolving bare-IP Link bundle starts at the native constructor and
retains the constructor's silent Link advance at any initial time. -/
private theorem bareIpLogBundlePack_of_new_tick
    (config : fictionet_layer_link.memory.Config)
    (arenas : ArrayLinkArenas)
    (address : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources)
    (deviceMtu : U32) (link : StackDriven.LinkState)
    (constructed : fictionet_layer_link.Link.new linkMem config arenas .Ip address sources deviceMtu =
      ok (some link)) (ahead : Prop := False) :
    let routerPlaces := _root_.Link.Calls.linkRouterPlaces
      linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6
    let cfg := _root_.Link.Calls.linkLayerConfig address sources.nd true
      fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
      config.unreachable_ms config.upward_notices fictionet_layer_link.nd.REACHABLE_TIME_MS
      routerPlaces deviceMtu
    ∃ pack : LinkBundlePack link deviceMtu LinkConfigEv,
      pack.r₁ = linkConfigRfc cfg ∧ pack.Rel₁ = Unlimited (BareIpLogRel ahead cfg) ∧
      ∀ now : U64, ∃ t, LinkSilentAdvance (linkConfigRfc cfg) (Unlimited (BareIpLogRel ahead cfg)) link now
        [.normal (.tick t)] := by
  intro routerPlaces cfg
  have start : Unlimited (BareIpLogRel ahead cfg) link [] [] :=
    ⟨bareIpLog_of_exact (new_ok_bareIpConfigRel config arenas address sources deviceMtu link routerPlaces constructed),
      LinkLayerTop.new_receive_limit constructed⟩
  have meets : MeetsRfc StackDriven.Prepare.linkTakes StackHeadlineJoin.linkApi (linkConfigRfc cfg)
      _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      (fun _ _ => True) RfcFormIpReading.ipBack (Unlimited (BareIpLogRel ahead cfg))
      _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) :=
    meets_unlimited (bareIpLog_meets_rfc (ahead := ahead) cfg)
  have initial := LinkLayerBareIp.new_ok_bare_ip_rel config arenas address sources deviceMtu link routerPlaces constructed
  refine ⟨{ r₁ := linkConfigRfc cfg
            Rel₁ := Unlimited (BareIpLogRel ahead cfg)
            start₁ := start
            m₁ := meets
            resolving := fun request live =>
              let ⟨token, ran, after⟩ := live.1.resolving_v6 request
              ⟨token, ran, after, live.2⟩
            handsV6 := fun _ s h x ⟨l, rel⟩ => bareIpConfig_hands_v6_ok rfl s h x ⟨l, rel.1⟩ },
    rfl, rfl, ?_⟩
  intro now
  obtain ⟨t, advanced, -, -⟩ := LinkDriven.advance_keeps_bare_tick now initial
  have used : (LinkEffect.advancedLink link now).neighbours_used.val ≤ 8 := start.1.neighbours_used_le
  have told := BareIpLogRel.of_bareIpRel (by simpa using advanced) used
  have recovered : Unlimited (BareIpLogRel ahead cfg) (LinkEffect.advancedLink link now)
      [.normal (.tick t)] [] :=
    ⟨bareIpLog_of_exact told, start.2⟩
  obtain ⟨below, above, up, down⟩ := silent_chronology_of_kept_nil (meets.kept recovered)
  exact ⟨_, recovered, below, above, up, down, told.now_eq_latest.symm⟩

theorem bareIpLogBundlePack_of_new
    (config : fictionet_layer_link.memory.Config)
    (arenas : ArrayLinkArenas)
    (address : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources)
    (deviceMtu : U32) (link : StackDriven.LinkState)
    (constructed : fictionet_layer_link.Link.new linkMem config arenas .Ip address sources deviceMtu =
      ok (some link)) (ahead : Prop := False) :
    let routerPlaces := _root_.Link.Calls.linkRouterPlaces
      linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6
    let cfg := _root_.Link.Calls.linkLayerConfig address sources.nd true
      fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
      config.unreachable_ms config.upward_notices fictionet_layer_link.nd.REACHABLE_TIME_MS
      routerPlaces deviceMtu
    ∃ pack : LinkBundlePack link deviceMtu LinkConfigEv,
      pack.r₁ = linkConfigRfc cfg ∧ pack.Rel₁ = Unlimited (BareIpLogRel ahead cfg) ∧
      ∀ now : U64, ∃ events, LinkSilentAdvance (linkConfigRfc cfg) (Unlimited (BareIpLogRel ahead cfg)) link now events := by
  intro routerPlaces cfg
  obtain ⟨pack, form, rel, advance⟩ :=
    bareIpLogBundlePack_of_new_tick config arenas address sources deviceMtu link constructed ahead
  refine ⟨pack, form, rel, fun now => ?_⟩
  obtain ⟨t, receipt⟩ := advance now
  exact ⟨[.normal (.tick t)], receipt⟩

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
      pack.r₁ = linkConfigRfc cfg ∧ pack.Rel₁ = Unlimited (BareIpConfigRel cfg) ∧
      ∀ now : U64, ∃ events, LinkSilentAdvance (linkConfigRfc cfg) (Unlimited (BareIpConfigRel cfg)) link now events :=
  bareIpLogBundlePack_of_new config arenas address sources deviceMtu link constructed False

/-- The IPv6-disabled Ethernet bundle uses its evolving Link relation from
construction and through the initial silent native clock advance. -/
private theorem disabledV6EthConfigBundlePack_of_new_ticks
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
      pack.r₁ = linkConfigRfc cfg ∧ pack.Rel₁ = Unlimited (DisabledV6EthConfigRel cfg) ∧
      ∀ now : U64, ∃ events,
        LinkSilentAdvance (linkConfigRfc cfg) (Unlimited (DisabledV6EthConfigRel cfg)) link now events ∧ OnlyTicks events := by
  intro cfg
  obtain ⟨_, start, meets⟩ := disabledV6EthConfigRel_start_of_new config arenas .Ethernet
    address sources deviceMtu link rfl mtu constructed
  refine ⟨{ r₁ := linkConfigRfc cfg
            Rel₁ := Unlimited (DisabledV6EthConfigRel cfg)
            start₁ := start
            m₁ := meets
            resolving := fun request live =>
              let ⟨token, ran, after⟩ := disabledV6EthConfigRel_resolving_v6 live.1 request
              ⟨token, ran, after, live.2⟩
            handsV6 := fun _ s h x ⟨l, rel⟩ => disabledV6EthConfigRel_hands_v6_ok deviceMtu s h x ⟨l, rel.1⟩ },
    rfl, rfl, ?_⟩
  intro now
  have belowMax : link.now.val < U64.max := by
    obtain ⟨_, atStart⟩ := start.1
    exact atStart.inv.now_lt_max
  have value := LinkEffect.advancedNow_val link.now now
  obtain ⟨events, onlyTime, after⟩ := start.1.tick_to
    (later := LinkEffect.advancedNow link.now now) (by omega) (by omega)
  have recovered : Unlimited (DisabledV6EthConfigRel cfg) (LinkEffect.advancedLink link now)
      (events.map LinkConfigEv.normal) [] := ⟨after, start.2⟩
  obtain ⟨below, above, up, down⟩ := silent_chronology_of_kept_nil (meets.kept recovered)
  obtain ⟨⟨_, invariant⟩, unlimited⟩ := recovered
  have latest := (linkConfigRuns_clock_eq_latest invariant.runs).symm.trans invariant.inv.shadow.clock_eq
  exact ⟨_, ⟨⟨⟨_, invariant⟩, unlimited⟩, below, above, up, down, latest⟩, onlyTicks_of_start onlyTime.1 invariant.runs⟩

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
      pack.r₁ = linkConfigRfc cfg ∧ pack.Rel₁ = Unlimited (DisabledV6EthConfigRel cfg) ∧
      ∀ now : U64, ∃ events,
        LinkSilentAdvance (linkConfigRfc cfg) (Unlimited (DisabledV6EthConfigRel cfg)) link now events := by
  intro cfg
  obtain ⟨pack, form, rel, advance⟩ :=
    disabledV6EthConfigBundlePack_of_new_ticks config arenas address sources deviceMtu link mtu constructed
  refine ⟨pack, form, rel, fun now => ?_⟩
  obtain ⟨events, receipt, _⟩ := advance now
  exact ⟨events, receipt⟩

/-- Choose the evolving Link relation for the native interface medium and MTU, of a link with no receive limit. -/
def configuredLinkRelForMedium
    (cfg : _root_.Link.Calls.Config) (deviceMtu : U32) (medium : fictionet_layer_link.Medium) :
    StackDriven.LinkState → List LinkConfigEv → List PollLinkEv → Prop :=
  match medium with
  | .Ip => Unlimited (BareIpConfigRel cfg)
  | .Ethernet =>
    if 1280 ≤ deviceMtu.val then Unlimited (LinkConfigRel cfg) else Unlimited (DisabledV6EthConfigRel cfg)

/-- The same medium selection with an explicit bare IP log clock relation. -/
def configuredLinkLogRelForMedium
    (cfg : _root_.Link.Calls.Config) (deviceMtu : U32) (medium : fictionet_layer_link.Medium) (ahead : Prop) :
    StackDriven.LinkState → List LinkConfigEv → List PollLinkEv → Prop :=
  match medium with
  | .Ip => Unlimited (BareIpLogRel ahead cfg)
  | .Ethernet =>
    if 1280 ≤ deviceMtu.val then Unlimited (LinkConfigRel cfg) else Unlimited (DisabledV6EthConfigRel cfg)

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
theorem made_link_log_pack_of_iface_new_ticks
    {R MB : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    (constructed : iface.InterfaceOf.new R MB driver address sources ports dev now = ok (some s, dev')) (ahead : Prop := False) :
    ∃ (cfg : _root_.Link.Calls.Config) (link : StackDriven.LinkState)
      (pack : LinkBundlePack link s.cx.device_ip_mtu LinkConfigEv),
      LinkMadeWith driver address sources dev s.stack.link.medium s.cx.device_ip_mtu cfg ∧
      cfg.deviceMtu = s.cx.device_ip_mtu.val ∧
      s.stack.link = LinkEffect.advancedLink link s.stack.last_now ∧
      (s.stack.last_now = 0#u64 → s.stack.link = link) ∧
      pack.r₁ = linkConfigRfc cfg ∧
      pack.Rel₁ = configuredLinkLogRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium ahead ∧
      ∃ events, LinkSilentAdvance pack.r₁ pack.Rel₁ link s.stack.last_now events ∧ OnlyTicks events := by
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
      bareIpLogBundlePack_of_new_tick config arenas linkAddr sources s.cx.device_ip_mtu link linkNew ahead
    refine ⟨cfg true, link, pack, madeWith, rfl, linkEq, linkZero, form, ?_, ?_⟩
    · simpa only [actualMedium, configuredLinkLogRelForMedium] using related
    · rw [form, related]
      obtain ⟨t, receipt⟩ := advance s.stack.last_now
      exact ⟨_, receipt, fun e member => ⟨t, List.mem_singleton.mp member⟩⟩
  | Ethernet =>
    by_cases supportsV6 : 1280 ≤ s.cx.device_ip_mtu.val
    · obtain ⟨pack, form, related, advance⟩ :=
        linkConfigBundlePack_of_new_ticks config arenas .Ethernet linkAddr sources
          s.cx.device_ip_mtu link rfl supportsV6 linkNew
      refine ⟨cfg false, link, pack, madeWith, rfl, linkEq, linkZero, form, ?_, ?_⟩
      · simpa only [actualMedium, configuredLinkLogRelForMedium, supportsV6, ↓reduceIte] using related
      · rw [form, related]
        exact advance s.stack.last_now
    · obtain ⟨pack, form, related, advance⟩ :=
        disabledV6EthConfigBundlePack_of_new_ticks config arenas linkAddr sources s.cx.device_ip_mtu link
          (Nat.lt_of_not_ge supportsV6) linkNew
      refine ⟨cfg false, link, pack, madeWith, rfl, linkEq, linkZero, form, ?_, ?_⟩
      · simpa only [actualMedium, configuredLinkLogRelForMedium, supportsV6, ↓reduceIte] using related
      · rw [form, related]
        exact advance s.stack.last_now

theorem made_link_log_pack_of_iface_new
    {R MB : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    (constructed : iface.InterfaceOf.new R MB driver address sources ports dev now = ok (some s, dev')) (ahead : Prop := False) :
    ∃ (cfg : _root_.Link.Calls.Config) (link : StackDriven.LinkState)
      (pack : LinkBundlePack link s.cx.device_ip_mtu LinkConfigEv),
      LinkMadeWith driver address sources dev s.stack.link.medium s.cx.device_ip_mtu cfg ∧
      cfg.deviceMtu = s.cx.device_ip_mtu.val ∧
      s.stack.link = LinkEffect.advancedLink link s.stack.last_now ∧
      (s.stack.last_now = 0#u64 → s.stack.link = link) ∧
      pack.r₁ = linkConfigRfc cfg ∧
      pack.Rel₁ = configuredLinkLogRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium ahead ∧
      ∃ events, LinkSilentAdvance pack.r₁ pack.Rel₁ link s.stack.last_now events := by
  obtain ⟨cfg, link, pack, given, mtu, moved, zero, form, rel, events, receipt, _⟩ :=
    made_link_log_pack_of_iface_new_ticks constructed ahead
  exact ⟨cfg, link, pack, given, mtu, moved, zero, form, rel, events, receipt⟩

private theorem configuredLinkLogRelForMedium_exact (cfg : _root_.Link.Calls.Config)
    (deviceMtu : U32) (medium : fictionet_layer_link.Medium) :
    configuredLinkLogRelForMedium cfg deviceMtu medium False = configuredLinkRelForMedium cfg deviceMtu medium := by
  cases medium <;> rfl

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
  simpa only [configuredLinkLogRelForMedium_exact] using made_link_log_pack_of_iface_new constructed False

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
