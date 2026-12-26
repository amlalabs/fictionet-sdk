import FictionetStack.Groups.arena_mtu
import IpLayer.Top.Rfc.Reasm6Delivers
import LinkLayer.Top.Driven
import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Lemmas.LinkNotices
import StackProofs.Top.Driven.Own
import StackProofs.Top.Glue.PollInitialIfaceReadback
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollStateInvariant
import StackProofs.Effect.Stack.IsIpMedium
import StackProofs.Effect.Time.TotalMicros
import FictionetStack.Groups.iface_InterfaceOf_new

/-! Base-case interface and network invariants from `InterfaceOf::new` and
`Stack::new` covering both Ethernet and bare-IP media, arbitrary initial clock,
`PollIfaceInvariants`, `StackDriven.Own`, `LinkInvOf` / `DisabledV6EthInv`,
`IpRelHosts`, `is_ip_medium`, and initial `Chain Link Ip` (`joinedView`)
correspondence. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev linkMem := StackEffect.Tx.linkMem
private abbrev ipMem (R MB : Usize) := StackEffect.Tx.ipMem R MB

/-- Initial join control at construction: `First` holder and no pending
network or transport reservation. -/
def initControl : Control :=
  ⟨.First, .Nothing, .Nothing⟩

/-- Boolean indicator matching `Stack::is_ip_medium` (`true` on bare-IP,
`false` on Ethernet). -/
def isIpMediumBool : fictionet_layer_link.Medium → Bool
  | .Ethernet => false
  | .Ip => true

/-- Exact specification of `Stack::is_ip_medium`. -/
theorem stack_is_ip_medium_spec {R MB : Usize} (st : Stack R MB) :
    Stack.is_ip_medium st = ok (isIpMediumBool st.link.medium) ∧
    ∀ isIp : Bool, Stack.is_ip_medium st = ok isIp →
      (isIp = true ↔ st.link.medium = .Ip) := by
  rw [StackEffect.is_ip_medium_eq]
  unfold isIpMediumBool
  cases h : st.link.medium with
  | Ethernet =>
    refine ⟨rfl, fun isIp hEq => ?_⟩
    cases Library.ok_inj hEq
    exact ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩
  | Ip =>
    refine ⟨rfl, fun isIp hEq => ?_⟩
    cases Library.ok_inj hEq
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- `Stack::new` followed by `Stack::set_loopback` establishes `StackDriven.Own`
for any transport state `up`, on both Ethernet and bare-IP media and for any
initial millisecond clock `initMs`. -/
theorem stack_new_own {R MB : Usize}
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize)
    (mtu : Usize) (sources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (initMs : U64) (loopback : Bool)
    {st0 st : Stack R MB}
    (start : Stack.new R MB medium address mtu sources ipv4Ids initMs = ok (some st0))
    (setLb : Stack.set_loopback st0 loopback = ok st)
    {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD) :
    StackDriven.Own ⟨st, up⟩ := by
  obtain ⟨⟨larenas, link0, _, hlinkNew, hlinkEq⟩, hnow, _, hdue, hldue, harp,
      _, hdmtu, hlmtu, hcast, _, _, _, _, _, _, _, _, hcfgEq, hipNow⟩ :=
    stack_new_set_loopback_parts medium address mtu sources ipv4Ids initMs loopback start setLb
  have hlink0Now : link0.now = 0#u64 := by
    match LinkEffect.link_new_to_run linkMem fictionet_layer_link.memory.Config.DEFAULT
        larenas medium address sources (UScalar.cast .U32 mtu) (some link0) hlinkNew with
    | .created (fields := f) .. => exact f.nowEq
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [hdue, hldue, harp, min_self]
  · dsimp only
    rw [hlinkEq, hnow]
    change (LinkEffect.advancedNow link0.now initMs).val ≤ Machines.callTime initMs
    rw [LinkEffect.advancedNow_val, hlink0Now]
    have h0 : (0#u64 : U64).val = 0 := rfl
    unfold Machines.callTime
    omega
  · intro _
    dsimp only
    rw [hdmtu, hlmtu, hcfgEq, hcast]
    exact ⟨rfl, rfl⟩
  · dsimp only
    rw [hipNow]
    exact Nat.zero_le _

/-- Every link built by `Link::new` and advanced by `Link::advance` satisfies
`LinkDriven.link_driven_meets_rfc`'s driven relation (covering all media and
MTUs), `StackDifftest.LinkInvOf` on bare-IP or IPv6-capable Ethernet, and
`DisabledV6EthInv` on Ethernet with `deviceMtu < 1280`. -/
theorem link_advanced_driven_and_inv
    (arenas : StackHeadlineJoin.ArrayLinkArenas) (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize) (sources : fictionet_layer_link.Sources)
    (deviceMtu : U32) (initMs : U64) (link0 : LinkLayerState.ArrayLink)
    (start : fictionet_layer_link.Link.new linkMem fictionet_layer_link.memory.Config.DEFAULT
      arenas medium address sources deviceMtu = ok (some link0)) :
    let cfg := _root_.Link.Calls.linkLayerConfig address sources.nd
      (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
      fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
      fictionet_layer_link.memory.Config.DEFAULT.unreachable_ms
      fictionet_layer_link.memory.Config.DEFAULT.upward_notices
      fictionet_layer_link.nd.REACHABLE_TIME_MS
      (_root_.Link.Calls.linkRouterPlaces
        linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
      deviceMtu
    (∃ (Rel : List _root_.Link.Bytes → LinkLayerState.ArrayLink →
          List _root_.Link.Calls.Ev → LinkDriven.Crossed → Prop)
       (es : List _root_.Link.Calls.Ev),
      Rel [] (LinkEffect.advancedLink link0 initMs) es [] ∧
      ∀ bc, Machines.Calls.MeetsRfc LinkLayerState.linkTakes LinkLayerState.linkApi
        (_root_.Link.Calls.rfc (LinkDriven.withBroadcasts cfg bc))
        _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) (Rel bc)
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu)) ∧
    ((medium = .Ip ∨ 1280 ≤ deviceMtu.val) →
      StackDifftest.LinkInvOf (LinkEffect.advancedLink link0 initMs)) ∧
    ((medium = .Ethernet ∧ deviceMtu.val < 1280) →
      ∃ c q, LinkLayerDisabledV6Eth.DisabledV6EthInv c
        (LinkEffect.advancedLink link0 initMs) q) := by
  intro cfg
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Rel, hStart, hMeets, hAdv, _⟩ :=
      LinkDriven.link_driven_meets_rfc fictionet_layer_link.memory.Config.DEFAULT
        arenas medium address sources deviceMtu link0 start
    obtain ⟨es, hRel, _, _⟩ := hAdv [] initMs hStart
    exact ⟨Rel, es, by simpa using hRel, hMeets⟩
  · intro hCase
    cases medium with
    | Ip =>
      have hRel0 := LinkLayerBareIp.new_ok_bare_ip_rel fictionet_layer_link.memory.Config.DEFAULT
        arenas address sources deviceMtu link0
        (_root_.Link.Calls.linkRouterPlaces
          linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6) start
      obtain ⟨_, hRel1, _, _⟩ := LinkDriven.advance_keeps_bare initMs hRel0
      obtain ⟨q, _, _, hInv⟩ := hRel1
      exact Or.inr ⟨_, q, hInv⟩
    | Ethernet =>
      have h1280 : 1280 ≤ deviceMtu.val := by
        rcases hCase with hImp | hGe
        · cases hImp
        · exact hGe
      obtain ⟨_, _, _, _, q0, _, _, hInv0⟩ :=
        LinkLayerState.new_ok_refines_eth fictionet_layer_link.memory.Config.DEFAULT
          arenas address sources deviceMtu h1280 link0 start
      have hNow0 : link0.now = 0#u64 := by
        match LinkEffect.link_new_to_run linkMem fictionet_layer_link.memory.Config.DEFAULT
            arenas .Ethernet address sources deviceMtu (some link0) start with
        | .created (fields := f) .. => exact f.nowEq
      have hLe : link0.now.val ≤ (LinkEffect.advancedNow link0.now initMs).val := by
        rw [hNow0]; exact Nat.zero_le _
      exact Or.inl ⟨_, q0.at (LinkEffect.advancedNow link0.now initMs).val,
        hInv0.tick (LinkEffect.advancedNow link0.now initMs) hLe⟩
  · rintro ⟨rfl, hLt⟩
    have hRouters : max 2
        (_root_.Link.Calls.linkRouterPlaces
          linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6) = 2 := by
      change max 2 (max 2 arenas.routers6.to_slice.val.length) = 2
      simp [Std.Array.val_to_slice, arenas.routers6.property]
    have hRel0 := LinkLayerDisabledV6Eth.new_ok_disabled_v6_eth_rel
      fictionet_layer_link.memory.Config.DEFAULT arenas address sources
      _ hRouters deviceMtu link0 start hLt
    obtain ⟨_, hRel1, _, _⟩ := LinkDriven.advance_keeps_disabled_v6 initMs hRel0
    obtain ⟨q, _, _, hInv⟩ := hRel1
    exact ⟨_, q, hInv⟩

/-- Upgrade `Ip.new` + `Ip.configured` from `Stack::new` to `Ip.build` on empty
address and multicast lists once the RFC 791 minimum IPv4 MTU (`576 ≤ mtu`) holds. -/
theorem ip_build_of_stack_ip_new {R MB : Usize} {ipv4Key : Std.Array U8 32#usize}
    (mtu : Usize) (loopback : Bool)
    (limits : fictionet_layer_ip.memory.Limits) (ip ipCfg : StackEffect.StackIp R MB)
    (hmtuLo : 576 ≤ mtu.val)
    (hvalid : fictionet_layer_ip.memory.limits_valid limits mtu = ok true)
    (hnew : fictionet_layer_ip.Ip.new (ipMem R MB) (initStackIpConfig mtu loopback ipv4Key) limits
      (StackEffect.stackIpArenas R MB) = ok (some ip))
    (hcfg : fictionet_layer_ip.Ip.configured (ipMem R MB) ip = ok ipCfg) :
    fictionet_layer_ip.Ip.build (ipMem R MB) (initStackIpConfig mtu loopback ipv4Key) limits
      (StackEffect.stackIpArenas R MB)
      (initEmptySlice fictionet_layer_ip.Cidr4)
      (initEmptySlice fictionet_layer_ip.Cidr6)
      (initEmptySlice U32)
      (initEmptySlice U128) = ok (some ipCfg) := by
  obtain ⟨half64, hhalf64, hhalf64v⟩ := TableProofs.ok_of_spec
    (U64.div_spec (x := core.num.U64.MAX) (y := 2#u64) (by decide +revert))
  have hempty : ∀ α : Type, Slice.len (initEmptySlice α) = 0#usize := fun α =>
    UScalar.eq_of_val_eq (by simp [initEmptySlice, Slice.len])
  have haddrsValid : fictionet_layer_ip.Ip.addrs_valid (ipMem R MB)
      (initEmptySlice fictionet_layer_ip.Cidr4) (initEmptySlice fictionet_layer_ip.Cidr6) = ok true := by
    unfold fictionet_layer_ip.Ip.addrs_valid
    have hl0 : fictionet_layer_ip.Ip.addrs_valid_loop0 (initEmptySlice fictionet_layer_ip.Cidr4)
        true 0#usize = ok true := by
      rw [fictionet_layer_ip.Ip.addrs_valid_loop0]; simp [initEmptySlice, Slice.len]
    have hl1 : fictionet_layer_ip.Ip.addrs_valid_loop1 (initEmptySlice fictionet_layer_ip.Cidr6)
        true 0#usize = ok true := by
      rw [fictionet_layer_ip.Ip.addrs_valid_loop1]; simp [initEmptySlice, Slice.len]
    rw [hl0, Std.bind_ok, hl1]
  obtain ⟨_, _, _, hchecks⟩ := IpEffect.buildChecks_of_limits_valid
    (config := initStackIpConfig mtu loopback ipv4Key) (limits := limits)
    (addrs6 := initEmptySlice fictionet_layer_ip.Cidr6)
    hvalid hhalf64
    (by show (64#u8 : U8) ≠ 0#u8; decide)
    (by show (60000#u64 : U64) ≠ 0#u64; decide)
    (by
      show (60000#u64 : U64).val ≤ half64.val
      have hmax64 : core.num.U64.MAX.val = 18446744073709551615 := by decide +revert
      have h2 : (2#u64 : U64).val = 2 := rfl
      have h60 : (60000#u64 : U64).val = 60000 := rfl
      rw [hhalf64v, hmax64, h2, h60]; omega)
    (Nat.le_refl _)
    (by
      show fictionet_layer_ip.PATH_MTU_EXPIRY_MIN6_MS.val ≤ fictionet_layer_ip.PATH_MTU_EXPIRY_MS.val
      unfold fictionet_layer_ip.PATH_MTU_EXPIRY_MIN6_MS fictionet_layer_ip.PATH_MTU_EXPIRY_MS
      decide)
    (by
      show (IpEffect.buildMinMtu (initEmptySlice fictionet_layer_ip.Cidr6)).val ≤ mtu.val
      have hval : (initEmptySlice fictionet_layer_ip.Cidr6).val = [] := rfl
      rw [IpEffect.buildMinMtu_val, hval]
      simpa using hmtuLo)
    rfl
  exact IpEffect.ip_build_empty_of_new_and_configured (ipMem R MB) _ _ _ _ _ _ _
    (hempty _) (hempty _) (hempty _) (hempty _) hchecks haddrsValid hnew hcfg

/-- `IpRelHosts` holds on the `Stack::new` IP state (`six.changes = 1#u64`)
built from empty address and multicast slices, using only `StackDriven.ipMem_laws`
(standard array slice laws). -/
theorem stack_ip_rel_hosts_of_build {R MB : Usize}
    (cfg : fictionet_layer_ip.Config) (limits : fictionet_layer_ip.memory.Limits)
    (ipCfg : StackEffect.StackIp R MB)
    (hBuild : fictionet_layer_ip.Ip.build (ipMem R MB) cfg limits (StackEffect.stackIpArenas R MB)
      (initEmptySlice fictionet_layer_ip.Cidr4)
      (initEmptySlice fictionet_layer_ip.Cidr6)
      (initEmptySlice U32)
      (initEmptySlice U128) = ok (some ipCfg)) :
    let hosts := RfcFormIpReading.ipHostsOf cfg.gateway4 cfg.gateway6 cfg.hop_limit cfg.mtu
      cfg.reassembly_timeout_ms cfg.loopback [] [] [] [] limits.slots.val
    ∃ g4 g6,
      IpLayerTop.IpRelHosts (ipMem R MB) hosts cfg [] g4 g6 (fun _ => True)
        { ipCfg with host := { ipCfg.host with six := { ipCfg.host.six with changes := 1#u64 } } }
        [] [] := by
  intro hosts
  have hLaws := StackDriven.ipMem_laws (R := R) (MB := MB)
  obtain ⟨Rel, hStart, _, g4, g6, hRelEq⟩ :=
    IpLayerTop.ip_meets_rfc_with_changes (ipMem R MB)
      hLaws.law4 hLaws.law6 hLaws.lawR4 hLaws.lawR6 hLaws.lawSl hLaws.lawRe
      hLaws.lawM hLaws.lawB hLaws.lawP4 hLaws.lawP6
      cfg limits (StackEffect.stackIpArenas R MB)
      (initEmptySlice fictionet_layer_ip.Cidr4)
      (initEmptySlice fictionet_layer_ip.Cidr6)
      (initEmptySlice U32)
      (initEmptySlice U128)
      ipCfg hBuild 1#u64
  rw [hRelEq] at hStart
  exact ⟨g4, g6, hStart⟩

/-- Constructor readback witnesses for `InterfaceOf::new`. -/
def InitialIfaceReadback {R MB : Usize} {D : Type}
    (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (dev : D) (s : iface.InterfaceOf R MB) : Prop :=
  ∃ (caps : device.DeviceCapabilities) (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize) (mtu : Usize)
    (larenas : StackHeadlineJoin.ArrayLinkArenas) (link0 : LinkLayerState.ArrayLink)
    (limits : fictionet_layer_ip.memory.Limits) (ip0 ipCfg : StackEffect.StackIp R MB),
    driver.capabilities dev = ok caps ∧
    (∃ mtu0, iface.link_of caps address = ok (medium, linkAddr, mtu0)) ∧
    fictionet_layer_link.memory.ArenasArraysArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.arrays =
      ok larenas ∧
    fictionet_layer_link.Link.new linkMem fictionet_layer_link.memory.Config.DEFAULT
      larenas medium linkAddr linkSources s.cx.device_ip_mtu = ok (some link0) ∧
    s.stack.link = LinkEffect.advancedLink link0 s.stack.last_now ∧
    (s.stack.last_now = 0#u64 → s.stack.link = link0) ∧
    s.cx.device_ip_mtu = UScalar.cast .U32 mtu ∧
    s.cx.device_ip_mtu.val = mtu.val ∧
    StackDifftest.configuredIpLimits R MB = ok limits ∧
    fictionet_layer_ip.memory.limits_valid limits mtu = ok true ∧
    fictionet_layer_ip.Ip.new (ipMem R MB) (initStackIpConfig mtu caps.loopback ipv4Ids.seed) limits
      (StackEffect.stackIpArenas R MB) = ok (some ip0) ∧
    fictionet_layer_ip.Ip.configured (ipMem R MB) ip0 = ok ipCfg ∧
    s.stack.ip =
      { ipCfg with host := { ipCfg.host with six := { ipCfg.host.six with changes := 1#u64 } } } ∧
    s.stack.ip.host.config = initStackIpConfig mtu caps.loopback ipv4Ids.seed ∧
    s.stack.ip.host.now = 0#u64

/-- Complete initial interface and network facts produced by `InterfaceOf::new`. -/
structure InitialIfaceFacts {R MB : Usize} {D : Type}
    (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (dev : D) (now : time.Instant) (s : iface.InterfaceOf R MB) (dev' : D) : Prop where
  devEq : dev' = dev
  nowEq : s.now = now
  changedFalse : s.changed = false
  addressingNone : s.cx.addressing = iface.Addressing.NONE
  ifaceInvariants : PollIfaceInvariants s
  turnFirst : s.stack.turn = fictionet_core.layer.Turn.First
  isIpMedium : Stack.is_ip_medium s.stack = ok (isIpMediumBool s.stack.link.medium)
  own : ∀ {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD),
    StackDriven.Own ⟨s.stack, up⟩
  readback : InitialIfaceReadback driver address linkSources ipv4Ids dev s

/-- Unconditional readback of `InterfaceOf::new` for arbitrary `now : time.Instant`
and both Ethernet and bare-IP media. -/
theorem iface_new_initial_facts {R MB : Usize} {D : Type}
    (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (dev dev' : D) (now : time.Instant) (s : iface.InterfaceOf R MB)
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev')) :
    InitialIfaceFacts driver address linkSources ipv4Ids dev now s dev' := by
  unfold iface.InterfaceOf.new at hNew
  obtain ⟨caps, hCaps, hNew⟩ := Library.bind_ok_inv hNew
  obtain ⟨⟨medium, linkAddr, mtu0⟩, hLinkOf, hNew⟩ := Library.bind_ok_inv hNew
  obtain ⟨mtuArena, _, hNew⟩ := Library.bind_ok_inv hNew
  obtain ⟨mtu1, _, hNew⟩ := Library.bind_ok_inv hNew
  obtain ⟨initMs, hInstMs, hNew⟩ := Library.bind_ok_inv hNew
  obtain ⟨oStack, hStackNew, hNew⟩ := Library.bind_ok_inv hNew
  cases oStack with
  | none =>
    cases (Prod.mk.inj (Library.ok_inj hNew)).1
  | some st0 =>
    obtain ⟨st1, hSetLb, hNew⟩ := Library.bind_ok_inv hNew
    obtain ⟨mtu32, hMtu32, hNew⟩ := Library.bind_ok_inv hNew
    simp only [lift, ok.injEq] at hMtu32; subst hMtu32
    obtain ⟨portStream, _, hNew⟩ := Library.bind_ok_inv hNew
    obtain ⟨hSome, hDev⟩ := Prod.mk.inj (Library.ok_inj hNew)
    cases Option.some.inj hSome
    subst hDev
    have hMicros : fictionet_core.clock.micros_to_ms now.micros = ok initMs := by
      unfold iface.instant_to_ms at hInstMs
      simp only [StackTime.total_micros_eq] at hInstMs
      simpa only [Std.bind_ok] using hInstMs
    obtain ⟨msSpec, hMsEq, _, hMsMax⟩ := micros_to_ms_spec now.micros
    have hMsSame : msSpec = initMs := Library.ok_inj (hMsEq.symm.trans hMicros)
    subst msSpec
    obtain ⟨⟨larenas, link0, hArenas, hLinkNew, hLinkEq⟩, hNow, hTurn, hDue, hLDue, hArp,
        _, _, _, hCast, ip0, ipCfg, limits, hLim, hValid, hIpNew, hIpCfg, hIpEq, hIpCfgEq, hIpNow⟩ :=
      stack_new_set_loopback_parts medium linkAddr mtu1 linkSources ipv4Ids initMs caps.loopback hStackNew hSetLb
    have hLink0Now : link0.now = 0#u64 := by
      match LinkEffect.link_new_to_run linkMem fictionet_layer_link.memory.Config.DEFAULT
          larenas medium linkAddr linkSources (UScalar.cast .U32 mtu1) (some link0) hLinkNew with
      | .created (fields := f) .. => exact f.nowEq
    refine
      { devEq := rfl
        nowEq := rfl
        changedFalse := rfl
        addressingNone := rfl
        ifaceInvariants :=
          { lastNowLeMax := by dsimp only; rw [hNow]; exact hMsMax
            clockMicros := by dsimp only; rw [hNow]; exact hMicros
            linkDue := by dsimp only; rw [hDue, hLDue, hArp, min_self] }
        turnFirst := hTurn
        isIpMedium := (stack_is_ip_medium_spec st1).1
        own := fun up => stack_new_own medium linkAddr mtu1 linkSources ipv4Ids initMs caps.loopback
          hStackNew hSetLb up
        readback := ⟨caps, medium, linkAddr, mtu1, larenas, link0, limits, ip0, ipCfg,
          hCaps, ⟨mtu0, hLinkOf⟩, hArenas, hLinkNew,
          by dsimp only; rw [hNow]; exact hLinkEq,
          fun hZero => by
            dsimp only at hZero ⊢
            rw [hLinkEq, ← hNow, hZero]
            unfold LinkEffect.advancedLink LinkEffect.advancedNow
            rw [Machines.callNow_of_lt (by simp [U64.max_eq]), hLink0Now]
            simp only [lt_irrefl, ↓reduceIte]
            cases link0
            simp only at hLink0Now ⊢
            subst hLink0Now
            rfl,
          rfl, hCast, hLim, hValid, hIpNew, hIpCfg, hIpEq, hIpCfgEq, hIpNow⟩ }

/-- Direct projection of the concrete poll-entry interface invariants from
`InterfaceOf::new`. -/
theorem iface_new_poll_invariants {R MB : Usize} {D : Type}
    (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (dev dev' : D) (now : time.Instant) (s : iface.InterfaceOf R MB)
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev')) :
    PollIfaceInvariants s ∧
    s.changed = false ∧
    s.stack.turn = fictionet_core.layer.Turn.First ∧
    Stack.is_ip_medium s.stack = ok (isIpMediumBool s.stack.link.medium) ∧
    ∀ {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
      (up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD),
      StackDriven.Own ⟨s.stack, up⟩ := by
  have f := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s hNew
  exact ⟨f.ifaceInvariants, f.changedFalse, f.turnFirst, f.isIpMedium, f.own⟩

/-- Network-layer invariants (`LinkDriven` + `LinkInvOf` / `DisabledV6EthInv`,
plus `Ip.build` and `IpRelHosts` under RFC 791's `576 ≤ device_ip_mtu`) directly
from `InterfaceOf::new`. -/
theorem iface_new_network_invariants {R MB : Usize} {D : Type}
    (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (dev dev' : D) (now : time.Instant) (s : iface.InterfaceOf R MB)
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (hMtuLo : 576 ≤ s.cx.device_ip_mtu.val) :
    ((s.stack.link.medium = .Ip ∨ 1280 ≤ s.cx.device_ip_mtu.val) →
      StackDifftest.LinkInvOf s.stack.link) ∧
    ((s.stack.link.medium = .Ethernet ∧ s.cx.device_ip_mtu.val < 1280) →
      ∃ c q, LinkLayerDisabledV6Eth.DisabledV6EthInv c s.stack.link q) ∧
    ∃ (mtu : Usize) (loopback : Bool) (limits : fictionet_layer_ip.memory.Limits)
      (ipCfg : StackEffect.StackIp R MB) (g4 : List U32) (g6 : List U128),
      s.cx.device_ip_mtu.val = mtu.val ∧
      fictionet_layer_ip.Ip.build (ipMem R MB) (initStackIpConfig mtu loopback ipv4Ids.seed) limits
        (StackEffect.stackIpArenas R MB)
        (initEmptySlice fictionet_layer_ip.Cidr4)
        (initEmptySlice fictionet_layer_ip.Cidr6)
        (initEmptySlice U32)
        (initEmptySlice U128) = ok (some ipCfg) ∧
      s.stack.ip =
        { ipCfg with host := { ipCfg.host with six := { ipCfg.host.six with changes := 1#u64 } } } ∧
      IpLayerTop.IpRelHosts (ipMem R MB)
        (RfcFormIpReading.ipHostsOf 0#u32 0#u128 64#u8 mtu 60000#u64 loopback [] [] [] [] limits.slots.val)
        (initStackIpConfig mtu loopback ipv4Ids.seed) [] g4 g6 (fun _ => True) s.stack.ip [] [] := by
  have f := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s hNew
  obtain ⟨caps, medium, linkAddr, mtu, larenas, link0, limits, ip0, ipCfg,
      _, _, _, hLinkNew, hLinkEq, _, _, hMtuVal, _, hLimValid, hIpNew, hIpCfg, hIpEq, _, _⟩ :=
    f.readback
  obtain ⟨_, hLinkInv, hDisInv⟩ := link_advanced_driven_and_inv larenas medium linkAddr
    linkSources s.cx.device_ip_mtu s.stack.last_now link0 hLinkNew
  have hLinkMed : s.stack.link.medium = medium := by
    rw [hLinkEq]
    match LinkEffect.link_new_to_run linkMem fictionet_layer_link.memory.Config.DEFAULT
        larenas medium linkAddr linkSources s.cx.device_ip_mtu (some link0) hLinkNew with
    | .created (fields := lf) .. => exact lf.mediumEq
  have hBuild := ip_build_of_stack_ip_new mtu caps.loopback limits ip0 ipCfg
    (by rw [← hMtuVal]; exact hMtuLo) hLimValid hIpNew hIpCfg
  obtain ⟨g4, g6, hIpRel⟩ :=
    stack_ip_rel_hosts_of_build (initStackIpConfig mtu caps.loopback ipv4Ids.seed) limits ipCfg hBuild
  refine ⟨fun h => by rw [hLinkEq]; exact hLinkInv (by rwa [← hLinkMed]),
    fun h => by rw [hLinkEq]; exact hDisInv (by rwa [← hLinkMed]),
    mtu, caps.loopback, limits, ipCfg, g4, g6, hMtuVal, hBuild, hIpEq, ?_⟩
  rw [hIpEq]
  simpa only [initStackIpConfig] using hIpRel

/-- The initial `Chain Link Ip` state inside `joinedView s ss initControl`
matches `s.stack.link`, `s.stack.ip`, `Pending.Nothing`, and `Turn.First`. -/
theorem iface_new_joinedView_lower {R MB : Usize}
    {D TM UM TE UE B G C O U P Rows Addr : Type}
    (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (dev dev' : D) (now : time.Instant) (s : iface.InterfaceOf R MB)
    (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev')) :
    (joinedView s ss initControl).lower = ⟨s.stack.link, s.stack.ip, .Nothing⟩ ∧
    (joinedView s ss initControl).upper.turn = fictionet_core.layer.Turn.First ∧
    (joinedView s ss initControl).upper.holder = fictionet_core.layer.Turn.First ∧
    (joinedView s ss initControl).pending = .Nothing ∧
    Related s ss initControl (joinedView s ss initControl) := by
  have f := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s hNew
  exact ⟨rfl, f.turnFirst, rfl, rfl, rfl⟩

end StackGlue.Poll
