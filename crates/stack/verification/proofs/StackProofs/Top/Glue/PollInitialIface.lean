import StackProofs.Effect.Iface.New
import LinkLayer.Top.Settings
import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Top.Driven.Own
import StackProofs.Top.Glue.PollInitialIfaceReadback
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollStateInvariant
import StackProofs.Effect.Stack.IsIpMedium
import Millis
import FictionetStack.Groups.iface_InterfaceOf_new
import StackProofs.Effect.Iface.Asked

/-! Base-case interface facts from `InterfaceOf::new` and `Stack::new`, on Ethernet
and on bare IP, at any initial clock: `PollIfaceInvariants`, `StackDriven.Own`,
`is_ip_medium`, and initial `Chain Link Ip` (`joinedView`) correspondence. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

private abbrev ipMem (im : IpMemory) := StackEffect.Tx.ipMem im

/-- Initial join control at construction: `First` holder and no pending
network or transport reservation. -/
def initControl : Control :=
  ⟨.First, .First, .First, .Nothing, .Nothing⟩

/-- Boolean indicator matching `Stack::is_ip_medium` (`true` on bare-IP,
`false` on Ethernet). -/
def isIpMediumBool : fictionet_layer_link.Medium → Bool
  | .Ethernet => false
  | .Ip => true

/-- Exact specification of `Stack::is_ip_medium`. -/
theorem stack_is_ip_medium_spec {im : IpMemory} (st : stackOn! lm im) :
    Stack.is_ip_medium lm.mem im.mem st = ok (isIpMediumBool st.link.medium) ∧
    ∀ isIp : Bool, Stack.is_ip_medium lm.mem im.mem st = ok isIp →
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
theorem stack_new_own {im : IpMemory} {ipArenas : im.Arenas}
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize)
    (mtu : Usize) (sources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (initMs : U64) (loopback : Bool)
    {st0 st : stackOn! lm im}
    (start : Stack.new lm.mem im.mem arenas ipArenas medium address mtu sources ipv4Ids initMs = ok (some st0))
    (setLb : Stack.set_loopback lm.mem im.mem st0 loopback = ok st)
    {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (up : StackDriven.Transports M UX Bf Rn Rw Ow UM UP UR UAD) :
    StackDriven.Own ⟨st, up⟩ := by
  obtain ⟨⟨link0, hlinkNew, hlinkEq⟩, hnow, _, hdue, hldue, harp,
      _, hdmtu, hlmtu, hcast, _, _, _, _, _, _, _, _, hcfgEq, hipNow⟩ :=
    stack_new_set_loopback_parts medium address mtu sources ipv4Ids initMs loopback start setLb
  have hlink0Now : link0.now = 0#u64 :=
    (link_new_initial_fields arenas medium address sources (UScalar.cast .U32 mtu) link0 hlinkNew).2.2.2.2.2.2.2.2.1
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

/-- Upgrade `Ip.new` + `Ip.configured` from `Stack::new` to `Ip.build` on empty
address and multicast lists once the RFC 791 minimum IPv4 MTU (`576 ≤ mtu`) holds. -/
theorem ip_build_of_stack_ip_new {im : IpMemory} {ipArenas : im.Arenas} {ipv4Key : Std.Array U8 32#usize}
    (mtu : Usize) (loopback : Bool)
    (limits : fictionet_layer_ip.memory.Limits) (ip ipCfg : StackEffect.StackIp im)
    (hmtuLo : 576 ≤ mtu.val)
    (hvalid : fictionet_layer_ip.memory.limits_valid limits mtu = ok true)
    (hnew : fictionet_layer_ip.Ip.new (ipMem im) (initStackIpConfig mtu loopback ipv4Key) limits
      ipArenas = ok (some ip))
    (hcfg : fictionet_layer_ip.Ip.configured (ipMem im) ip = ok ipCfg) :
    fictionet_layer_ip.Ip.build (ipMem im) (initStackIpConfig mtu loopback ipv4Key) limits
      ipArenas
      (initEmptySlice fictionet_layer_ip.Cidr4)
      (initEmptySlice fictionet_layer_ip.Cidr6)
      (initEmptySlice U32)
      (initEmptySlice U128) = ok (some ipCfg) := by
  obtain ⟨half64, hhalf64, hhalf64v⟩ := TableProofs.ok_of_spec
    (U64.div_spec (x := core.num.U64.MAX) (y := 2#u64) (by decide +revert))
  have hempty : ∀ α : Type, Slice.len (initEmptySlice α) = 0#usize := fun α =>
    UScalar.eq_of_val_eq (by simp [initEmptySlice, Slice.len])
  have haddrsValid : fictionet_layer_ip.Ip.addrs_valid (ipMem im)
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
  exact IpEffect.ip_build_empty_of_new_and_configured (ipMem im) _ _ _ _ _ _ _
    (hempty _) (hempty _) (hempty _) (hempty _) hchecks haddrsValid hnew hcfg

/-- Constructor readback witnesses for `InterfaceOf::new`. -/
def InitialIfaceReadback {im : IpMemory} {D : Type}
    (arenas : lm.Arenas) (ipArenas : im.Arenas) (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (dev : D) (s : ifaceOn! lm im) : Prop :=
  ∃ (caps : device.DeviceCapabilities) (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize) (mtu : Usize)
    (link0 : lm.State)
    (limits : fictionet_layer_ip.memory.Limits) (ip0 ipCfg : StackEffect.StackIp im),
    driver.capabilities dev = ok caps ∧
    (∃ mtu0, iface.link_of caps address = ok (some (medium, linkAddr, mtu0))) ∧
    fictionet_layer_link.Link.new lm.mem (StackEffect.linkConfig arenas)
      arenas medium linkAddr linkSources s.cx.device_ip_mtu = ok (some link0) ∧
    s.stack.link = LinkEffect.advancedLink link0 s.stack.last_now ∧
    (s.stack.last_now = 0#u64 → s.stack.link = link0) ∧
    s.cx.device_ip_mtu = UScalar.cast .U32 mtu ∧
    s.cx.device_ip_mtu.val = mtu.val ∧
    StackDifftest.ArenaLimits ipArenas limits ∧
    fictionet_layer_ip.memory.limits_valid limits mtu = ok true ∧
    fictionet_layer_ip.Ip.new (ipMem im) (initStackIpConfig mtu caps.loopback ipv4Ids.seed) limits
      ipArenas = ok (some ip0) ∧
    fictionet_layer_ip.Ip.configured (ipMem im) ip0 = ok ipCfg ∧
    s.stack.ip =
      { ipCfg with host := { ipCfg.host with six := { ipCfg.host.six with changes := 1#u64 } } } ∧
    s.stack.ip.host.config = initStackIpConfig mtu caps.loopback ipv4Ids.seed ∧
    s.stack.ip.host.now = 0#u64

/-- Complete initial interface and network facts produced by `InterfaceOf::new`. -/
structure InitialIfaceFacts {im : IpMemory} {D : Type}
    (arenas : lm.Arenas) (ipArenas : im.Arenas) (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (dev : D) (now : fictionet_core.Time) (s : ifaceOn! lm im) (dev' : D) : Prop where
  devEq : dev' = dev
  nowEq : s.now = now
  changedFalse : s.changed = false
  addressingNone : s.cx.asked = StackEffect.noAddressing
  ifaceInvariants : PollIfaceInvariants s
  turnFirst : s.stack.turn = fictionet_core.layer.Turn.First
  isIpMedium : Stack.is_ip_medium lm.mem im.mem s.stack = ok (isIpMediumBool s.stack.link.medium)
  own : ∀ {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (up : StackDriven.Transports M UX Bf Rn Rw Ow UM UP UR UAD),
    StackDriven.Own ⟨s.stack, up⟩
  readback : InitialIfaceReadback arenas ipArenas driver address linkSources ipv4Ids dev s

/-- Unconditional readback of `InterfaceOf::new` for arbitrary `now : fictionet_core.Time`
and both Ethernet and bare-IP media. -/
theorem iface_new_initial_facts {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {D : Type}
    (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (dev dev' : D) (now : fictionet_core.Time) (s : ifaceOn! lm im)
    (hNew : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev now = ok (some s, dev')) :
    InitialIfaceFacts arenas ipArenas driver address linkSources ipv4Ids dev now s dev' := by
  obtain ⟨caps, medium, linkAddr, mtu0, mtu1, initMs, st0, st1, _, hCaps, hLinkOf, _, hMicros, hStackNew,
    hSetLb, _, rfl, rfl⟩ := StackEffect.iface_new_some_iff.mp hNew
  obtain ⟨msSpec, hMsEq, hMsVal⟩ := Machines.as_millis_spec now
  have hMsSame : msSpec = initMs := Library.ok_inj (hMsEq.symm.trans hMicros)
  subst msSpec
  obtain ⟨⟨link0, hLinkNew, hLinkEq⟩, hNow, hTurn, hDue, hLDue, hArp,
      _, _, _, hCast, ip0, ipCfg, limits, hLim, hValid, hIpNew, hIpCfg, hIpEq, hIpCfgEq, hIpNow⟩ :=
    stack_new_set_loopback_parts medium linkAddr mtu1 linkSources ipv4Ids initMs caps.loopback hStackNew hSetLb
  have hLink0Now : link0.now = 0#u64 :=
    (link_new_initial_fields arenas medium linkAddr linkSources (UScalar.cast .U32 mtu1) link0 hLinkNew).2.2.2.2.2.2.2.2.1
  refine
    { devEq := rfl
      nowEq := rfl
      changedFalse := rfl
      addressingNone := StackEffect.addressingOf_none
      ifaceInvariants :=
        { lastNowLeMax := by dsimp only; rw [hNow, hMsVal]; exact Nat.div_le_div_right (by scalar_tac)
          clockMicros := by dsimp only; rw [hNow]; exact hMicros
          linkDue := by dsimp only; rw [hDue, hLDue, hArp, min_self] }
      turnFirst := hTurn
      isIpMedium := (stack_is_ip_medium_spec st1).1
      own := fun up => stack_new_own medium linkAddr mtu1 linkSources ipv4Ids initMs caps.loopback
        hStackNew hSetLb up
      readback := ⟨caps, medium, linkAddr, mtu1, link0, limits, ip0, ipCfg,
        hCaps, ⟨mtu0, hLinkOf⟩, hLinkNew,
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
theorem iface_new_poll_invariants {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {D : Type}
    (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (dev dev' : D) (now : fictionet_core.Time) (s : ifaceOn! lm im)
    (hNew : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev now = ok (some s, dev')) :
    PollIfaceInvariants s ∧
    s.changed = false ∧
    s.stack.turn = fictionet_core.layer.Turn.First ∧
    Stack.is_ip_medium lm.mem im.mem s.stack = ok (isIpMediumBool s.stack.link.medium) ∧
    ∀ {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
      (up : StackDriven.Transports M UX Bf Rn Rw Ow UM UP UR UAD),
      StackDriven.Own ⟨s.stack, up⟩ := by
  have f := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s hNew
  exact ⟨f.ifaceInvariants, f.changedFalse, f.turnFirst, f.isIpMedium, f.own⟩

/-- The initial `Chain Link Ip` state inside `joinedView s ss initControl`
matches `s.stack.link`, `s.stack.ip`, `Pending.Nothing`, and `Turn.First`. -/
theorem iface_new_joinedView_lower {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize}
    {D TM UM TE UE B G C O U P Rows Addr : Type}
    (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (dev dev' : D) (now : fictionet_core.Time) (s : ifaceOn! lm im)
    (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (hNew : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev now = ok (some s, dev')) :
    (joinedView s ss initControl).lower = ⟨s.stack.link, s.stack.ip, .Nothing⟩ ∧
    (joinedView s ss initControl).upper.turn = fictionet_core.layer.Turn.First ∧
    (joinedView s ss initControl).upper.holder = fictionet_core.layer.Turn.First ∧
    (joinedView s ss initControl).pending = .Nothing ∧
    Related s ss initControl (joinedView s ss initControl) := by
  have f := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s hNew
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end StackGlue.Poll
