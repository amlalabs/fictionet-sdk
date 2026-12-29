import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveOps
import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Top.Glue.PollEntryIpNativeArrivalApply6
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInit

/-! # Inductive IPv6 table fit (`SixFitBounds`) and its base cases

Establishes:
1. Addressing fit predicates (`SixFitAddressing`, `EmptySixFitAddressing`,
   `EmptySixFitContext`) capturing `n6 ≤ 4` and the RFC 8200 `1280`-byte floor
   whenever any IPv6 address is configured.
2. Exact constructor readbacks from `InterfaceOf.new` for `six.len = 0#usize`,
   `address_limits.2 = 4#usize`, `SixFitBounds s.stack.ip`, and `EmptySixFitContext s.cx`.
3. `SixFitBounds` and `4 ≤ address_limits.2` preservation across completed
   `Stack.configure = ok (true, out)` under `SixFitAddressing`.
4. `SixFitBounds` from `SameFitted`, which `PollNativeSixFitOps` proves of the host
   and IP operations. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerQueue
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

section SixFitPredicates

/-- Configured IPv6 address count fits the 4-slot native IPv6 address table and
respects the RFC 8200 1280-byte link MTU floor whenever any IPv6 address is present. -/
def SixFitAddressing (deviceMtu : U32) (addressing : iface.Addressing) : Prop :=
  addressing.n6.val ≤ 4 ∧ (addressing.n6.val ≠ 0 → 1280 ≤ deviceMtu.val)

/-- Both static route tables are empty and configured IPv6 addresses fit the table. -/
def EmptySixFitAddressing (deviceMtu : U32) (addressing : iface.Addressing) : Prop :=
  EmptyRouting addressing.routing ∧ SixFitAddressing deviceMtu addressing

/-- An interface context carries empty static routes and table-fitting IPv6 addresses. -/
def EmptySixFitContext (cx : iface.context.Context) : Prop :=
  EmptySixFitAddressing cx.device_ip_mtu cx.addressing

/-- Any addressing with zero IPv6 addresses (`n6 = 0`) satisfies `SixFitAddressing`
at every device MTU. -/
theorem sixFitAddressing_of_n6_zero {deviceMtu : U32} {addressing : iface.Addressing}
    (hZero : addressing.n6 = 0#usize) :
    SixFitAddressing deviceMtu addressing :=
  ⟨by rw [hZero]; decide, fun hne => absurd (by rw [hZero]; rfl) hne⟩

/-- Whenever `1280 ≤ deviceMtu`, `n6 ≤ 4` alone establishes `SixFitAddressing`. -/
theorem sixFitAddressing_of_ge_1280 {deviceMtu : U32} {addressing : iface.Addressing}
    (h1280 : 1280 ≤ deviceMtu.val) (hLe4 : addressing.n6.val ≤ 4) :
    SixFitAddressing deviceMtu addressing :=
  ⟨hLe4, fun _ => h1280⟩

theorem SixFitBounds.of_sameSixRoom {R MB : Usize}
    {s s' : StackDriven.IpState R MB}
    (hFit : SixFitBounds s) (hSame : SameSettled s s') :
    SixFitBounds s' where
  limit := by rw [hSame.six, address_limits_eq hSame.limits]; exact hFit.limit
  arena := by rw [hSame.six]; exact hFit.arena
  mtu := fun hne => by
    rw [hSame.mtu]
    exact hFit.mtu (by rw [← hSame.six]; exact hne)

/-- `InterfaceOf.new` starts with `EmptySixFitContext` (`Addressing.NONE` has
empty static routes and `n6 = 0`). -/
theorem emptySixFitContext_of_iface_new {R MB : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : ifaceOn! lm R MB}
    (ifaceNew : iface.InterfaceOf.new R MB lm.mem driver arenas address linkSources ports ipv4Ids dev now = ok (some s, dev')) :
    EmptySixFitContext s.cx := by
  have hAddr := (iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s ifaceNew).addressingNone
  refine ⟨emptyContextRoutes_of_iface_new ifaceNew, ?_⟩
  apply sixFitAddressing_of_n6_zero
  rw [hAddr]
  simp [iface.Addressing.NONE]

/-- `InterfaceOf.new` initializes `s.stack.ip.host.six.len = 0#usize` and
`s.stack.ip.host.address_limits.2 = 4#usize`, establishing `SixFitBounds`
unconditionally across the entire native `68..65535` MTU range. -/
theorem sixFit_initial_of_iface_new {R MB : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : ifaceOn! lm R MB}
    (ifaceNew : iface.InterfaceOf.new R MB lm.mem driver arenas address linkSources ports ipv4Ids dev now = ok (some s, dev')) :
    s.stack.ip.host.six.len = 0#usize ∧
    s.stack.ip.host.address_limits.2 = 4#usize ∧
    SixFitBounds s.stack.ip := by
  have f := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s ifaceNew
  obtain ⟨_, _, _, _, _, _, limits, ip0, ipCfg, _, _, _, _, _, _, _, _, hLimCfg, _, hIpNew, hIpCfg, hIpEq, _, _⟩ :=
    f.readback
  have hLim6 : limits.addresses6 = 4#usize := by
    unfold StackDifftest.configuredIpLimits at hLimCfg
    pop hLimCfg
    unfold fictionet_layer_ip.memory.Limits.new at hLimCfg
    cases Library.ok_inj hLimCfg
    unfold fictionet_layer_ip.ADDRESSES
    rfl
  obtain ⟨wC, rC⟩ := (IpEffect.configured_effect (ipMem R MB) ip0 ipCfg).mp hIpCfg
  have hNewRun := IpEffect.ip_new_to_run (ipMem R MB) _ limits (StackEffect.stackIpArenas R MB) (some ip0) hIpNew
  cases hNewRun with
  | @created layout _ _ _ _ _ hLayout _ _ hHostNew _ hHostEq _ _ _ _ =>
    have hLay6 : layout.addresses6 = limits.addresses6 := (IpLayerTop.layout_of hLayout).addresses6
    obtain ⟨_, rH⟩ := (IpEffect.host_new_effect _ _ _ _ _ _ _ _ _).mp hHostNew
    have hSixZero : s.stack.ip.host.six.len = 0#usize := by
      rw [hIpEq]; dsimp only
      rw [rC.outEq]; dsimp only [IpEffect.clearedHost]
      rw [hHostEq]; dsimp only
      rw [rH.outEq]; unfold IpEffect.hostNewState NO_CONFIGURED6; rfl
    have hAddrLim : s.stack.ip.host.address_limits.2 = 4#usize := by
      rw [hIpEq]; dsimp only
      rw [rC.outEq]; dsimp only [IpEffect.clearedHost]
      rw [hHostEq]; dsimp only
      rw [hLay6, hLim6]
    exact ⟨hSixZero, hAddrLim, sixFitBounds_of_six_len_zero hSixZero⟩

/-- A completed `Stack.configure = ok (true, out)` preserves `4 ≤ address_limits.2`
and establishes `SixFitBounds out.ip` whenever `addrs6Len ≤ 4` and any nonzero
`addrs6Len` runs on a `1280 ≤ mtu` interface. -/
theorem stack_configure_true_six_fit {R MB : Usize}
    {before out : stackOn! lm R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {frames : List StackBoundary.Frame}
    (bounds : IpNativeLiveBounds before.ip)
    (owed : Owes (ipMem R MB) before.ip.host.icmp frames)
    (hLim4 : 4 ≤ before.ip.host.address_limits.2.val)
    (hLe4 : addrs6Len.val ≤ 4)
    (hMtu : addrs6Len.val ≠ 0 → 1280 ≤ before.ip.host.config.mtu.val)
    (returned : Stack.configure lm.mem before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out)) :
    SixFitBounds out.ip ∧ 4 ≤ out.ip.host.address_limits.2.val := by
  obtain ⟨post, _⟩ := stack_configure_native_readback bounds owed returned
  have hLimOut : 4 ≤ out.ip.host.address_limits.2.val := by
    rw [post.aux.addressLimitsEq]; exact hLim4
  have hSixVal : out.ip.host.six.len.val = addrs6Len.val := by
    rw [post.sixLenEq]; omega
  refine ⟨⟨?_, ?_, ?_⟩, hLimOut⟩
  · omega
  · omega
  · intro hne
    rw [post.aux.mtuEq]
    exact hMtu (by omega)

end SixFitPredicates

#print axioms sixFitAddressing_of_n6_zero
#print axioms sixFitAddressing_of_ge_1280
#print axioms emptySixFitContext_of_iface_new
#print axioms sixFit_initial_of_iface_new
#print axioms stack_configure_true_six_fit

end StackGlue.Poll
