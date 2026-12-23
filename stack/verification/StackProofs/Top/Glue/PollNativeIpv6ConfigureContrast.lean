import StackProofs.Top.Glue.PollNativeIpv6OnlyConfigure
import StackProofs.Top.Glue.PollStackConstructor
import StackProofs.Lemmas.IpLayerWitness
import StackProofs.Top.Glue.PollNativeIpv6AssignedContrast
import StackProofs.Top.Glue.PollEntryLinkNoticeOff
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInit

open Aeneas Aeneas.Std Result fictionet_layer_ip fictionet_stack
open fictionet_layer_link (Link)
open IpLayerQueue IpLayerSix IpLayerSend IpLayerReconfig
open FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem linkMem)
open TableProofs (ok_of_spec)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)
local notation "emptyMac" => (Array.repeat 6#usize 0#u8)

/-- Readback needed to configure a freshly constructed IPv6 contrast fixture. -/
structure NativeContrastFreshStack (before : Stack R0 MB0) (mtu : Usize) : Prop where
  noLink4 : before.link.addresses_len = 0#usize
  noLink6 : before.link.nd.own_len = 0#usize
  broadcasts : Link.set_ipv4_broadcasts linkMem before.link (initEmptySlice U32) = ok before.link
  linkMtu : before.link.device_mtu.val = mtu.val
  noIp4 : before.ip.host.v4_len = 0#usize
  gateway4 : before.ip.host.config.gateway4 = fictionet_layer_ip.given.Routing.NONE.gateway4
  noRoutes : install_routes before.ip.host fictionet_layer_ip.given.Routing.NONE = ok before.ip.host
  bounds : IpLiveBounds before.ip
  noSix : before.ip.host.six.len = 0#usize
  capacity : stackV6Cap before.ip = 4
  ipMtu : before.ip.host.config.mtu = mtu
  anyIpOff : before.ip.host.config.any_ip = false
  owed : Owes (ipMem R0 MB0) before.ip.host.icmp []

/-- Read the native Link and IP facts at a successful fresh bare-IP constructor. -/
theorem native_contrast_fresh_stack (sources : fictionet_layer_link.Sources) (now : U64)
    (mtu : Usize) (minMtu : 576 ≤ mtu.val) {before : Stack R0 MB0}
    (start : Stack.new R0 MB0 .Ip emptyMac mtu sources now = ok (some before)) :
    NativeContrastFreshStack before mtu := by
  obtain ⟨⟨arenas, link, _, linkNew, linkEq⟩, _, _, _, _, _, _, linkMtu, _, castMtu,
    ip, ip1, limits, limitsRead, limOk, ipNew, configured, ipEq, cfgEq, _⟩ :=
    stack_new_initial_parts .Ip emptyMac mtu sources now before start
  obtain ⟨_, _, _, noLink4, emptyBcast, noNeighbours, noUsed, noLink6, _, _, noArp⟩ :=
    link_new_initial_fields arenas .Ip emptyMac sources _ link linkNew
  have broadcasts : Link.set_ipv4_broadcasts linkMem before.link (initEmptySlice U32) = ok before.link := by
    rw [linkEq]
    exact set_ipv4_broadcasts_noop_on_fresh (LinkEffect.advancedLink link now)
      emptyBcast noNeighbours noUsed noArp (initEmptySlice U32) rfl
  obtain ⟨noV4, _, _, _, _, noR4, noR6, _, _, _, _, noSix, _, _, _, zeroMtu6⟩ :=
    ip_new_initial_fields mtu ip ipNew
  obtain ⟨_, configuredProof⟩ := IpEffect.configured_to_run _ _ _ configured
  have noIp4 : before.ip.host.v4_len = 0#usize := by
    rw [ipEq, configuredProof.outEq]; exact noV4
  have routes : install_routes before.ip.host fictionet_layer_ip.given.Routing.NONE = ok before.ip.host := by
    apply install_routes_none_id
    · rw [ipEq, configuredProof.outEq]; exact noR4
    · rw [ipEq, configuredProof.outEq]; exact noR6
    · rw [ipEq, configuredProof.outEq]; rfl
    · simp [ipEq, configuredProof.outEq, IpEffect.clearedHost]
    · simp [ipEq, configuredProof.outEq, IpEffect.clearedHost]
    · simp [ipEq, configuredProof.outEq, IpEffect.clearedHost]
  obtain ⟨inv, _, _, _, _, _, _⟩ :=
    ip_native_evolved_inv_of_stack_ip_new mtu false limits ip ip1 (by omega) limOk ipNew configured
  rw [← ipEq] at inv
  have live := inv.nativeBounds
  have mtu6Eq : IpLayerPmtu.hostMtu6 before.ip.host = mtu.val := by
    have h0 : before.ip.host.link_mtu6 = 0#u32 := by rw [ipEq, configuredProof.outEq]; exact zeroMtu6
    simp [IpLayerPmtu.hostMtu6, h0, cfgEq, initStackIpConfig]
  have bounds : IpLiveBounds before.ip :=
    ⟨live.memLaws, live.v4Len, live.v6Len, live.routes4Len, live.routes6Len, live.sixLen,
      by rw [cfgEq]; exact minMtu, live.mtuLe,
      by rw [mtu6Eq]; exact minMtu, live.mtu6Le, live.icmpCountHalf⟩
  obtain ⟨expectedLimits, expectedRead, _⟩ := StackDifftest.standard_limits_valid
  have lua : StackDifftest.configuredIpLimits R0 MB0 = ok expectedLimits := by
    unfold StackDifftest.configuredIpLimits
    rw [StackDifftest.standard_message, Std.bind_ok, StackDifftest.standard_data, Std.bind_ok, expectedRead]
  have limitEq := Result.ok_injective (limitsRead.symm.trans lua)
  have addrLimit : before.ip.host.address_limits.2 = 4#usize := by
    cases (IpEffect.ip_new_effect (ipMem R0 MB0) _ _ _ _).mp ipNew with
    | created _ layoutCall _ _ _ _ hostEq _ =>
      obtain ⟨_, layout⟩ := IpEffect.layout_to_run _ _ layoutCall
      rw [ipEq, configuredProof.outEq, hostEq]
      exact layout.addresses6Eq.trans (by
        rw [limitEq, ← Result.ok_injective expectedRead]
        unfold fictionet_layer_ip.ADDRESSES
        rfl)
  refine ⟨by rw [linkEq]; exact noLink4, by rw [linkEq]; exact noLink6, broadcasts,
    by rw [linkMtu, castMtu], noIp4, by simp [cfgEq, initStackIpConfig, fictionet_layer_ip.given.Routing.NONE], routes, bounds,
    by rw [ipEq, configuredProof.outEq]; exact noSix, ?_,
    by rw [cfgEq]; rfl, by rw [cfgEq]; rfl, inv.owed⟩
  unfold stackV6Cap
  rw [addrLimit]
  rfl

private def oneIpv6Address : Cidr6 := ⟨2#u128, 128#u8⟩

private def oneIpv6Table : Array Cidr6 8#usize :=
  Array.make 8#usize (oneIpv6Address :: List.replicate 7 NO_CIDR6) (by decide)

private theorem one_ipv6_table_valid :
    ∀ e ∈ oneIpv6Table.val.take (1#usize : Usize).val, e.«prefix».val ≤ 128 ∧
      e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1 := by
  intro e mem
  change e ∈ [oneIpv6Address] at mem
  simp only [List.mem_singleton] at mem
  subst e
  decide

/-- From a native fresh 576-byte bare-IP stack and accepted IPv6-only configure,
an explicitly injected Assigned input installs the configured address. The
native post-state violates the unguarded IP configuration invariant, and the
input fails the reached Link notice condition at that exact device MTU. -/
theorem native_low_mtu_configure_then_synthetic_assigned
    (sources : fictionet_layer_link.Sources) (now : U64) :
    ∃ (cold configured : Stack R0 MB0) (after : StackDriven.IpState R0 MB0),
      Stack.new R0 MB0 .Ip emptyMac 576#usize sources now = ok (some cold) ∧
      NativeIpv6OnlyConfigure cold configured oneIpv6Table 1#usize ∧
      Ip.address6 (ipMem R0 MB0) configured.ip now (.Assigned 2#u128) = ok after ∧
      configured.link.device_mtu.val = 576 ∧ after.host.config.mtu = 576#usize ∧
      liveAddrs6 after = [oneIpv6Address] ∧
      ¬ NativeConfigOk after.host.config [] (liveAddrs6 after) [] [] ∧
      ¬ linkSixNoticeMtuOk configured.link.device_mtu (.Address (.Assigned 2#u128)) := by
  obtain ⟨cold, start⟩ := standard_stack_constructor .Ip emptyMac (mtu := 576#usize) (by decide) (by decide) sources now rfl
  have fresh := native_contrast_fresh_stack sources now 576#usize (by decide) start
  have disabled : Link.ipv6_disabled linkMem cold.link = ok true := by
    rw [LinkEffect.ipv6_disabled_eq]
    have low : cold.link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU := by
      change cold.link.device_mtu.val < _
      rw [fresh.linkMtu]
      unfold fictionet_layer_link.nd.MIN_LINK_MTU
      decide
    rw [decide_eq_true low]
  have install := native_configure_loop3_ipv6_disabled oneIpv6Table cold.last_now 1#usize cold.link
    disabled (by rw [fresh.noLink6]; decide) (by decide)
  obtain ⟨retained, retain, sameLink⟩ := empty_link6_configure_withdraw cold.link fresh.noLink6 oneIpv6Table cold.last_now 1#usize
  obtain ⟨configured, committed, linkEq⟩ := native_configure_ipv6_only cold oneIpv6Table 1#usize (by decide)
    one_ipv6_table_valid fresh.noLink4 fresh.noIp4 fresh.gateway4 fresh.broadcasts fresh.noRoutes
    fresh.bounds fresh.owed fresh.noSix ⟨retained, retain, by rw [sameLink]; exact install⟩
  have table : configured.ip.host.six.addresses.val.take configured.ip.host.six.len.val = [oneIpv6Address] := by
    rw [committed.tableLength, committed.table]
    rfl
  have index : 0 < configured.ip.host.six.len.val := by rw [committed.tableLength]; decide
  have atZero : configured.ip.host.six.addresses.val[0]? = some oneIpv6Address := by
    rw [← List.getElem?_take_of_lt index, table]
    rfl
  have wasFalse : configured.ip.host.six.assigned.val[0]? = some false := by
    rw [← List.getElem?_take_of_lt index, committed.tableLength, committed.assigned]
    rfl
  have valid : ∀ e ∈ configured.ip.host.six.addresses.val.take configured.ip.host.six.len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1 := by
    rw [committed.tableLength, committed.table]
    exact one_ipv6_table_valid
  obtain ⟨assigned, after, called, mark, installed⟩ :=
    native_address6_assigned_changes configured.ip now 2#u128 committed.bounds.memLaws committed.bounds.sixLen
      valid ⟨0, index, by rw [atZero]; rfl, wasFalse⟩ [] committed.owed committed.bounds.icmpCountHalf
  have markZero := mark 0
  rw [atZero] at markZero
  simp only [Option.map_some, index] at markZero
  change assigned.val[0]? = some true at markZero
  have assignedTake : assigned.val.take configured.ip.host.six.len.val = [true] := by
    rw [committed.tableLength]
    apply List.ext_getElem?
    intro index'
    cases index' with
    | zero => rw [List.getElem?_take_of_lt (by decide)]; exact markZero
    | succ _ => simp
  have deprecated : configured.ip.host.six.deprecated.val.take configured.ip.host.six.len.val = [false] := by
    rw [committed.tableLength, committed.deprecated]
    rfl
  let marked := { configured.ip.host.six with assigned }
  have assignedExact : assignedFrom marked 0 = [oneIpv6Address] := by
    unfold assignedFrom holdFrom placesOf
    change
      (((configured.ip.host.six.addresses.val.take configured.ip.host.six.len.val).zip
          ((assigned.val.take configured.ip.host.six.len.val).zip
            (configured.ip.host.six.deprecated.val.take configured.ip.host.six.len.val))).drop 0
        |>.filter (fun e => e.2.1 && decide (e.2.2 = false)) |>.map (·.1)) ++ _ = _
    rw [table, assignedTake, deprecated]
    rfl
  have cap : stackV6Cap configured.ip = 4 := by
    unfold stackV6Cap
    rw [committed.limit]
    exact fresh.capacity
  have installedExact :
      installedAssigned6 { configured.ip with host := { configured.ip.host with six := marked } } marked =
        [oneIpv6Address] := by
    change (assignedFrom marked 0).take (stackV6Cap configured.ip) = _
    rw [assignedExact, cap]
    rfl
  obtain ⟨view, viewRead, _, _, held⟩ := installed.addresses
  have viewEq : view = after.host.v6.to_slice := Result.ok_injective viewRead.symm
  have heldExact : liveAddrs6 after = [oneIpv6Address] := by
    rw [viewEq] at held
    simpa [liveAddrs6, Array.val_to_slice, installedExact, marked] using held
  have ipMtu : after.host.config.mtu = 576#usize := by
    have same : after.host.config.mtu = configured.ip.host.config.mtu := by rw [installed.shape]
    exact same.trans (committed.mtu.trans fresh.ipMtu)
  have linkMtu : configured.link.device_mtu.val = 576 := by
    rw [linkEq]
    exact fresh.linkMtu
  refine ⟨cold, configured, after, start, committed, called, linkMtu, ipMtu, heldExact, ?_, ?_⟩
  · intro ok
    have impossible := ok.mtu_ge
    rw [heldExact, ipMtu] at impossible
    exact (by decide : ¬ 1280 ≤ 576) impossible
  · simp [linkSixNoticeMtuOk, linkMtu]

#print axioms native_low_mtu_configure_then_synthetic_assigned

end StackGlue.Poll
