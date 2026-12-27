import LinkLayer.Top.Address4
import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Effect.Stack.KeptAddrs4
import StackProofs.Top.Glue.PollReturnsConfigureLink
import StackProofs.Top.Glue.PollReturnsConfigureIp
import StackProofs.Top.Glue.PollConfiguredEvolvingLinkLaws
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollReturnsSyncSockets
import IpLayer.Top.Given.Routing
import IpLayer.Top.Given.Split

/-! # `configure` returns from every reached state

For any addresses, counts and routes. The configuration an interface owes itself, `routes_due`,
is the same call, and so is `set_ip_addrs` once the list given is split and routed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip (Cidr4 Cidr6)
open StackEffect.Tx (linkMem)
open LinkReceiveLimit (unboundedReceive)

set_option autoImplicit false

namespace StackGlue.Poll

section Native

variable {R MB : Usize} {now : U64} {Takes : StackDriven.LinkState → Prop}

private theorem noteBroadcast_returns (cidr : Cidr4) (added : Bool) (rows : Std.Array U32 4#usize) {count : Usize}
    (few : count.val ≤ 4) :
    ∃ rows' count', StackEffect.noteBroadcast cidr added rows count = ok (rows', count') ∧ count'.val ≤ 4 := by
  unfold StackEffect.noteBroadcast
  split
  · rename_i noted
    have less : count.val < 4 := noted.2.2
    obtain ⟨mask, masks, _⟩ := Library.ok_of_spec (IpLayerHost.mask4_spec cidr.prefix)
    obtain ⟨rows1, writes, _⟩ := Library.ok_of_spec
      (Array.update_spec rows count (cidr.address ||| ~~~mask) (by simpa using less))
    obtain ⟨count1, counts, value⟩ := Library.ok_of_spec (Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac))
    exact ⟨rows1, count1, by simp only [masks, writes, counts, Std.bind_ok], by
      rw [value]; change count.val + 1 ≤ 4; omega⟩
  · exact ⟨rows, count, rfl, few⟩

/-- The IPv4 addresses asked for go to IP and, but for the `kept` Link has in front, to Link, and each one with a
broadcast leaves it in the list. -/
theorem LinkRequestsRun.install4 (runs : LinkRequestsRun now Takes) (asked : Std.Array Cidr4 8#usize) {limit : Usize}
    (fits : limit.val ≤ 8) (kept : Usize) (ip : StackDriven.IpState R MB) :
    ∀ (left : Nat) {host : StackHost R MB} {link : StackDriven.LinkState} (broadcasts : Std.Array U32 4#usize)
      (count at_ : Usize), limit.val - at_.val ≤ left → count.val ≤ 4 → IpConfigReady { ip with host } → Takes link →
      ∃ host' link' broadcasts' count',
        Stack.configure_loop1 asked limit host link kept broadcasts count at_ = ok (host', link', broadcasts', count') ∧
          count'.val ≤ 4 ∧ IpConfigReady { ip with host := host' } ∧ Takes link' := by
  simp only [StackEffect.configure_loop1_rounds]
  intro left
  induction left with
  | zero =>
    intro host link broadcasts count at_ bound few ready takes
    exact ⟨_, _, _, _, .done (by change ¬ at_.val < limit.val; omega), few, ready, takes⟩
  | succ left ih =>
    intro host link broadcasts count at_ bound few ready takes
    by_cases more : at_.val < limit.val
    · obtain ⟨cidr, read, _⟩ := Library.ok_of_spec (Array.index_usize_spec asked at_ (by scalar_tac))
      obtain ⟨added, host1, adds, ready1⟩ := ready.add4 cidr
      obtain ⟨next, steps, sum⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      obtain ⟨named, scan, _⟩ := contains_addr4_answers asked at_ cidr.address
      obtain ⟨place, found⟩ := LinkAddress4.place4_answers link cidr.address (runs.rows4 takes)
      obtain ⟨link1, installs, takes1⟩ : ∃ link1, (if named = false ∧ kept ≤ place then
          fictionet_layer_link.Link.address4 linkMem link (.Install cidr.address) else ok link) = ok link1 ∧
            Takes link1 := by
        split
        · exact runs.address4 (.Install cidr.address) takes
        · exact ⟨link, rfl, takes⟩
      obtain ⟨rows1, count1, notes, few1⟩ := noteBroadcast_returns cidr added broadcasts few
      obtain ⟨host', link', rows', count', rest, after⟩ := ih rows1 count1 next
        (by rw [sum]; change limit.val - (at_.val + 1) ≤ left; omega) few1 ready1 takes1
      exact ⟨host', link', rows', count', .round cidr host1 more read adds notes scan found.run installs steps rest, after⟩
    · exact ⟨_, _, _, _, .done more, few, ready, takes⟩

private theorem address_count_returns (n : Usize) : ∃ m, address_count n = ok m ∧ m.val ≤ 8 := by
  obtain ⟨m, run⟩ : ∃ m, address_count n = ok m := by
    unfold address_count
    rw [StackEffect.iface_max_addr_count_eq, Std.bind_ok]
    split <;> exact ⟨_, rfl⟩
  exact ⟨m, run, by rw [StackEffect.address_count_val run]; omega⟩

private theorem prefix_returns {α : Type} {n : Usize} (table : Std.Array α n) {limit : Usize}
    (fits : limit.val ≤ n.val) : ∃ part, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) table { «end» := limit } = ok part := by
  change ∃ part, core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := limit } table.to_slice = ok part
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
  split
  · exact ⟨_, rfl⟩
  · rename_i long
    exact absurd (by simpa [Std.Array.to_slice, Slice.length] using fits) long

/-- `configure` returns on every stack whose Link takes the requests, with any IP state in bounds. -/
theorem stack_configure_returns {s : Stack R MB} (runs : LinkRequestsRun s.last_now Takes) (takes : Takes s.link)
    (ready : IpConfigReady s.ip) (v4 : Std.Array Cidr4 8#usize) (n4 : Usize) (v6 : Std.Array Cidr6 8#usize) (n6 : Usize)
    (routing : fictionet_layer_ip.given.Routing) : ∃ answer, Stack.configure s v4 n4 v6 n6 routing = ok answer := by
  obtain ⟨len4, counts4, fits4⟩ := address_count_returns n4
  obtain ⟨len6, counts6, fits6⟩ := address_count_returns n6
  obtain ⟨asked4, reads4⟩ := prefix_returns v4 (limit := len4) fits4
  obtain ⟨asked6, reads6⟩ := prefix_returns v6 (limit := len6) fits6
  obtain ⟨valid, validates, -⟩ := Library.ok_of_spec (IpLayerHost.addrs_valid_spec (StackEffect.Tx.ipMem R MB) asked4 asked6)
  unfold Stack.configure
  simp only [counts4, counts6, reads4, reads6, Std.bind_ok]
  rw [show fictionet_layer_ip.Ip.addrs_valid (StackEffect.Tx.ipMem R MB) asked4 asked6 = ok valid from validates, Std.bind_ok]
  cases valid with
  | false => exact ⟨_, rfl⟩
  | true =>
    simp only [↓reduceIte]
    rw [IpLayerHost.set_now_route_cache_eq, Std.bind_ok]
    replace ready : IpConfigReady (clocked s).ip := ready.set_now (IpLayerHost.set_now_route_cache_eq _ _ _)
    obtain ⟨redirect, takesOut⟩ := ready.take_redirect s.last_now
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, withdraws4, takes0⟩ :=
      runs.withdraw4 v4 len4 _ 0#usize (Nat.le_refl _) takes
    obtain ⟨kept, keeps⟩ := StackEffect.kept_addrs4_spec (runs.rows4 takes0) v4 fits4
    obtain ⟨host1, link1, broadcasts, count, installs, few, ready1, takes1⟩ :=
      runs.install4 v4 fits4 kept (clocked s).ip _ (Array.repeat 4#usize 0#u32) 0#usize 0#usize (Nat.le_refl _) (Nat.zero_le _)
        ready.cleared takes0
    obtain ⟨part, parts⟩ := prefix_returns broadcasts (limit := count) few
    obtain ⟨same, link2, holds, sets, takes2⟩ := runs.settle_broadcasts part takes1
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩,
      withdraws, takes3⟩ := runs.withdraw6 v6 len6 _ 0#usize (Nat.le_refl _) takes2
    obtain ⟨link4, adds, _⟩ := runs.install6 v6 fits6 _ 0#usize (Nat.le_refl _) takes3
    obtain ⟨host2, sized, gw, ip, routes, sizes, gwSets, configures⟩ :=
      ready1.rest routing s.last_now redirect asked6
    obtain ⟨copied, copies⟩ := stack_copied_returns { s with link := link4, ip }
    rw [show fictionet_layer_ip.Host.take_redirect4 (StackEffect.Tx.ipMem R MB) (clocked s).ip.host s.last_now = _
      from takesOut, Std.bind_ok, uncurry_apply_pair, withdraws4, Std.bind_ok]
    simp only [uncurry_apply_pair]
    erw [keeps.run]
    rw [Std.bind_ok]
    erw [installs]
    rw [Std.bind_ok]
    simp only [uncurry_apply_pair, parts, Std.bind_ok]
    rw [show fictionet_layer_link.Link.has_ipv4_broadcasts linkMem link1 part = ok same from holds, Std.bind_ok]
    erw [sets]
    rw [Std.bind_ok, withdraws, Std.bind_ok]
    simp only [uncurry_apply_pair]
    erw [adds]
    rw [Std.bind_ok]
    erw [routes]
    rw [Std.bind_ok]
    erw [sizes]
    rw [Std.bind_ok]
    erw [gwSets]
    rw [Std.bind_ok]
    erw [configures]
    rw [Std.bind_ok, copies, Std.bind_ok, StackEffect.sync_link_due_eq]
    split <;> (rw [Std.bind_ok]; exact ⟨_, rfl⟩)

end Native

variable {p : PublicProfile} {before : p.State} {m : PublicModel p}

/-- Link takes every request of a configuration, in every reached state. -/
theorem PublicReached.link_requests_run (reached : PublicReached p before m) :
    ∃ Takes, LinkRequestsRun before.ifaceState.stack.last_now Takes ∧ Takes before.ifaceState.stack.link := by
  have whole := callNow_eq_of_le_max_instant_ms reached.lower.maxTime
  obtain ⟨target, early, stage⟩ : ∃ target, target.val ≤ before.ifaceState.stack.last_now.val ∧
      m.base.linkClock.Stage (unboundedReceive before.ifaceState.stack.link) target m.linkLog m.linkEvents := by
    rcases reached.lower.lower with ⟨stage, early, _, _⟩ | ⟨rel, _, _⟩
    · exact ⟨_, by rw [whole.2] at early; exact early, stage⟩
    · exact ⟨_, reached.lower.ready.linkClock, m.base.linkClock.of_rel rel⟩
  rw [m.base.linkClock_stage] at stage
  generalize m.base.linkCfg = cfg, m.base.mtu = mtu, m.base.medium = medium at stage
  cases medium with
  | Ip => exact ⟨_, (linkRequestsRun_bareIpLog (ahead := True) cfg _).any_receive_limit, _, _, stage.1.1⟩
  | Ethernet =>
    by_cases ipv6 : 1280 ≤ mtu.val
    · rw [configuredLinkStage_ethernet ipv6] at stage
      exact ⟨_, (linkRequestsRun_ethernet cfg _).any_receive_limit, _, _, _, early, stage.1⟩
    · rw [configuredLinkStage_disabledV6 ipv6] at stage
      exact ⟨_, (linkRequestsRun_noIpv6 cfg _).any_receive_limit, _, _, _, stage.1⟩

theorem PublicReached.stack_configure_returns (reached : PublicReached p before m) (v4 : Std.Array Cidr4 8#usize)
    (n4 : Usize) (v6 : Std.Array Cidr6 8#usize) (n6 : Usize) (routing : fictionet_layer_ip.given.Routing) :
    ∃ answer, Stack.configure before.ifaceState.stack v4 n4 v6 n6 routing = ok answer :=
  let ⟨_, runs, takes⟩ := reached.link_requests_run
  StackGlue.Poll.stack_configure_returns runs takes reached.ipRead.configReady v4 n4 v6 n6 routing

/-- The configuration an interface owes returns. -/
theorem PublicReached.routes_due_returns (reached : PublicReached p before m) :
    ∃ next, iface.InterfaceOf.routes_due before.ifaceState = ok next := by
  obtain ⟨⟨_, _⟩, run⟩ := reached.stack_configure_returns before.ifaceState.cx.addressing.v4
    before.ifaceState.cx.addressing.n4 before.ifaceState.cx.addressing.v6 before.ifaceState.cx.addressing.n6
    before.ifaceState.cx.addressing.routing
  unfold iface.InterfaceOf.routes_due
  rw [run, Std.bind_ok, uncurry_apply_pair]
  exact ⟨_, rfl⟩

/-- An interface takes or refuses any list from every reached state: `of`, `split` and `routing`
return on every list (IP's I1, I8, I9), and the `configure` after them returns
(`stack_configure_returns`). -/
private theorem PublicReached.give_ip_addrs_returns (reached : PublicReached p before m)
    (cidrs : Slice fictionet_core.addresses.Cidr) :
    ∃ answer next, iface.InterfaceOf.give_ip_addrs before.ifaceState cidrs = ok (answer, next) := by
  obtain ⟨given, listed⟩ : ∃ given, fictionet_layer_ip.given.GivenAddrs.of cidrs = ok given := by
    by_cases past : 8 < cidrs.length
    · exact ⟨_, (IpGiven.given_addrs_of_spec cidrs).1 past⟩
    · obtain ⟨_, kept, -⟩ := (IpGiven.given_addrs_of_spec cidrs).2 (by omega)
      exact ⟨_, kept⟩
  cases given with
  | none => exact ⟨_, _, set_ip_addrs_of_none listed⟩
  | some addrs =>
    obtain ⟨v4, n4, v6, n6, split, -⟩ := IpGiven.given_addrs_split_spec addrs
    by_cases off : 4 < n4.val ∨ 4 < n6.val ∨ (0 < n6.val ∧ before.ifaceState.stack.link.device_mtu.val < 1280)
    · exact ⟨_, _, set_ip_addrs_of_refused listed split off⟩
    · have fits : n4.val ≤ 4 ∧ n6.val ≤ 4 ∧ (0 < n6.val → 1280 ≤ before.ifaceState.stack.link.device_mtu.val) := by
        omega
      obtain ⟨routing, routed⟩ : ∃ routing, fictionet_layer_ip.given.GivenRoutes.routing before.ifaceState.cx.given_routes addrs =
          ok routing := ⟨_, IpGiven.given_routes_routing_spec _ _⟩
      obtain ⟨⟨accepted, stack⟩, run⟩ := reached.stack_configure_returns v4 n4 v6 n6 routing
      have configured : ∃ b mid, iface.InterfaceOf.configure before.ifaceState { v4, n4, v6, n6, routing } =
          ok (b, mid) := by
        unfold iface.InterfaceOf.configure
        rw [run, Std.bind_ok, uncurry_apply_pair]
        cases accepted <;> exact ⟨_, _, rfl⟩
      obtain ⟨b, mid, configured⟩ := configured
      by_cases holds : InterfaceHolds before.ifaceState { v4, n4, v6, n6, routing }
      · exact ⟨_, _, set_ip_addrs_of_takes listed split fits routed (.inl ⟨holds, rfl, rfl⟩)⟩
      · exact ⟨b, _, set_ip_addrs_of_takes listed split fits routed (.inr ⟨holds, configured⟩)⟩

/-- `set_ip_addrs` returns: the interface answers, and then the sockets take what it holds. -/
theorem PublicReached.setIpAddrs_returns (reached : PublicReached p before m) (set : AddressesSet p)
    (cidrs : Slice fictionet_core.addresses.Cidr) :
    (PublicAsk.setIpAddrs cidrs : PublicAsk p).Returns before := by
  change ∃ answer next told, iface.InterfaceOf.set_ip_addrs p.tcp p.udp before.ifaceState cidrs before.sockets =
    ok (answer, next, told)
  obtain ⟨answer, next, gives⟩ := reached.give_ip_addrs_returns cidrs
  obtain ⟨told, syncs⟩ := reached.pollTables.sync_sockets set next
  unfold iface.InterfaceOf.set_ip_addrs
  rw [gives, Std.bind_ok, uncurry_apply_pair]
  cases answer with
  | false => exact ⟨_, _, _, rfl⟩
  | true => simp only [reduceIte, syncs, Std.bind_ok]; exact ⟨_, _, _, rfl⟩

#print axioms PublicReached.setIpAddrs_returns
#print axioms PublicReached.routes_due_returns

end StackGlue.Poll
