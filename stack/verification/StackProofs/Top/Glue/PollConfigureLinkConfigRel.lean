import StackProofs.Top.Glue.PollConfigureLinkReplay
import StackProofs.Top.Glue.PollEntryRoutesFactor
import LinkLayer.Top.Form.Ethernet.Rel
import LinkLayer.Top.Form.Setters.Withdraw6

/-! # `Stack.configure` on an IPv6-capable Ethernet Link

The Link calls of an accepted configuration, replayed into `LinkConfigRel`:
the IPv4 addresses, the directed broadcasts, the IPv6 withdrawals, and the
installs of the addresses not held. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

private theorem linkConfigRel_address4 {c₀ : _root_.Link.Calls.Config} {h₁ : LinkCrossed} {clock : U64}
    {link : StackDriven.LinkState} {events : List LinkConfigEv}
    (request : fictionet_interface_packets.Address4Request)
    (rel : LinkConfigRel c₀ link events h₁ ∧ link.now = clock) :
    ∃ next more, Link.address4 StackEffect.Tx.linkMem link request = ok next ∧
      (LinkConfigRel c₀ next (events ++ more) h₁ ∧ next.now = clock) ∧ linkRequests6 more = [] := by
  obtain ⟨next, run, after⟩ := rel.1.address4_step request
  exact ⟨next, _, run, ⟨after, (link_address4_native_frame run).2.1.trans rel.2⟩, rfl⟩

private theorem linkConfigRel_broadcasts {c₀ : _root_.Link.Calls.Config} {h₁ : LinkCrossed} {clock : U64}
    {link : StackDriven.LinkState} {events : List LinkConfigEv} (addresses : Slice U32)
    (rel : LinkConfigRel c₀ link events h₁ ∧ link.now = clock) :
    ∃ next more, Link.set_ipv4_broadcasts StackEffect.Tx.linkMem link addresses = ok next ∧
      (LinkConfigRel c₀ next (events ++ more) h₁ ∧ next.now = clock) ∧ linkRequests6 more = [] := by
  obtain ⟨next, run, after⟩ := rel.1.set_ipv4_broadcasts_step addresses
  exact ⟨next, _, run, ⟨after, (set_ipv4_broadcasts_keeps run).1.2.1.trans rel.2⟩, rfl⟩

private theorem linkConfigRel_withdraw {c₀ : _root_.Link.Calls.Config} {h₁ : LinkCrossed} {clock now : U64}
    {link : StackDriven.LinkState} {events : List LinkConfigEv} (address : U128)
    (rel : LinkConfigRel c₀ link events h₁ ∧ link.now = clock) :
    ∃ next more, discovery.Link.request StackEffect.Tx.linkMem link now (.Withdraw address) = ok next ∧
      (LinkConfigRel c₀ next (events ++ more) h₁ ∧ next.now = clock) ∧
        linkRequests6 more = withdrawals6 clock.val [address] := by
  obtain ⟨next, _, _, run, after⟩ := rel.1.request6_step (.Withdraw address)
  rw [request6_withdraw_ignores_now link link.now now address] at run
  exact ⟨next, _, run, ⟨after, (request6_keeps run).1.2.1.trans rel.2⟩, by rw [rel.2]; rfl⟩

/-! ## Native `Stack.configure` Link-loop replay into `LinkConfigRel` -/

/-- Replay `Stack.configure_loop0` (`Link.address4 (.Withdraw held)` for each address left out)
into `LinkConfigRel c₀` with zero clock premise and unchanged Link-to-IP `h₁`. -/
theorem configure_loop0_preserves_linkConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs4 : Array Cidr4 8#usize} {len4 at_ : Usize} {link : StackDriven.LinkState} {t : _} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop0 addrs4 len4 link at_ = ok t)
    (hrel : LinkConfigRel c₀ link g₁ h₁) :
    ∃ es₁, LinkConfigRel c₀ (unpackLoop0 t) (g₁ ++ es₁) h₁ ∧
      (unpackLoop0 t).now = link.now := by
  obtain ⟨es₁, ⟨rel, clock⟩, _⟩ := (configure_loop0_calls run).replay
    (Rel := fun s l => LinkConfigRel c₀ s l h₁ ∧ s.now = link.now) linkConfigRel_address4 ⟨hrel, rfl⟩
  exact ⟨es₁, rel, clock⟩

/-- Replay the Link half of `Stack.configure_loop1` (repeated `Link.address4 (.Install ...)`)
into `LinkConfigRel c₀` with zero clock premise and unchanged Link-to-IP `h₁`. -/
theorem configure_loop1_preserves_linkConfigRel {R MB : Usize} {c₀ : _root_.Link.Calls.Config}
    {addrs4 : Array Cidr4 8#usize} {len4 kept : Usize}
    {host host' : StackHost R MB} {link link' : StackDriven.LinkState}
    {bcasts bcasts' : Array U32 4#usize} {cnt cnt' i : Usize}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop1 addrs4 len4 host link kept bcasts cnt i =
      ok (host', link', bcasts', cnt'))
    (hrel : LinkConfigRel c₀ link g₁ h₁) :
    ∃ es₁, LinkConfigRel c₀ link' (g₁ ++ es₁) h₁ ∧ link'.now = link.now := by
  obtain ⟨es₁, ⟨rel, clock⟩, _⟩ := (configure_loop1_calls run).replay
    (Rel := fun s l => LinkConfigRel c₀ s l h₁ ∧ s.now = link.now) linkConfigRel_address4 ⟨hrel, rfl⟩
  exact ⟨es₁, rel, clock⟩

/-- The withdrawals keep `LinkConfigRel`, one request event for each. -/
theorem ConfigureWithdrawals.linkConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize} {link out : StackDriven.LinkState}
    {gone : List U128} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (calls : ConfigureWithdrawals addrs6 now len6 link at_ gone out) (hrel : LinkConfigRel c₀ link g₁ h₁) :
    ∃ es₁, LinkConfigRel c₀ out (g₁ ++ es₁) h₁ ∧ out.now = link.now ∧
      linkRequests6 es₁ = withdrawals6 link.now.val gone := by
  obtain ⟨es₁, ⟨rel, clock⟩, requests⟩ := calls.replay
    (Rel := fun s l => LinkConfigRel c₀ s l h₁ ∧ s.now = link.now) linkConfigRel_withdraw ⟨hrel, rfl⟩
  exact ⟨es₁, rel, clock, requests⟩

/-- The installs keep `LinkConfigRel`, one request event for each. The clock
matters only where an address was missing. -/
theorem ConfigureInstalls.linkConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize} {link out : StackDriven.LinkState}
    {added : List U128} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (calls : ConfigureInstalls addrs6 now len6 link j added out) (hClock : added = [] ∨ now = link.now)
    (hrel : LinkConfigRel c₀ link g₁ h₁) :
    ∃ es₁, LinkConfigRel c₀ out (g₁ ++ es₁) h₁ ∧ out.now = link.now ∧
      linkRequests6 es₁ = installs6 link.now.val added := by
  rcases hClock with rfl | rfl
  · rw [calls.none_added]
    exact ⟨[], by simpa using hrel, rfl, rfl⟩
  · obtain ⟨es₁, ⟨rel, clock⟩, requests⟩ := calls.replay (time := link.now.val)
      (Rel := fun s l => LinkConfigRel c₀ s l h₁ ∧ s.now = link.now)
      (fun address rel => by
        obtain ⟨next, _, _, run, after⟩ := rel.1.request6_step (.Install address false none none)
        have clock := (request6_keeps run).1.2.1.trans rel.2
        rw [rel.2] at run after
        exact ⟨next, _, run, ⟨after, clock⟩, rfl⟩)
      ⟨hrel, rfl⟩
    exact ⟨es₁, rel, clock, requests⟩

/-- Replay `Stack.configure_loop2`, the withdrawals, on the returned tuple. -/
theorem configure_loop2_preserves_linkConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize}
    {link : StackDriven.LinkState} {t : _} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop2 addrs6 now len6 link at_ = ok t)
    (hrel : LinkConfigRel c₀ link g₁ h₁) :
    ∃ es₁, LinkConfigRel c₀ (unpackLoop3 t) (g₁ ++ es₁) h₁ ∧
      (unpackLoop3 t).now = link.now := by
  obtain ⟨gone, calls⟩ := configure_loop2_calls run
  obtain ⟨es₁, rel, clock, _⟩ := calls.linkConfigRel hrel
  exact ⟨es₁, rel, clock⟩

/-- Replay `Stack.configure_loop3`, the installs of the missing addresses. -/
theorem configure_loop3_preserves_linkConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link link' : StackDriven.LinkState} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop3 addrs6 now len6 link j = ok link')
    (hClock : len6.val ≤ j.val ∨ now = link.now)
    (hrel : LinkConfigRel c₀ link g₁ h₁) :
    ∃ es₁, LinkConfigRel c₀ link' (g₁ ++ es₁) h₁ ∧ link'.now = link.now := by
  obtain ⟨added, calls⟩ := configure_loop3_calls run
  obtain ⟨es₁, rel, clock, _⟩ := calls.linkConfigRel (hClock.imp_left calls.none_asked) hrel
  exact ⟨es₁, rel, clock⟩

/-- The whole Link half of one accepted configuration, with its IPv6 calls.
The clocks must agree only where an address was installed. -/
theorem NativeStackConfigureStages.LinkCalls.linkConfigRel {R MB : Usize}
    {c₀ : _root_.Link.Calls.Config}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {stages : NativeStackConfigureStages self addrs4 addrs4Len addrs6 addrs6Len routing out}
    {gone added : List U128} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (calls : stages.LinkCalls gone added) (hClock : added = [] ∨ self.last_now = self.link.now)
    (hrel : LinkConfigRel c₀ self.link g₁ h₁) :
    ∃ es₁, LinkConfigRel c₀ out.link (g₁ ++ es₁) h₁ ∧
      linkRequests6 es₁ = withdrawals6 self.link.now.val gone ++ installs6 self.link.now.val added ∧
      out.link.now = self.link.now ∧ out.link.medium = self.link.medium := by
  obtain ⟨one, ⟨rel, clock⟩, withdrawn⟩ := calls.replay_withdrawn (time := self.link.now.val)
    (Rel := fun s l => LinkConfigRel c₀ s l h₁ ∧ s.now = self.link.now)
    linkConfigRel_address4 linkConfigRel_broadcasts linkConfigRel_withdraw ⟨hrel, rfl⟩
  obtain ⟨two, rel, _, installed⟩ := calls.installs.linkConfigRel (by rwa [clock]) rel
  rw [clock] at installed
  refine ⟨one ++ two, ?_, by rw [linkRequests6_append, withdrawn, installed],
    stages.linkStable.2.1, stages.linkStable.1⟩
  rw [stages.returned_layers.1]
  simpa [List.append_assoc] using rel

/-- Replay the full 5-stage Link half of native `Stack.configure` into `LinkConfigRel c₀`
under the exact weakest clock premise `addrs6Len = 0#usize ∨ self.last_now = self.link.now`:
pure IPv4 address/broadcast reconfigurations (`addrs6Len = 0#usize`) require zero clock
premise, and IPv6 installations require `self.last_now = self.link.now`. Leaves
Link-to-IP history `h₁`, `link.now`, and `link.medium` unchanged. -/
theorem stack_configure_link_preserves_linkConfigRel {R MB : Usize}
    {c₀ : _root_.Link.Calls.Config}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (hClock : addrs6Len = 0#usize ∨ self.last_now = self.link.now)
    (hrel : LinkConfigRel c₀ self.link g₁ h₁) :
    ∃ es₁, LinkConfigRel c₀ out.link (g₁ ++ es₁) h₁ ∧
      out.link.now = self.link.now ∧ out.link.medium = self.link.medium := by
  obtain ⟨stages⟩ := Stack_configure_native_stages hcfg
  obtain ⟨gone, added, calls⟩ := stages.linkCalls
  obtain ⟨es₁, rel, _, clock, medium⟩ := calls.linkConfigRel (hClock.imp_left calls.none_asked) hrel
  exact ⟨es₁, rel, clock, medium⟩

/-- The IPv6 address rows of a Link under `LinkConfigRel`. -/
theorem _root_.LinkLayerForm.LinkConfigRel.rows_fit {c₀ : _root_.Link.Calls.Config} {s : StackDriven.LinkState}
    {l : List LinkConfigEv} {h : LinkCrossed} (rel : LinkConfigRel c₀ s l h) :
    s.nd.own_len.val ≤ 4 ∧ ((heldOwn s).map nd.Own.address).Nodup := by
  obtain ⟨_, body⟩ := rel
  exact ⟨body.inv.own_len_le, body.inv.own_nodup⟩

#print axioms configure_loop0_preserves_linkConfigRel
#print axioms configure_loop1_preserves_linkConfigRel
#print axioms ConfigureWithdrawals.linkConfigRel
#print axioms ConfigureInstalls.linkConfigRel
#print axioms configure_loop2_preserves_linkConfigRel
#print axioms configure_loop3_preserves_linkConfigRel
#print axioms NativeStackConfigureStages.LinkCalls.linkConfigRel
#print axioms stack_configure_link_preserves_linkConfigRel
#print axioms LinkConfigRel.rows_fit

end StackGlue.Poll
