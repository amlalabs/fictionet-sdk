import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollConfigureLinkReplay
import StackProofs.Top.Glue.PollEntryRoutesFactor
import LinkLayer.Top.Form.BareIp.ClockRel

/-! # `Stack.configure` on a bare IP Link

Bare IP has no Duplicate Address Detection and reads no clock: an installed
address is assigned and reported at once, and the IPv6 calls need no clock
premise. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerProgress LinkLayerBareIp LinkDriven LinkEffect
open LinkLayerForm

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- The log of `link` is at `time`, and the link's own clock at `clock`. -/
private abbrev Logged (ahead : Prop) (c₀ : _root_.Link.Calls.Config) (time : Nat) (h : LinkCrossed) (clock : U64)
    (link : lm.State) (events : List LinkConfigEv) : Prop :=
  BareIpClockRel (ahead := ahead) c₀ link time events h ∧ link.now = clock

variable {ahead : Prop}

private theorem bareIpConfigRel_address4 {c₀ : _root_.Link.Calls.Config} {h₁ : LinkCrossed} {clock : U64} {time : Nat}
    {link : lm.State} {events : List LinkConfigEv}
    (request : fictionet_interface_packets.Address4Request)
    (rel : Logged ahead c₀ time h₁ clock link events) :
    ∃ next more, Link.address4 lm.mem link request = ok next ∧
      Logged ahead c₀ time h₁ clock next (events ++ more) ∧ linkRequests6 more = [] := by
  obtain ⟨next, run, after, same⟩ := rel.1.address4_step request
  exact ⟨next, _, run, ⟨after, same.trans rel.2⟩, rfl⟩

private theorem bareIpConfigRel_request6 {c₀ : _root_.Link.Calls.Config} {h₁ : LinkCrossed}
    {clock now : U64} {time : Nat}
    {link : lm.State} {events : List LinkConfigEv}
    (request : fictionet_interface_packets.AddressRequest)
    (rel : Logged ahead c₀ time h₁ clock link events) :
    ∃ next more, discovery.Link.request lm.mem link now request = ok next ∧
      Logged ahead c₀ time h₁ clock next (events ++ more) ∧
        linkRequests6 more = [(time, readAddressRequest request)] := by
  obtain ⟨next, _, _, run, after, same⟩ := rel.1.request6_step now request
  exact ⟨next, _, run, ⟨after, same.trans rel.2⟩, rfl⟩

theorem configure_loop0_preserves_bareIpConfigRel {im : IpMemory} {c₀ : _root_.Link.Calls.Config}
    {addrs4 : Array Cidr4 8#usize} {len4 at_ : Usize} {link : lm.State} {t : _} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop0 lm.mem im.mem addrs4 len4 link at_ = ok t)
    (hrel : BareIpLogRel ahead c₀ link g₁ h₁) :
    ∃ es₁, BareIpLogRel ahead c₀ (unpackLoop0 t) (g₁ ++ es₁) h₁ ∧
      (unpackLoop0 t).now = link.now := by
  obtain ⟨es₁, ⟨rel, clock⟩, _⟩ := (configure_loop0_calls run).replay
    (Rel := Logged ahead c₀ ((linkConfigRfc c₀).latest g₁) h₁ link.now) bareIpConfigRel_address4 ⟨⟨hrel, rfl⟩, rfl⟩
  exact ⟨es₁, rel.rel, clock⟩

theorem configure_loop1_preserves_bareIpConfigRel {im : IpMemory} {c₀ : _root_.Link.Calls.Config}
    {addrs4 : Array Cidr4 8#usize} {len4 kept : Usize}
    {host host' : StackHost im} {link link' : lm.State}
    {bcasts bcasts' : Array U32 4#usize} {cnt cnt' i : Usize}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop1 lm.mem im.mem addrs4 len4 host link kept bcasts cnt i =
      ok (host', link', bcasts', cnt'))
    (hrel : BareIpLogRel ahead c₀ link g₁ h₁) :
    ∃ es₁, BareIpLogRel ahead c₀ link' (g₁ ++ es₁) h₁ ∧ link'.now = link.now := by
  obtain ⟨es₁, ⟨rel, clock⟩, _⟩ := (configure_loop1_calls run).replay
    (Rel := Logged ahead c₀ ((linkConfigRfc c₀).latest g₁) h₁ link.now) bareIpConfigRel_address4 ⟨⟨hrel, rfl⟩, rfl⟩
  exact ⟨es₁, rel.rel, clock⟩

/-- The withdrawals keep the relation, one request event for each. -/
theorem ConfigureWithdrawals.bareIpConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize} {link out : lm.State}
    {gone : List U128} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (calls : ConfigureWithdrawals addrs6 now len6 link at_ gone out) (hrel : BareIpLogRel ahead c₀ link g₁ h₁) :
    ∃ es₁, BareIpLogRel ahead c₀ out (g₁ ++ es₁) h₁ ∧ out.now = link.now ∧
      linkRequests6 es₁ = withdrawals6 ((linkConfigRfc c₀).latest g₁) gone := by
  obtain ⟨es₁, ⟨rel, clock⟩, requests⟩ := calls.replay
    (Rel := Logged ahead c₀ ((linkConfigRfc c₀).latest g₁) h₁ link.now) (fun _ => bareIpConfigRel_request6 _)
    ⟨⟨hrel, rfl⟩, rfl⟩
  exact ⟨es₁, rel.rel, clock, requests⟩

/-- The installs keep the relation, one request event for each, at any clock. -/
theorem ConfigureInstalls.bareIpConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize} {link out : lm.State}
    {added : List U128} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (calls : ConfigureInstalls addrs6 now len6 link j added out) (hrel : BareIpLogRel ahead c₀ link g₁ h₁) :
    ∃ es₁, BareIpLogRel ahead c₀ out (g₁ ++ es₁) h₁ ∧ out.now = link.now ∧
      linkRequests6 es₁ = installs6 ((linkConfigRfc c₀).latest g₁) added := by
  obtain ⟨es₁, ⟨rel, clock⟩, requests⟩ := calls.replay
    (Rel := Logged ahead c₀ ((linkConfigRfc c₀).latest g₁) h₁ link.now) (fun _ => bareIpConfigRel_request6 _)
    ⟨⟨hrel, rfl⟩, rfl⟩
  exact ⟨es₁, rel.rel, clock, requests⟩

/-- Replay `Stack.configure_loop2`, the withdrawals, on the returned tuple. -/
theorem configure_loop2_preserves_bareIpConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize}
    {link : lm.State} {t : _} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop2 lm.mem addrs6 now len6 link at_ = ok t)
    (hrel : BareIpLogRel ahead c₀ link g₁ h₁) :
    ∃ es₁, BareIpLogRel ahead c₀ (unpackLoop3 t) (g₁ ++ es₁) h₁ ∧
      (unpackLoop3 t).now = link.now := by
  obtain ⟨gone, calls⟩ := configure_loop2_calls run
  obtain ⟨es₁, rel, clock, _⟩ := calls.bareIpConfigRel hrel
  exact ⟨es₁, rel, clock⟩

/-- Replay `Stack.configure_loop3`, the installs of the missing addresses. -/
theorem configure_loop3_preserves_bareIpConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link link' : lm.State} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop3 lm.mem addrs6 now len6 link j = ok link')
    (hrel : BareIpLogRel ahead c₀ link g₁ h₁) :
    ∃ es₁, BareIpLogRel ahead c₀ link' (g₁ ++ es₁) h₁ ∧ link'.now = link.now := by
  obtain ⟨added, calls⟩ := configure_loop3_calls run
  obtain ⟨es₁, rel, clock, _⟩ := calls.bareIpConfigRel hrel
  exact ⟨es₁, rel, clock⟩

/-- The whole Link half of one accepted configuration, with its IPv6 calls. -/
theorem NativeStackConfigureStages.LinkCalls.bareIpConfigRel {im : IpMemory}
    {c₀ : _root_.Link.Calls.Config}
    {self out : stackOn! lm im} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {stages : NativeStackConfigureStages self addrs4 addrs4Len addrs6 addrs6Len routing out}
    {gone added : List U128} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (calls : stages.LinkCalls gone added) (hrel : BareIpLogRel ahead c₀ self.link g₁ h₁) :
    ∃ es₁, BareIpLogRel ahead c₀ out.link (g₁ ++ es₁) h₁ ∧
      linkRequests6 es₁ =
        withdrawals6 ((linkConfigRfc c₀).latest g₁) gone ++ installs6 ((linkConfigRfc c₀).latest g₁) added ∧
      out.link.now = self.link.now := by
  obtain ⟨one, ⟨rel, _⟩, withdrawn⟩ := calls.replay_withdrawn
    (Rel := Logged ahead c₀ ((linkConfigRfc c₀).latest g₁) h₁ self.link.now)
    bareIpConfigRel_address4
    (fun addresses rel => by
      obtain ⟨next, run, after, same⟩ := rel.1.set_ipv4_broadcasts_step addresses
      exact ⟨next, _, run, ⟨after, same.trans rel.2⟩, rfl⟩)
    (fun _ => bareIpConfigRel_request6 _) ⟨⟨hrel, rfl⟩, rfl⟩
  obtain ⟨two, after, _, installed⟩ := calls.installs.bareIpConfigRel rel.rel
  rw [rel.clock] at installed
  refine ⟨one ++ two, ?_, by rw [linkRequests6_append, withdrawn, installed], stages.linkStable.2.1⟩
  rw [stages.returned_layers.1]
  simpa [List.append_assoc] using after

/-- Replay the full 5-stage Link half of native `Stack.configure` into
`BareIpLogRel ahead c₀` with **zero clock premise**, exposing unchanged `now`,
`medium = .Ip`, and BOTH outgoing Link MTUs (`device_mtu`, `nd.link_mtu`). -/
theorem stack_configure_link_preserves_bareIpConfigRel {im : IpMemory}
    {c₀ : _root_.Link.Calls.Config}
    {self out : stackOn! lm im} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (hcfg : Stack.configure lm.mem im.mem self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (hrel : BareIpLogRel ahead c₀ self.link g₁ h₁) :
    ∃ es₁, BareIpLogRel ahead c₀ out.link (g₁ ++ es₁) h₁ ∧
      out.link.now = self.link.now ∧
      out.link.medium = .Ip ∧
      out.link.device_mtu = self.link.device_mtu ∧
      out.link.nd.link_mtu = self.link.nd.link_mtu := by
  obtain ⟨stages⟩ := Stack_configure_native_stages hcfg
  obtain ⟨gone, added, calls⟩ := stages.linkCalls
  obtain ⟨es₁, after, _, clock⟩ := calls.bareIpConfigRel hrel
  obtain ⟨_, hD0, _, hL0, _, _⟩ := hrel.outgoing_mtus
  obtain ⟨hMed, hD1, _, hL1, _, _⟩ := after.outgoing_mtus
  have hDmtu : out.link.device_mtu = self.link.device_mtu := UScalar.eq_of_val_eq (hD1.trans hD0.symm)
  exact ⟨es₁, after, clock, hMed, hDmtu, by rw [hL1, hL0, hDmtu]⟩

/-- The IPv6 address rows of a Link under `BareIpConfigRel`. -/
theorem _root_.LinkLayerForm.BareIpConfigRel.rows_fit {c₀ : _root_.Link.Calls.Config} {s : lm.State}
    {l : List LinkConfigEv} {h : LinkCrossed} (rel : BareIpConfigRel c₀ s l h) :
    s.nd.own_len.val ≤ 4 ∧ ((LinkAddress6.held6 s).map nd.Own.address).Nodup := by
  obtain ⟨_, body⟩ := rel
  exact ⟨body.inv.own_len_le, body.inv.own_nodup⟩

#print axioms configure_loop0_preserves_bareIpConfigRel
#print axioms configure_loop1_preserves_bareIpConfigRel
#print axioms ConfigureWithdrawals.bareIpConfigRel
#print axioms ConfigureInstalls.bareIpConfigRel
#print axioms configure_loop2_preserves_bareIpConfigRel
#print axioms configure_loop3_preserves_bareIpConfigRel
#print axioms NativeStackConfigureStages.LinkCalls.bareIpConfigRel
#print axioms stack_configure_link_preserves_bareIpConfigRel
#print axioms BareIpConfigRel.rows_fit

end StackGlue.Poll
