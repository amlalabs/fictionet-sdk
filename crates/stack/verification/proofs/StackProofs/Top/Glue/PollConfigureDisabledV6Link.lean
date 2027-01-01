import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollConfigureLinkReplay
import StackProofs.Top.Glue.PollEntryRoutesFactor
import LinkLayer.Top.Form.DisabledV6.Rel

/-! # `Stack.configure` on an Ethernet Link with IPv6 off

Below an MTU of 1,280 the Link holds no IPv6 address. Nothing is withdrawn,
every address asked for is requested, and each request leaves the Link as
it was. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerDisabledV6Eth LinkDriven LinkEffect
open LinkLayerForm

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

private theorem disabledV6EthConfigRel_address4 {c₀ : _root_.Link.Calls.Config} {h₁ : LinkCrossed}
    {clock : U64} {link : lm.State} {events : List LinkConfigEv}
    (request : fictionet_interface_packets.Address4Request)
    (rel : DisabledV6EthConfigRel c₀ link events h₁ ∧ link.now = clock) :
    ∃ next more, Link.address4 lm.mem link request = ok next ∧
      (DisabledV6EthConfigRel c₀ next (events ++ more) h₁ ∧ next.now = clock) ∧ linkRequests6 more = [] := by
  obtain ⟨next, run, after⟩ := rel.1.address4_step request
  exact ⟨next, _, run, ⟨after, (link_address4_native_frame run).2.1.trans rel.2⟩, rfl⟩

/-- The withdrawals keep the relation, one request event for each. -/
theorem ConfigureWithdrawals.disabledV6EthConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize} {link out : lm.State}
    {gone : List U128} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (calls : ConfigureWithdrawals addrs6 now len6 link at_ gone out) (hrel : DisabledV6EthConfigRel c₀ link g₁ h₁) :
    ∃ es₁, DisabledV6EthConfigRel c₀ out (g₁ ++ es₁) h₁ ∧ out = link ∧ gone = [] ∧
      linkRequests6 es₁ = withdrawals6 link.now.val gone := by
  obtain ⟨_, body⟩ := id hrel
  have empty : ¬ at_ < link.nd.own_len := by
    rw [body.inv.nd_empty.own_len_zero]
    intro less
    exact Nat.not_lt_zero _ less
  cases calls with
  | done _ => exact ⟨[], by simpa using hrel, rfl, rfl, rfl⟩
  | kept more | withdrawn more => exact absurd more empty

/-- The installs keep the relation, one request event for each, at any clock. -/
theorem ConfigureInstalls.disabledV6EthConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize} {link out : lm.State}
    {added : List U128} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (calls : ConfigureInstalls addrs6 now len6 link j added out) (hrel : DisabledV6EthConfigRel c₀ link g₁ h₁) :
    ∃ es₁, DisabledV6EthConfigRel c₀ out (g₁ ++ es₁) h₁ ∧ out = link ∧
      linkRequests6 es₁ = installs6 link.now.val added := by
  obtain ⟨es₁, ⟨rel, same⟩, requests⟩ := calls.replay (time := link.now.val)
    (Rel := fun s l => DisabledV6EthConfigRel c₀ s l h₁ ∧ s = link)
    (fun address rel => by
      obtain ⟨rel, rfl⟩ := rel
      obtain ⟨run, after⟩ := rel.request6_step now (.Install address false none none)
      exact ⟨_, _, run, ⟨after, rfl⟩, rfl⟩)
    ⟨hrel, rfl⟩
  exact ⟨es₁, rel, same, requests⟩

/-- The whole Link half of one accepted configuration, with its IPv6 calls. -/
theorem NativeStackConfigureStages.LinkCalls.disabledV6EthConfigRel {im : IpMemory}
    {c₀ : _root_.Link.Calls.Config}
    {self out : stackOn! lm im} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {stages : NativeStackConfigureStages self addrs4 addrs4Len addrs6 addrs6Len routing out}
    {gone added : List U128} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (calls : stages.LinkCalls gone added) (hrel : DisabledV6EthConfigRel c₀ self.link g₁ h₁) :
    ∃ es₁, DisabledV6EthConfigRel c₀ out.link (g₁ ++ es₁) h₁ ∧
      linkRequests6 es₁ = withdrawals6 self.link.now.val gone ++ installs6 self.link.now.val added ∧
      out.link.now = self.link.now ∧ gone = [] := by
  obtain ⟨_, body⟩ := id hrel
  obtain ⟨one, ⟨rel, clock⟩, withdrawn⟩ := calls.replay_withdrawn (time := self.link.now.val)
    (Rel := fun s l => DisabledV6EthConfigRel c₀ s l h₁ ∧ s.now = self.link.now)
    disabledV6EthConfigRel_address4
    (fun addresses rel => by
      obtain ⟨next, run, after⟩ := rel.1.set_ipv4_broadcasts_step addresses
      exact ⟨next, _, run, ⟨after, (set_ipv4_broadcasts_keeps run).1.2.1.trans rel.2⟩, rfl⟩)
    (fun address rel => by
      obtain ⟨run, after⟩ := rel.1.request6_step self.last_now (.Withdraw address)
      exact ⟨_, _, run, ⟨after, rel.2⟩, by rw [rel.2]; rfl⟩)
    ⟨hrel, rfl⟩
  obtain ⟨two, after, same, installed⟩ := calls.installs.disabledV6EthConfigRel rel
  rw [clock] at installed
  refine ⟨one ++ two, ?_, by rw [linkRequests6_append, withdrawn, installed], stages.linkStable.2.1,
    calls.none_held body.inv.nd_empty.own_len_zero⟩
  rw [stages.returned_layers.1]
  simpa [List.append_assoc] using after

/-- The IPv6 address rows of a Link under `DisabledV6EthConfigRel`. -/
theorem _root_.LinkLayerForm.DisabledV6EthConfigRel.rows_fit {c₀ : _root_.Link.Calls.Config} {s : lm.State}
    {l : List LinkConfigEv} {h : LinkCrossed} (rel : DisabledV6EthConfigRel c₀ s l h) :
    s.nd.own_len.val ≤ 4 ∧ ((LinkAddress6.held6 s).map nd.Own.address).Nodup := by
  obtain ⟨_, body⟩ := rel
  have empty := body.inv.nd_empty.own_len_zero
  exact ⟨by rw [empty]; exact Nat.zero_le _, by rw [LinkAddress6.held6, empty]; exact List.nodup_nil⟩

#print axioms ConfigureWithdrawals.disabledV6EthConfigRel
#print axioms ConfigureInstalls.disabledV6EthConfigRel
#print axioms NativeStackConfigureStages.LinkCalls.disabledV6EthConfigRel
#print axioms DisabledV6EthConfigRel.rows_fit

end StackGlue.Poll
