import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import LinkLayer.Top.Form.DisabledV6.Clock
import LinkLayer.Top.ReachedClock

/-! # The stack's calls on Ethernet under MTU 1280, with the stack's clock ahead of the link's -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerDisabledV6Eth LinkDriven LinkEffect
open LinkLayerForm

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- `Stack.configure` keeps the relation at the same later clock, and the Link's own. -/
theorem stack_configure_link_preserves_disabledV6EthClockRel {im : IpMemory} {c₀ : _root_.Link.Calls.Config}
    {self out : stackOn! lm im} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing} {t : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (run : Stack.configure lm.mem im.mem self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (rel : DisabledV6EthClockRel c₀ self.link t l h) :
    ∃ more, DisabledV6EthClockRel c₀ out.link t (l ++ more) h ∧ out.link.now = self.link.now := by
  obtain ⟨stages⟩ := Stack_configure_native_stages run
  obtain ⟨gone, added, calls⟩ := stages.linkCalls
  obtain ⟨one, ⟨rel, clock⟩, _⟩ := calls.replay_withdrawn (before := clocked self) (time := t)
    (Rel := fun s l => DisabledV6EthClockRel c₀ s t l h ∧ s.now = self.link.now)
    (fun request ⟨rel, clock⟩ => by
      obtain ⟨next, native, after, kept⟩ := rel.address4_step request
      exact ⟨next, _, native, ⟨after, kept.trans clock⟩, rfl⟩)
    (fun addresses ⟨rel, clock⟩ => by
      obtain ⟨next, native, after, kept⟩ := rel.set_ipv4_broadcasts_step addresses
      exact ⟨next, _, native, ⟨after, kept.trans clock⟩, rfl⟩)
    (fun address rel => ⟨_, _, rel.1.request6_run self.last_now (.Withdraw address),
      ⟨rel.1.request6_step self.last_now (.Withdraw address), rel.2⟩, rfl⟩)
    ⟨rel, rfl⟩
  obtain ⟨two, ⟨rel, _⟩, _⟩ := calls.installs.replay (time := t)
    (Rel := fun s l => DisabledV6EthClockRel c₀ s t l h ∧ s.now = self.link.now)
    (fun address rel => ⟨_, _, rel.1.request6_run self.last_now (.Install address false none none),
      ⟨rel.1.request6_step self.last_now (.Install address false none none), rel.2⟩, rfl⟩)
    ⟨rel, clock⟩
  refine ⟨one ++ two, ?_, stages.linkStable.2.1⟩
  rw [stages.returned_layers.1]
  simpa [List.append_assoc] using rel

/-- The staged laws of a Link without IPv6 whose clock may be behind the stack's. The bridges are those of
`linkStagedClockLaws_of_ethernetClock`: they read the medium and the two clocks. -/
def linkStagedClockLaws_of_disabledV6Clock (lm : _root_.Link.Calls.LinkMemory) (im : IpMemory) (c₀ : _root_.Link.Calls.Config) :
    LinkStagedClockLaws lm im (DisabledV6EthConfigRel c₀) where
  Stage link t l h := DisabledV6EthClockRel c₀ link t l h
  atTarget link t := { link with now := t }
  of_rel rel := .of_configRel rel
  to_rel stage := stage.to_configRel
  at_target stage := stage.at_target
  clock_le stage := stage.clock_le
  atTarget_clock _ := rfl
  atTarget_fields _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  atTarget_rows _ := rfl
  configure_batch := by
    intro before out addrs4 addrs4Len addrs6 addrs6Len routing t₀ g h rel early _ run
    obtain ⟨more, after, _⟩ := stack_configure_link_preserves_disabledV6EthClockRel run rel
    exact ⟨t₀, more, by rw [(stack_configure_factor run).2.2.2.2]; exact early,
      after⟩
  arrive_bridge below := fun rel reached =>
    ReachedClock.arrive rel.clock_le reached (disabledV6EthConfigRel_readback rel.at_target).1 below
  pull_bridge := fun rel reached => ReachedClock.pull rel.clock_le reached
  prepare_bridge := fun rel reached => ReachedClock.prepare rel.clock_le reached
  advance_bridge := fun rel reached => ReachedClock.advance rel.clock_le reached
  prepare_lower_bridge := fun rel hreach =>
    stack_prepare_lower_eq_at_link_target _ rel.clock_le hreach

end StackGlue.Poll
