import StackProofs.Top.Glue.PollEntryLinkConfigSpec
import StackProofs.Top.Glue.PollEntryLinkClockSpec
import StackProofs.Top.Glue.PollEntryDisabledV6ConfiguredSpec

/-! # The station address at each place of a Link history

The history says which address the station had at each event: the last one set
before it, or the one it started with. What was taken or sent before a setter
keeps the address it had. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The station's address after the events `l`. -/
def linkAddress (c₀ : _root_.Link.Calls.Config) (l : List LinkConfigEv) : LinkStationAddress :=
  l.foldl (fun now ev => match ev with
    | .directSetAddress address => address
    | _ => now) (.ofConfig c₀)

/-- The address in the rule's state is the one its history gives. -/
theorem linkConfigRuns_address {c₀ : _root_.Link.Calls.Config} {l : List LinkConfigEv} {cs : LinkConfigState}
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    cs.address = linkAddress c₀ l := by
  induction runs with
  | nil start => subst start; rfl
  | @snoc _ _ _ ev _ step ih =>
    rw [linkAddress, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases ev with
    | normal _ | directAddress4 _ | directRequest6 _ _ _ _ => exact step.2.2.trans ih
    | directSetIpv4Broadcasts _ => rw [step]; exact ih
    | directSetAddress _ => rw [step]
    | directLearn4 _ _ _ => rw [step.2]; exact ih

/-- Every event of the Link rule ran at the address its past gives, whatever was set later. -/
theorem linkConfigRuns_event_address {c₀ : _root_.Link.Calls.Config} {past later : List LinkConfigEv}
    {ev : _root_.Link.Calls.Ev} {cs : LinkConfigState}
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) (past ++ .normal ev :: later) cs) :
    ∃ before after : LinkConfigState,
      Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) past before ∧
      _root_.Link.Calls.Step
        (LinkDriven.withBroadcasts (withStation c₀ (linkAddress c₀ past)) before.broadcasts)
        before.state ev after.state := by
  obtain ⟨before, first, rest⟩ := LinkLayerProgress.runs_split_append runs
  obtain ⟨after, step, _⟩ := LinkLayerProgress.runs_cons_split rest
  refine ⟨before, after, first, ?_⟩
  rw [← linkConfigRuns_address first]
  exact step.1

/-- A history with no setter has the address it started with: the fixed reading. -/
theorem linkAddress_fixed {c₀ : _root_.Link.Calls.Config} {l : List LinkConfigEv}
    (none_set : ∀ address, .directSetAddress address ∉ l) : linkAddress c₀ l = .ofConfig c₀ := by
  suffices same : ∀ now, l.foldl (fun now ev => match ev with
      | .directSetAddress address => address
      | _ => now) now = now from same _
  induction l with
  | nil => exact fun _ => rfl
  | cons ev rest ih =>
    intro now
    rw [List.foldl_cons]
    cases ev with
    | directSetAddress address => exact absurd (List.mem_cons_self) (none_set address)
    | _ => exact ih (fun address held => none_set address (List.mem_cons_of_mem _ held)) now

/-- With no setter the rule runs at the station of `c₀`, as it did before the address could move. -/
theorem effectiveConfig_fixed {c₀ : _root_.Link.Calls.Config} {l : List LinkConfigEv} {cs : LinkConfigState}
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (none_set : ∀ address, .directSetAddress address ∉ l) :
    effectiveConfig c₀ cs = LinkDriven.withBroadcasts c₀ cs.broadcasts := by
  rw [effectiveConfig, linkConfigRuns_address runs, linkAddress_fixed none_set, withStation_ofConfig]

/-- The Link has the address its history gives. -/
def LinkAddressAt (c₀ : _root_.Link.Calls.Config) (l : List LinkConfigEv) (s : ArrayLink) : Prop :=
  (linkAddress c₀ l).hw = s.address.val.map _root_.Link.ofWire ∧ (linkAddress c₀ l).mac = macOf s.address

theorem LinkConfigRel.address_at {c₀ : _root_.Link.Calls.Config} {s : ArrayLink} {l : List LinkConfigEv}
    {h : LinkCrossed} (rel : LinkConfigRel c₀ s l h) : LinkAddressAt c₀ l s := by
  obtain ⟨cs, body⟩ := rel
  rw [LinkAddressAt, ← linkConfigRuns_address body.runs]
  exact ⟨body.inv.station_hw, body.inv.station_mac⟩

theorem LinkClockRel.address_at {c₀ : _root_.Link.Calls.Config} {s : ArrayLink} {targetClock : U64}
    {l : List LinkConfigEv} {h : LinkCrossed} (rel : LinkClockRel c₀ s targetClock l h) :
    LinkAddressAt c₀ l s := by
  obtain ⟨cs, body⟩ := rel
  exact LinkConfigRel.address_at (s := { s with now := targetClock }) ⟨cs, body.at_target⟩

theorem DisabledV6EthConfigRel.address_at {c₀ : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List LinkConfigEv} {h : LinkCrossed} (rel : DisabledV6EthConfigRel c₀ s l h) :
    LinkAddressAt c₀ l s := by
  obtain ⟨cs, body⟩ := rel
  rw [LinkAddressAt, ← linkConfigRuns_address body.runs]
  exact ⟨body.inv.shadow.station_hw, body.inv.shadow.station_mac⟩

#print axioms linkConfigRuns_address
#print axioms linkConfigRuns_event_address
#print axioms linkAddress_fixed
#print axioms effectiveConfig_fixed
#print axioms LinkConfigRel.address_at
#print axioms LinkClockRel.address_at
#print axioms DisabledV6EthConfigRel.address_at

end StackGlue.Poll
