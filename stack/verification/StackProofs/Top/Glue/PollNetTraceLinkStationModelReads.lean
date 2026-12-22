import LinkLayer.Top.Form.Address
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

export LinkLayerForm (linkAddress linkConfigRuns_address linkConfigRuns_event_address
  linkAddress_fixed effectiveConfig_fixed)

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

#print axioms LinkConfigRel.address_at
#print axioms LinkClockRel.address_at
#print axioms DisabledV6EthConfigRel.address_at

end StackGlue.Poll
