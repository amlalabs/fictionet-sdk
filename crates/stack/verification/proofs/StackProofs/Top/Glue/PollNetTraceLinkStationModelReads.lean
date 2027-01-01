import StackProofs.Acceptance.OnMemory
import LinkLayer.Top.Form.Address
import LinkLayer.Top.StateReads

/-! # The station address at each place of a Link history

The history says which address the station had at each event: the last one set
before it, or the one it started with. What was taken or sent before a setter
keeps the address it had. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerTop
open LinkLayerForm

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- The Link has the address its history gives. -/
def LinkAddressAt (c₀ : _root_.Link.Calls.Config) (l : List LinkConfigEv) (s : lm.State) : Prop :=
  (linkAddress c₀ l).hw = s.address.val.map _root_.Link.ofWire ∧ (linkAddress c₀ l).mac = macOf s.address

private theorem address_read {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv} {cs : LinkConfigState}
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) (reads : EthernetReads s cs) :
    LinkAddressAt c₀ l s := by
  rw [LinkAddressAt, ← linkConfigRuns_address runs]
  exact ⟨reads.hw, reads.mac⟩

theorem _root_.LinkLayerForm.LinkClockRel.address_at {c₀ : _root_.Link.Calls.Config} {s : lm.State} {targetClock : U64}
    {l : List LinkConfigEv} {h : LinkCrossed} (rel : LinkClockRel c₀ s targetClock l h) : LinkAddressAt c₀ l s :=
  let ⟨_, runs, reads⟩ := rel.reads; address_read runs reads

theorem _root_.LinkLayerForm.LinkConfigRel.address_at {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv}
    {h : LinkCrossed} (rel : LinkConfigRel c₀ s l h) : LinkAddressAt c₀ l s :=
  (LinkClockRel.of_linkConfigRel rel).address_at

theorem _root_.LinkLayerForm.DisabledV6EthConfigRel.address_at {c₀ : _root_.Link.Calls.Config} {s : lm.State}
    {l : List LinkConfigEv} {h : LinkCrossed} (rel : DisabledV6EthConfigRel c₀ s l h) : LinkAddressAt c₀ l s :=
  let ⟨_, runs, reads, _⟩ := rel.reads; address_read runs reads

#print axioms LinkConfigRel.address_at
#print axioms LinkClockRel.address_at
#print axioms DisabledV6EthConfigRel.address_at

end StackGlue.Poll
