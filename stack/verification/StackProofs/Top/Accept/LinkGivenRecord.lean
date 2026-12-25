import StackProofs.Top.Glue.PollConfigureGiven
import LinkLayer.Top.Given6
import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Glue.PollNetTraceLinkHeld

/-! # IPv6 settings in the public Link record -/

open Aeneas.Std fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackAccept StackGlue.Poll LinkLayerForm

variable {p : PublicProfile}

private theorem given6_reading {log : List LinkConfigEv} {address : _root_.Link.Bytes} :
    StackAccept.Given6 (log.map linkEventOf) address ↔ LinkLayerForm.Given6 log address := by
  unfold StackAccept.Given6 LinkLayerForm.Given6
  rw [List.filterMap_map]
  apply Iff.of_eq
  apply congrArg (· = some true)
  apply congrArg List.getLast?
  apply congrArg (fun reads => log.filterMap reads)
  funext event
  cases event with
  | normal native =>
    cases native <;> try rfl
    case request _ asked _ _ => cases asked <;> rfl
  | directRequest6 _ asked _ _ => cases asked <;> rfl
  | _ => rfl

/-- Removing the constructor prefix preserves the last IPv6 setting when that prefix contains no
request about the address. Both logs use the same install and withdrawal reading. -/
theorem given6_public_record {log : List LinkConfigEv} {n : Nat} {address : _root_.Link.Bytes}
    (initial : ∀ e ∈ log.take n, asks6 address e = none)
    (given : LinkLayerForm.Given6 log address) :
    StackAccept.Given6 ((log.drop n).map linkEventOf) address := by
  apply given6_reading.mpr
  have empty := List.filterMap_eq_nil_iff.mpr initial
  unfold LinkLayerForm.Given6 at given ⊢
  rw [← List.take_append_drop n log, List.filterMap_append, empty, List.nil_append] at given
  exact given

/-- The state reached by the native Link log reads each IPv6 address from an actual row. -/
theorem link_own6_from_rows {cfg : _root_.Link.Calls.Config} {mtu : U32} {medium : fictionet_layer_link.Medium}
    {link : StackDriven.LinkState} {log : List LinkConfigEv}
    {events : List PollLinkEv}
    (rel : configuredLinkLogRelForMedium cfg mtu medium True link log events) :
    ∃ cs, Machines.Rfc.Runs (· = linkConfigInit cfg) (LinkConfigStep cfg) log cs ∧
      ∀ own ∈ cs.state.nd.own, ∃ a ∈ heldAddrs6 link, own.address.toList = LinkLayerState.bytes16 a := by
  cases medium with
  | Ip =>
    obtain ⟨cs, state⟩ := rel.1
    refine ⟨cs, state.runs, ?_⟩
    intro own here
    rw [state.inv.own_eq] at here
    obtain ⟨row, member, rfl⟩ := List.mem_map.mp here
    exact ⟨row.address, List.mem_map_of_mem member, LinkLayerState.ip6Of_toList _⟩
  | Ethernet =>
    by_cases six : 1280 ≤ mtu.val <;> simp only [configuredLinkLogRelForMedium, six, ↓reduceIte] at rel
    · obtain ⟨cs, state⟩ := rel.1
      refine ⟨cs, state.runs, ?_⟩
      intro own here
      rw [state.inv.own_eq] at here
      obtain ⟨row, member, read⟩ := List.mem_filterMap.mp here
      refine ⟨row.address, List.mem_map_of_mem member, ?_⟩
      cases kept : row.state <;> rw [kept] at read <;> cases read <;> exact LinkLayerState.ip6Of_toList _
    · obtain ⟨cs, run, _, _, empty, _, _⟩ := rel.1.reads
      exact ⟨cs, run, fun own member => by rw [empty] at member; cases member⟩

/-- A native IPv6 row on Ethernet was installed in the actual Link record.
The disabled IPv6 configuration has no row. -/
theorem reached_given6 {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) (ethernet : m.base.medium = .Ethernet)
    {own : fictionet_layer_link.nd.Own} (held : own ∈ givenOwn state.ifaceState.stack.link) :
    LinkLayerForm.Given6 m.linkLog (LinkLayerState.bytes16 own.address) := by
  obtain ⟨now, _, rel⟩ := reached.link_log_held
  have here : own ∈ givenOwn { (unlimitedStack state.ifaceState.stack).link with now } := held
  rw [ethernet] at rel
  simp only [configuredLinkLogRelForMedium] at rel
  split at rel
  · exact (LinkClockRel.of_linkConfigRel rel.1).held_given6 own here
  · obtain ⟨_, _, _, _, _, _, empty⟩ := rel.1.reads
    rw [empty] at here
    cases here

/-- The installed IPv6 setting appears in the public record when the dropped prefix consists of
constructor ticks. -/
theorem given6_reached_record {state : p.State} {m : PublicModel p} {n : Nat} {r : Records}
    (reached : PublicReached p state m) (ethernet : m.base.medium = .Ethernet)
    (records : RecordsOf n m r)
    (ticks : ∀ e ∈ m.linkLog.take n, ∃ t, e = .normal (.tick t))
    {own : fictionet_layer_link.nd.Own} (held : own ∈ givenOwn state.ifaceState.stack.link) :
    StackAccept.Given6 r.linkLog (LinkLayerState.bytes16 own.address) := by
  rw [records.linkLog]
  refine given6_public_record (fun event member => ?_) (reached_given6 reached ethernet held)
  obtain ⟨_, rfl⟩ := ticks event member
  rfl

end StackAcceptJoin
