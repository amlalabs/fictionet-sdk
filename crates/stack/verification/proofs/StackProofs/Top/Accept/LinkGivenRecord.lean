import StackProofs.Top.Accept.CrossedLowerLeftOut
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
    {link : p.link.State} {log : List LinkConfigEv}
    {events : List PollLinkEv}
    (rel : configuredLinkLogRelForMedium cfg mtu medium True link log events) :
    ∃ cs, Machines.Rfc.Runs (· = linkConfigInit cfg) (LinkConfigStep cfg) log cs ∧
      ∀ own ∈ cs.state.nd.own, ∃ a ∈ heldAddrs6 link, own.address.toList = LinkLayerState.bytes16 a := by
  cases medium with
  | Ip =>
    obtain ⟨cs, runs, reads⟩ := rel.1.reads
    refine ⟨cs, runs, fun own here => ?_⟩
    have named := List.mem_map_of_mem (f := (·.address)) here
    rw [reads.own6] at named
    obtain ⟨row, member, same⟩ := List.mem_map.mp named
    exact ⟨row.address, List.mem_map_of_mem member, same ▸ LinkLayerState.ip6Of_toList _⟩
  | Ethernet =>
    by_cases six : 1280 ≤ mtu.val <;> simp only [configuredLinkLogRelForMedium, six, ↓reduceIte] at rel
    · obtain ⟨cs, runs, rows⟩ := rel.1.own_from_rows
      refine ⟨cs, runs, fun own here => ?_⟩
      obtain ⟨row, member, same⟩ := rows own here
      exact ⟨row.address, List.mem_map_of_mem member, same ▸ LinkLayerState.ip6Of_toList _⟩
    · obtain ⟨cs, run, _, _, empty, _, _⟩ := rel.1.reads
      exact ⟨cs, run, fun own member => by rw [empty] at member; cases member⟩

/-- Removing the constructor ticks keeps the reached IPv4 rows, broadcasts and IPv6 rows
in the run of the actual public record. -/
theorem link_record_settings {state : p.State} {m : PublicModel p} {s : Settings} {n : Nat} {clock : U64}
    {r : Records} {cs : LinkConfigState} (reached : PublicReached p state m) (holds : HoldsSettings s m)
    (starts : StartsWithTicks n clock m) (records : RecordsOf n m r)
    (run : Machines.Rfc.Runs (· = linkConfigInit m.base.linkCfg) (LinkConfigStep m.base.linkCfg) m.linkLog cs) :
    LinkNow s r fun q =>
      q.broadcasts = cs.broadcasts ∧ q.state.addrs4 = cs.state.addrs4 ∧ q.state.nd.own = cs.state.nd.own := by
  have kept := m.base.linkRfc ▸ reached.crossed.lower.lower
  have quiet := noAddressCall_of_linked reached.crossed.lower.linked
  have setters : BySetters (m.linkLog.drop n) := fun e here =>
    bySetters_of_kept kept quiet e (List.mem_of_mem_drop here)
  rw [← List.take_append_drop n m.linkLog] at run
  obtain ⟨q, suffix, same⟩ := ticks_left_out starts.ticks starts.late run
  refine ⟨LinkHost.of q, ?_, ?_⟩
  · rw [records.linkLog, linkEventOf_eq setters, holds.link]
    exact runs_of setters suffix
  · rcases same with rfl | ⟨_, _, _, _, tick, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩

/-- Each IPv6 row in the public record of the prior state comes from its native Link table. -/
theorem link_own6_in_record {state : p.State} {m : PublicModel p} {s : Settings} {n : Nat} {clock : U64}
    {r : Records} (reached : PublicReached p state m) (holds : HoldsSettings s m)
    (starts : StartsWithTicks n clock m) (records : RecordsOf n m r) :
    LinkNow s r fun q => ∀ own ∈ q.state.nd.own,
      ∃ a ∈ heldAddrs6 state.ifaceState.stack.link, own.address.toList = LinkLayerState.bytes16 a := by
  obtain ⟨now, _, related⟩ := reached.link_log_held
  obtain ⟨cs, run, owned⟩ := link_own6_from_rows related
  obtain ⟨q, replay, _, _, rows⟩ := link_record_settings reached holds starts records run
  refine ⟨q, replay, fun own member => ?_⟩
  rw [rows] at member
  simpa only [heldAddrs6, LinkAddress6.held6, givenOwn, unlimitedStack, LinkLayerTop.limited_nd] using owned own member

/-- A native IPv6 row on Ethernet was installed in the actual Link record.
The disabled IPv6 configuration has no row. -/
theorem reached_given6 {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) (ethernet : m.base.medium = .Ethernet)
    {own : fictionet_layer_link.nd.Own} (held : own ∈ givenOwn state.ifaceState.stack.link) :
    LinkLayerForm.Given6 m.linkLog (LinkLayerState.bytes16 own.address) := by
  obtain ⟨now, _, rel⟩ := reached.link_log_held
  have here : own ∈ givenOwn { (unlimitedStack state.ifaceState.stack).link with now } := by
    simpa only [givenOwn, unlimitedStack, LinkLayerTop.limited_nd] using held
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
