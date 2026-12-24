import LinkLayer.Top.OpenLookup
import LinkLayer.Top.StateReads
import StackProofs.Acceptance.Sent
import StackProofs.Top.Accept.CrossedLower
import StackProofs.Top.Accept.StartsWithTicks
import StackProofs.Top.Glue.PollNetTraceLinkHeld

/-! # A lookup in Link's tables is one on the record

`LinkAsks.waits`: at a reached state on Ethernet, Link waits, by the records, for every hop its tables hold an open
lookup of. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm LinkLayerState StackAccept StackGlue.Poll
open LinkLayerTop (LinkAsks)

set_option autoImplicit false

namespace StackAcceptJoin

/-- What is asked for in Link's tables is asked for in the state of its rules. -/
theorem _root_.LinkLayerTop.LinkAsks.resolving {link : StackDriven.LinkState} {cs : LinkConfigState}
    (reads : EthernetReads link cs) {hop : List UInt8} (asks : LinkAsks link hop) : Resolving cs.state hop := by
  cases asks with
  | arp row open_ sent named =>
    obtain ⟨at_, asked⟩ := reads.asked4 _ row open_ sent
    exact .inl ⟨at_, named ▸ asked⟩
  | nd row some_ live open_ named =>
    obtain ⟨e, found, waiting⟩ := (reads.asked6 _ some_).mpr ⟨_, row, rfl, live, open_⟩
    exact .inr ⟨_, e, named, found, waiting⟩

private theorem ethernet_reads {c : _root_.Link.Calls.Config} {mtu : U32} {link : StackDriven.LinkState}
    {l : List LinkConfigEv} {h : LinkCrossed} (rel : configuredLinkRelForMedium c mtu .Ethernet link l h) :
    ∃ cs, Machines.Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) l cs ∧ EthernetReads link cs := by
  by_cases six : 1280 ≤ mtu.val
  · rw [configuredLinkRelForMedium_eth_v6 rfl six] at rel
    exact LinkConfigRel.reads rel.1
  · rw [configuredLinkRelForMedium_eth_disabled_v6 rfl (Nat.lt_of_not_le six)] at rel
    obtain ⟨cs, runs, reads, -⟩ := DisabledV6EthConfigRel.reads rel.1
    exact ⟨cs, runs, reads⟩

theorem _root_.LinkLayerTop.LinkAsks.waits {p : PublicProfile} {n : Nat} {clock : U64} {state : p.State} {m : PublicModel p}
    {s : Settings} {r : Records} (reached : PublicReached p state m) (holds : HoldsSettings s m)
    (starts : StartsWithTicks n clock m) (records : RecordsOf n m r) (ethernet : m.base.medium = .Ethernet)
    {hop : List UInt8} (asks : LinkAsks state.ifaceState.stack.link hop) : LinkWaits s r hop := by
  obtain ⟨_, -, held⟩ := reached.link_held
  have setters : BySetters (m.linkLog.drop n) := fun e there =>
    bySetters_of_kept (configured_kept held) (noAddressCall_of_linked reached.crossed.lower.linked) e
      (List.mem_of_mem_drop there)
  rw [ethernet] at held
  obtain ⟨cs, runs, reads⟩ := ethernet_reads held
  have open_ := LinkAsks.resolving reads (asks.frame rfl rfl)
  rw [← List.take_append_drop n m.linkLog] at runs
  obtain ⟨cs', runs', same⟩ := ticks_left_out starts.ticks starts.late runs
  refine ⟨.of cs', ?_, ?_⟩
  · rw [records.linkLog, linkEventOf_eq setters, holds.link]
    exact runs_of setters runs'
  · rcases same with rfl | ⟨-, -, -, -, _, rfl⟩ <;> exact open_

#print axioms LinkLayerTop.LinkAsks.waits

end StackAcceptJoin
