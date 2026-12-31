import LinkLayer.Top.RouterListed
import StackProofs.Top.Accept.FinalClock
import StackProofs.Top.Accept.HopRefused6
import StackProofs.Top.Accept.HopSilent
import StackProofs.Top.Accept.NumberOf6
import StackProofs.Top.Accept.ReceivedPlaces

/-! # Which IPv6 routers did not answer, and which one advertised itself, at a step of a call

What Link's record says at a step of a call is on the records of the call. A router that did not answer was asked for in three
frames that went out before the call (`CallRan.failed6`). The router that Link named last is on its Default Router List at that
step, with lifetime left (`CallRan.listed6`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm StackGlue.Poll StackAcceptJoin
open FictionetSpec.Ip (natBytes)

set_option autoImplicit false

namespace StackAccept.CallRan

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next at_ : PublicModel p} {seen part : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

/-- **A router that Link says did not answer**, at a step of a call, failed. -/
theorem failed6 (c : CallRan codeOffsets s n call m next seen entries calls items g r step) (ethernet : s.medium = .Ethernet)
    (within : part <+: seen) (follows : m.Follows part at_) {via : Std.Array U8 16#usize}
    (silent : .unreachable (via.val.map _root_.Link.ofWire) true ∈ at_.linkLog.flatMap (linkConfigRfc at_.base.linkCfg).up)
    (sent : List (List U8)) : Failed s (r.and (recordsSeen seen items)) (g.sent.map Prod.snd ++ sent) (.V6 via) := by
  classical
  have stood := c.stood
  obtain ⟨own, there, up⟩ := List.mem_flatMap.mp silent
  have logged : own ∈ next.linkLog := by
    obtain ⟨_, rfl⟩ := within
    rw [c.ordered.valid.follows.linkLog, PublicObservation.linkSteps, List.filterMap_append, ← List.append_assoc]
    exact List.mem_append_left _ (follows.linkLog ▸ there)
  obtain ⟨e, kept, up⟩ : ∃ e ∈ (r.and (recordsSeen seen items)).linkLog,
      .unreachable (via.val.map _root_.Link.ofWire) true ∈ (linkRules s).up e := by
    refine ⟨linkEventOf own, ?_, by cases own with
      | normal e => cases e <;> first | exact up | cases List.mem_singleton.mp up
      | _ => cases up⟩
    rw [c.records.linkLog]
    refine List.mem_map_of_mem ?_
    rw [← List.take_append_drop n next.linkLog] at logged
    refine (List.mem_append.mp logged).resolve_left fun tick => ?_
    obtain ⟨_, rfl⟩ := c.starts.ticks own tick
    cases up
  obtain ⟨a, is⟩ : ∃ a : _root_.Link.Nd.Ip6, a.toList = via.val.map _root_.Link.ofWire :=
    ⟨⟨(via.val.map _root_.Link.ofWire).toArray, by simp⟩, rfl⟩
  obtain ⟨_, runs⟩ := (m.base.linkRfc ▸ c.ordered.valid.follows.base ▸ c.there.crossed.lower.lower).allowed
  obtain ⟨_, ⟨_, runs, -⟩, -⟩ := linkNow_of_run c.there c.holds c.starts c.records (c.ordered.valid.follows.base ▸ runs)
  obtain ⟨wires, made, three, asks⟩ := silent_asked runs (fun why frame here => (List.mem_append.mp here).elim
      (stood.with_.made.refused why frame) (run_refusedOwn stood.with_.reached c.ordered.valid c.there items why frame))
    (plain_solicits c.there c.records) (stood.with_.holds.link ▸ stood.link.timer) c.linkOnClock.1.at (.inr ⟨e, kept, is ▸ up⟩)
  have went := (made.filterMap frameMade).trans (stood.with_.made.made stood.with_.reached stood.with_.records)
  rw [List.filterMap_map, show frameMade ∘ .frame = some from rfl, List.filterMap_some,
    show (g.sent.map fun one => one.2.map _root_.Link.ofWire) = (g.sent.map Prod.snd).map (·.map _root_.Link.ofWire) from
      (List.map_map ..).symm] at went
  obtain ⟨frames, among, rfl⟩ := List.sublist_map_iff.mp went
  refine ⟨three.trans ?_, e, kept, up⟩
  rw [List.length_map, List.filter_append, List.length_append]
  refine Nat.le_add_right_of_le (List.Sublist.length_le ?_)
  rw [← (List.filter_eq_self (l := frames)).mpr fun frame inside => decide_eq_true (ethernet ▸ is ▸
    (asks _ (List.mem_map_of_mem inside)).2.asksFor)]
  exact among.filter _

/-- **The router that Link named last**, at a step of a call whose clock Link has, is listed. -/
theorem listed6 (c : CallRan codeOffsets s n call m next seen entries calls items g r step) (within : part <+: seen)
    (follows : m.Follows part at_) {link : p.link.State} (rel : LinkConfigRel at_.base.linkCfg link at_.linkLog at_.linkEvents)
    {now : U64} (calm : LinkLayerTop.LinkCalm now link) (soon : now.val < U64.max) (is : now.val = msOf step.now) {hop : U128}
    (last : LinkLayerNdRecv.lastRouter (at_.linkLog.flatMap (linkConfigRfc at_.base.linkCfg).up) = some (natBytes 16 hop.val)) :
    Listed s r (recordsSeen seen items) step.now hop.val := by
  obtain ⟨_, a, till, runs, named, there, lives⟩ :=
    rel.router_listed (follows.base ▸ c.stood.routers.bound) calm soon last
  obtain ⟨rest, rfl⟩ := within
  rw [follows.base, follows.linkLog] at runs
  obtain ⟨q, reads, same⟩ := (c.link_at (List.filterMap_append ..) runs).1
  exact ⟨_, ⟨_, ((congrArg _ (List.filterMap_append ..)).trans List.map_append).symm⟩, q, reads, a, till, numberOf_of_octets named,
    same ▸ there, is ▸ lives⟩

#print axioms failed6
#print axioms listed6

end StackAccept.CallRan
