import LinkLayer.Top.WaitsAnyLimit
import LinkLayer.Top.KnownOnRecord6
import StackProofs.Top.Accept.ReceivedPlaces
import StackProofs.Top.Glue.PollEntryLinkNoticeOff
import StackProofs.Top.Glue.PollNetTraceLinkBareIp

/-! # Which neighbors the record knows

A neighbor known in the record of a reached state is one whose link address Link has (`PublicReached.resolved6`). Only a host
that carries IPv6 over Ethernet knows any, so only there a place is given up (`CallRan.gave_up_six`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after state : p.State}
  {call : PublicCall p before after} {m next : PublicModel p} {seen : List (PublicObservation p)}
  {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program}
  {r : Records} {step : Step} {a : _root_.Link.Nd.Ip6}

/-- **A neighbor whose link address the record has** is one whose link address Link has. -/
theorem _root_.StackGlue.Poll.PublicReached.resolved6 (reached : PublicReached p state m) :
    ∃ cs, Machines.Rfc.Runs (· = linkConfigInit m.base.linkCfg) (LinkConfigStep m.base.linkCfg) m.linkLog cs ∧
      ∀ a, HasLinkAddress cs.state.nd.cache a → ∃ hop, LinkLayerState.ip6Of hop = a ∧
        LinkLayerTop.Resolved6 state.ifaceState.stack.link hop := by
  obtain ⟨_, _, rel⟩ := reached.link_log_held
  generalize m.base.medium = medium at rel
  cases medium with
  | Ip =>
    obtain ⟨cs, runs, reads⟩ := rel.1.reads
    exact ⟨cs, runs, fun a ⟨_, at_, _⟩ => nomatch (reads.no_question6 a).symm.trans at_⟩
  | Ethernet =>
    by_cases six : 1280 ≤ m.base.mtu.val <;> simp only [configuredLinkLogRelForMedium, six, ↓reduceIte] at rel
    · obtain ⟨cs, runs, held⟩ := rel.1.resolved6
      exact ⟨cs, runs, fun a ⟨entry, at_, known⟩ =>
        (held a entry at_ known).imp fun _ hop => hop.imp_right LinkLayerTop.Resolved6.any_limit.mp⟩
    · obtain ⟨cs, runs, none_⟩ := (DisabledV6EthClockRel.of_configRel rel.1).no_neighbour_entries
      exact ⟨cs, runs, fun a ⟨_, at_, _⟩ => nomatch (none_ a).symm.trans at_⟩

/-- On bare IP the record knows no neighbor. -/
private theorem bare_knows_none {c : _root_.Link.Calls.Config} {log : List LinkEvent} {q : LinkHost}
    (runs : Machines.Rfc.Runs (· = LinkHost.first c) (LinkStep c) log q) (bare : c.bareIp = true) :
    ¬ HasLinkAddress q.state.nd.cache a := by
  intro known
  have quiet : ∀ e ∈ log, Untaught e := by
    rintro _ here own rfl
    obtain ⟨_, _, _, -, -, _, taken, -⟩ := LinkMtu.runs_mem runs here
    cases own with
    | nd => exact Bool.false_ne_true (taken.2.1.symm.trans bare)
    | _ => trivial
  obtain ⟨_, at_, -⟩ := (runs_learn_none runs quiet).known a known
  cases at_

/-- **A place is given up** only over Ethernet with IPv6. -/
theorem CallRan.gave_up_six (c : CallRan o s n call m next seen entries calls items g r step)
    (gave : GaveUp s r (recordsSeen seen items) a) : m.base.medium = .Ethernet ∧ 1280 ≤ m.base.mtu.val := by
  obtain ⟨before, _, _, whole, q, runs, known, -⟩ := gave
  have link := c.stood.with_.holds.link
  have bare := c.stood.with_.reached.bareIp
  cases medium : m.base.medium with
  | Ip =>
    rw [medium, ← link] at bare
    exact absurd known (bare_knows_none runs bare)
  | Ethernet =>
    refine ⟨rfl, not_lt.mp fun small => ?_⟩
    change (PublicObservation.linkSteps seen).map linkEventOf = _ at whole
    obtain ⟨early, tail, split, rfl, -⟩ := List.map_eq_append_iff.mp whole
    obtain ⟨_, there, -⟩ := c.there.resolved6
    rw [c.ordered.valid.follows.linkLog, c.ordered.valid.follows.base, split, ← List.append_assoc] at there
    obtain ⟨_, first, -⟩ := _root_.Link.Calls.Logs.runs_split there
    have none_ := (offNotices_linkConfigRuns (m.base.linkMtu ▸ small) first).cacheNone a
    obtain ⟨_, at_, -⟩ := known
    exact nomatch at_.symm.trans ((congrFun ((c.link_at split first).2 q runs) a).trans none_)

end StackAccept
