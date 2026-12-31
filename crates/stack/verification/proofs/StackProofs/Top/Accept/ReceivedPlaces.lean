import LinkLayer.Top.Form.PlacesHeard
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.LinkWakeLate
import StackProofs.Top.Accept.NoneLearned

/-! # A place given up in a poll was given up after its receive side

Before a poll sends, Link gives the place of a neighbor away only for one heard of (`LinkPlacesHeard`), and that is no
`GaveUp`. So where Link gave a place up, it did so later (`CallRan.gave_up_later`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}
  {early rest es : List LinkConfigEv} {a x : _root_.Link.Nd.Ip6}

/-- An event that the rules read as one of their own is that event. -/
theorem normal_of_rule {own : LinkConfigEv} {e : _root_.Link.Calls.Ev} (is : linkEventOf own = .rule e) : own = .normal e := by
  cases own with
  | normal own => cases own <;> cases is <;> rfl
  | _ => cases is

namespace CallRan

/-- The records after the first events `early` of Link in a call: Link's own form reads them with the state of Neighbor Discovery
that the rules have, and has in each state of its log the same neighbors. -/
theorem link_at (c : CallRan o s n call m next seen entries calls items g r step)
    (split : PublicObservation.linkSteps seen = early ++ rest) {cs : LinkConfigState}
    (runs : Machines.Rfc.Runs (· = linkConfigInit m.base.linkCfg) (LinkConfigStep m.base.linkCfg) (m.linkLog ++ early) cs) :
    LinkNow s { r with linkLog := r.linkLog ++ early.map linkEventOf } (·.state.nd = cs.state.nd) ∧
      ∀ q, Machines.Rfc.Runs (· = LinkHost.first s.link) (LinkStep s.link) (r.linkLog ++ early.map linkEventOf) q →
        q.state.nd.cache = cs.state.nd.cache := by
  have stood := c.stood
  have started := stood.with_.records.started
  have log : next.linkLog.drop n = m.linkLog.drop n ++ early ++ rest := by
    rw [c.ordered.valid.follows.linkLog, split, List.drop_append_of_le_length started, List.append_assoc]
  have setters : BySetters (m.linkLog.drop n ++ early) := fun e here => bySetters_of_kept
    (next.base.linkRfc ▸ c.there.crossed.lower.lower) (noAddressCall_of_linked c.there.crossed.lower.linked) e
    (List.mem_of_mem_drop (log ▸ List.mem_append_left _ here))
  have late := c.starts.late
  rw [log, c.ordered.valid.follows.base] at late
  have public_ : r.linkLog ++ early.map linkEventOf = (m.linkLog.drop n ++ early).map .of := by
    rw [stood.with_.records.linkLog, ← List.map_append, linkEventOf_eq setters]
  rw [← List.take_append_drop n m.linkLog, List.append_assoc] at runs
  obtain ⟨cs', left, same⟩ := ticks_left_out stood.starts.ticks late.left runs
  replace same : cs'.state.nd = cs.state.nd := by
    obtain rfl | ⟨-, -, -, -, _, rfl⟩ := same <;> rfl
  rw [← stood.with_.holds.link] at left
  refine ⟨⟨_, public_ ▸ runs_of setters left, same⟩, fun q read => ?_⟩
  rw [public_] at read
  obtain ⟨_, rfl, back⟩ := runs_back left read
  exact (linkConfigRuns_agree back left).2.cache_eq.trans (congrArg _ same)

private theorem heard_of (split : PublicObservation.linkSteps seen = es ++ rest) (heard : Heard es x) :
    HeardOf (recordsSeen seen items) x := by
  obtain ⟨b, f, t, ip, icmp, body, os, disable, declined, router, member, named⟩ := heard
  exact ⟨b, f, t, ip, icmp, body, os, disable, declined, router,
    List.mem_map.mpr ⟨_, split ▸ List.mem_append_left _ member, rfl⟩, named⟩

/-- **A place given up in a call was given up after `es`**, the part of Link's record in which it gave places away only for
neighbors heard of. -/
theorem gave_up_later (c : CallRan o s n call m next seen entries calls items g r step)
    (split : PublicObservation.linkSteps seen = es ++ rest) (placed : LinkPlacesHeard m.base.linkCfg m.linkLog es)
    (gave : GaveUp s r (recordsSeen seen items) a) :
    ∃ early e later, rest = early ++ .normal e :: later ∧ GivesPlace e a ∧
      LinkNow s { r with linkLog := r.linkLog ++ (es ++ early).map linkEventOf } (HasLinkAddress ·.state.nd.cache a) := by
  obtain ⟨before, e, after, whole, q, runs, known, t, gives⟩ := gave
  change (PublicObservation.linkSteps seen).map linkEventOf = _ at whole
  obtain ⟨early, tail, is, rfl, ends⟩ := List.map_eq_append_iff.mp whole
  obtain ⟨own, later, rfl, same, -⟩ := List.map_eq_cons_iff.mp ends
  obtain rfl := normal_of_rule same
  have place : GivesPlace e a := ⟨t, gives.imp_right fun ⟨claim, is, _⟩ => ⟨claim, is⟩⟩
  obtain ⟨more, rfl, tail⟩ | ⟨more, rfl, tail⟩ := List.append_eq_append_iff.mp (split.symm.trans is)
  · exact ⟨more, e, later, tail, place, q, runs, known⟩
  cases more with
  | nil => exact ⟨[], e, later, tail.symm, place, q, by simpa using runs, known⟩
  | cons head more =>
    obtain ⟨rfl, -⟩ := List.cons.inj tail
    obtain ⟨t', claim, b, x, evicts, claims, heard, none_⟩ := placed early e more rfl (by
      obtain ⟨_, rfl | ⟨_, rfl⟩⟩ := place <;> exact id)
    subst evicts
    obtain no | ⟨_, same, named⟩ := gives
    · cases no
    cases same
    obtain ⟨some_, away⟩ := named x claims (heard_of split heard)
    obtain ⟨cs, ran, none_⟩ | ⟨earlier, last, rfl, ⟨b, f, t, ip, icmp, destination, os, disable, declined, router, rfl, sender⟩,
      cs, ran, none_⟩ := none_
    · exact absurd (((c.link_at is ran).2 q runs).symm ▸ none_) some_
    · obtain ⟨q, reads, same⟩ := (c.link_at (is.trans (List.append_assoc ..)) ran).1
      exact absurd ⟨earlier.map linkEventOf, b, f, t, ip, icmp, destination, os, disable, declined, router, by simp [linkEventOf],
        sender, q, reads, (congrFun (congrArg _ same) x).trans none_⟩ away

end CallRan

end StackAccept
