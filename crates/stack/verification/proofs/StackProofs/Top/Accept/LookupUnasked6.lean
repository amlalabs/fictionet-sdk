import LinkLayer.Top.Forgotten6
import LinkLayer.Top.OpenLookup
import LinkLayer.Top.SolicitsPlain
import StackProofs.Top.Accept.AtRestLower
import StackProofs.Top.Accept.CrossedLowerLeftOut
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.LinkWakeLate
import StackProofs.Top.Glue.HopWaits

/-! # An IPv6 neighbor that Link looks up was asked for, or there is a cause

In a stack at rest (`looked_up6`): a solicitation for the neighbor went out; or Link no longer knows whether it asked
less than RetransTimer ago (`Forgot6`); or the host has no assigned IPv6 address to ask from. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {t : Nat} {a : _root_.Link.Nd.Ip6}

/-- **Link's record has one state**, but for the clock. -/
theorem link_once (stood : Stood o s n state m g r) {q q' : LinkHost}
    (runs : Machines.Rfc.Runs (· = LinkHost.first s.link) (LinkStep s.link) r.linkLog q)
    (runs' : Machines.Rfc.Runs (· = LinkHost.first s.link) (LinkStep s.link) r.linkLog q') :
    LinkLayerProgress.StateAgree q.state q'.state := by
  obtain ⟨same, _, whole⟩ := link_log_read (n := n) stood.with_.reached
  obtain ⟨_, left, -⟩ := ticks_left_out stood.starts.ticks stood.starts.late whole
  rw [stood.with_.records.linkLog, same, stood.with_.holds.link] at runs runs'
  obtain ⟨_, rfl, back⟩ := runs_back left runs
  obtain ⟨_, rfl, back'⟩ := runs_back left runs'
  exact (linkConfigRuns_agree back back').2

/-- At rest, Link's timer is never or past `t`. -/
private theorem due_past (stood : Stood o s n state m g r) (rest : LowerAtRest state t) :
    state.ifaceState.stack.link.due.val = U64.max ∨ t < state.ifaceState.stack.link.due.val := by
  obtain ⟨wake, _, wakes, past, -⟩ := rest.layers stood.with_.reached
  have free : state.ifaceState.stack.link.deferred ≠ .At state.ifaceState.stack.link.now := by
    rw [stood.link.called.never_deferred]; exact nofun
  have quiet {past : Nat} (later : past < wake.val) := (link_quiet free wakes later).2.2.2
  refine past.imp (fun never => ?_) quiet
  have := quiet (past := U64.max - 1) (by rw [never]; scalar_tac)
  scalar_tac

/-- A neighbor that is owed its first solicitation waits for a source, or for the times that Link forgot. -/
private def Unasked (t : Nat) (q : _root_.Link.Calls.State) : Prop :=
  ∀ a, (a, .multicastNs) ∈ q.nd.owedNs → q.nd.nsTimes a = [] → (¬ ∃ b, q.nd.assignedUnicast b = true) ∨
    t < q.nd.since a + q.nd.vars.retransTimer ∧
      ∃ others : List _root_.Link.Nd.Ip6, others.Nodup ∧ a ∉ others ∧ 8 < others.length ∧
        ∀ b ∈ others, ∃ w ∈ q.nd.lost b, t < w + q.nd.vars.retransTimer

/-- On Link's record, no solicitation has an extension header, and one that is owed waits with a cause. -/
private theorem unasked (stood : Stood o s n state m g r) (rest : LowerAtRest state t)
    (ethernet : m.base.medium = .Ethernet) : PlainSolicits r.linkLog ∧ LinkNow s r (Unasked t ·.state) := by
  have reached := stood.with_.reached
  have plain (plain : ∀ {t target act opts ip icmp r w}, .normal (.ns t target act opts ip icmp r w) ∈ m.linkLog →
      ip.extensionHeaders = [] ∧ ip.securityOverhead = 0) : PlainSolicits r.linkLog := by
    intro t target act opts ip icmp r w there
    rw [stood.with_.records.linkLog, (link_log_read reached).1] at there
    obtain ⟨own, here, is⟩ := List.mem_map.mp there
    cases own <;> cases is
    exact plain (List.mem_of_mem_drop here)
  obtain ⟨_, -, stage, -⟩ := reached.arp_stage ethernet
  rw [m.base.linkClock_stage, ethernet] at stage
  by_cases ipv6 : 1280 ≤ m.base.mtu.val
  · rw [configuredLinkStage_ethernet ipv6] at stage
    obtain ⟨_, body⟩ := stage.1
    have rel : LinkConfigRel _ _ _ _ := ⟨_, body.at_target⟩
    exact ⟨plain rel.solicits_plain, reached.linkNow stood.with_.holds stood.starts stood.with_.records (P := Unasked t)
      (rel.unasked6 (by simpa only [unlimitedStack, LinkLayerTop.limited_due] using due_past stood rest)) fun _ _ => id⟩
  · rw [configuredLinkStage_disabledV6 ipv6] at stage
    have rel := stage.1.at_target
    obtain ⟨cs, runs, -, -, none_, -⟩ := rel.reads
    exact ⟨plain rel.solicits_plain, reached.linkNow stood.with_.holds stood.starts stood.with_.records (P := Unasked t)
      ⟨cs, runs, fun _ _ _ => .inl (by simp [_root_.Link.Calls.NdState.assignedUnicast, none_])⟩ fun _ _ => id⟩

/-- On bare IP Link looks up no neighbor. -/
private theorem lookup_ethernet (stood : Stood o s n state m g r)
    (looks : LinkNow s r fun q => LooksUp (q.state.nd.cache a)) : m.base.medium = .Ethernet := by
  cases medium : m.base.medium with
  | Ethernet => rfl
  | Ip =>
    obtain ⟨_, -, held⟩ := stood.with_.reached.link_log_held
    rw [medium] at held
    obtain ⟨cs, runs, reads⟩ := BareIpLogRel.reads held.1
    obtain ⟨q, runs, none_⟩ := stood.with_.reached.linkNow stood.with_.holds stood.starts stood.with_.records
      (P := (·.nd.cache a = none)) ⟨cs, runs, reads.no_question6 a⟩ fun _ _ => id
    obtain ⟨_, runs', _, some_, -⟩ := looks
    cases (none_.symm.trans (congrFun (link_once stood runs runs').cache_eq a)).trans some_

/-- **An IPv6 neighbor that Link looks up** in a stack at rest was asked for, or there is a cause that it was not. -/
theorem looked_up6 (stood : Stood o s n state m g r) (rest : LowerAtRest state t)
    (looks : LinkNow s r fun q => LooksUp (q.state.nd.cache a)) :
    (∃ sent ∈ g.sent, AsksFor s.medium sent.2 a.toList) ∨ NoRequestYet s r t a.toList ∨
      s.medium = .Ethernet ∧ LinkNow s r fun q => ¬ ∃ b, q.state.nd.assignedUnicast b = true := by
  have made := stood.with_.made
  have ethernet := lookup_ethernet stood looks
  obtain ⟨plain, q, runs, owes⟩ := unasked stood rest ethernet
  obtain ⟨_, runs', looks⟩ := looks
  rw [← (link_once stood runs runs').cache_eq] at looks
  by_cases counted : 0 < solicits q.state.nd a
  · obtain ⟨ether, _, frame, asks⟩ := solicited_made runs made.refused plain counted
    exact .inl (made.asks stood.with_.reached stood.with_.records stood.with_.holds ether frame (.inr asks))
  obtain ⟨none_, never⟩ : q.state.nd.sent a = 0 ∧ q.state.nd.nsTimes a = [] := by simpa [solicits] using counted
  have ethernet := stood.with_.holds.medium.trans ethernet
  refine .inr ((owes a ((asks_first runs made.refused looks).resolve_right (not_not.mpr none_)) never).symm.imp ?_ ?_)
  · exact fun early => .inr ⟨ethernet, q, runs, .inr ⟨a, rfl, looks, none_, early⟩⟩
  · exact fun none_ => ⟨ethernet, q, runs, none_⟩

end StackAccept
