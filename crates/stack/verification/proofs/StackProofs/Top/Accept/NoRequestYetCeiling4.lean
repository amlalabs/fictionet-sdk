import LinkLayer.Top.Form.Runs
import StackProofs.Top.Accept.CrossedLowerLeftOut
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.LinkLog
import StackProofs.Top.Accept.LinkWakeLate
import StackProofs.Top.Glue.PollLinkSettingsStamped
import StackProofs.Top.Glue.PollNetTraceLinkBareIp

/-! # IPv4 restrictions on requesting a next hop end before the clock ceiling -/

open Aeneas.Std fictionet_stack
open LinkLayerForm LinkLayerTop StackGlue.Poll StackAcceptJoin

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat}
  {state : p.State} {m : PublicModel p} {g : Program} {r : Records}

private theorem calls_step_clock_le {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (step : _root_.Link.Calls.Step c q e q') : q.arp.clock ≤ q'.arp.clock := by
  have h := LinkLayerTop.step_clock step
  cases ht : (_root_.Link.Calls.rfc c).time e <;> (rw [ht] at h; omega)

private theorem step_asked_now {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {e : _root_.Link.Calls.Ev} (step : _root_.Link.Calls.Step c q e q')
    (told : ∀ why dropped, e ≠ .deviceRefusedOwn why dropped)
    {row : _root_.Link.Bytes × Nat} (mem : row ∈ q'.arp.asked) :
    row ∈ q.arp.asked ∨ c.bareIp = false ∧ row.2 = q'.arp.clock := by
  cases e
  case station e =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨_, _, own, -, rfl, -, sole⟩ := step
    cases e
    case request _ _ _ _ _ =>
      obtain ⟨-, -, -, -, -, rfl⟩ := own
      refine (List.mem_append.mp mem).imp_right fun new => ?_
      obtain rfl := List.mem_singleton.mp new
      exact ⟨sole.1.resolve_left (by rintro ⟨⟩), rfl⟩
    all_goals left; simp only [_root_.Link.Station.Step] at own; grind
  case evict claim _ =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, -, -, _, -, gone⟩ := step
    cases claim <;> simp only [_root_.Link.Calls.EvictClaim.Removes, _root_.Link.Calls.State.at] at gone <;> grind
  case deviceRefusedOwn why dropped => exact absurd rfl (told why dropped)
  all_goals left; simp only [_root_.Link.Calls.Step, _root_.Link.Calls.State.at] at step; grind

private theorem runs_asked {c : _root_.Link.Calls.Config} {log : List LinkEvent} {x : LinkHost}
    (runs : Machines.Rfc.Runs (· = LinkHost.first c) (LinkStep c) log x)
    (told : ∀ why dropped, .rule (.deviceRefusedOwn why dropped) ∉ log) :
    ∀ row ∈ x.state.arp.asked, c.bareIp = false ∧ row.2 ≤ x.state.arp.clock := by
  induction runs with
  | nil first => cases first; intro _ mem; cases mem
  | @snoc _ _ _ e _ step ih =>
    have before := ih fun why dropped mem => told why dropped (List.mem_append_left _ mem)
    cases e with
    | rule e =>
      obtain ⟨-, _, took, rfl⟩ := step
      intro row mem
      have le := calls_step_clock_le took
      rcases step_asked_now took (fun why dropped is => told why dropped (by simp [is])) mem with old | ⟨ether, same⟩
      · exact ⟨(before row old).1, (before row old).2.trans le⟩
      · exact ⟨ether, same.le⟩
    | address4 _ =>
      obtain ⟨_, took, rfl⟩ := step
      intro row mem
      have le := calls_step_clock_le took
      rcases step_asked_now took nofun mem with old | ⟨ether, same⟩
      · exact ⟨(before row old).1, (before row old).2.trans le⟩
      · exact ⟨ether, same.le⟩
    | address6 _ _ _ _ =>
      obtain ⟨_, took, rfl⟩ := step
      intro row mem
      have le := calls_step_clock_le took
      rcases step_asked_now took nofun mem with old | ⟨ether, same⟩
      · exact ⟨(before row old).1, (before row old).2.trans le⟩
      · exact ⟨ether, same.le⟩
    | broadcasts _ | station _ | neighbour _ _ =>
      cases step
      exact before
    | dropped _ =>
      obtain ⟨-, rfl⟩ := step
      exact before

/-- The record of a reached stack has no IPv4 restriction on asking at the
last finite native wake time. -/
theorem no_request_yet4_at_ceiling (stood : Stood o s n state m g r)
    {hop : List UInt8} (four : hop.length = 4) :
    ¬ NoRequestYet s r (U64.max - 1) hop := by
  intro waited
  obtain ⟨_, q, runs, -, blocked⟩ := waited.resolve_right fun ⟨_, _, _, cause⟩ => by
    rcases cause with ⟨_, named, _⟩ | ⟨_, named, _⟩ <;>
      (rw [← named, Vector.length_toList] at four; omega)
  have askedNil : (q.state.arp.asked.filter fun x => U64.max - 1 < x.2 + 1000) = [] := by
    rw [List.filter_eq_nil_iff]
    intro row mem
    obtain ⟨ether, le⟩ := runs_asked runs stood.with_.made.refused row mem
    have reached := stood.with_.reached
    have medium : m.base.medium = .Ethernet := by
      cases is : m.base.medium with
      | Ethernet => rfl
      | Ip =>
        have bare : s.link.bareIp = true := by
          rw [stood.with_.holds.link, reached.bareIp, is]
        exact absurd (ether.symm.trans bare) nofun
    obtain ⟨_, early, stage, _⟩ := reached.arp_stage medium
    have relation := m.base.link_log_at stage
    rw [medium] at relation
    have latest := configuredLinkRel_latest relation
    obtain ⟨same, _, whole⟩ := link_log_read (n := n) reached
    obtain ⟨_, left, -⟩ := ticks_left_out stood.starts.ticks stood.starts.late whole
    have runs' : Machines.Rfc.Runs (· = LinkHost.first m.base.linkCfg) (LinkStep m.base.linkCfg)
        ((m.linkLog.drop n).map .of) q := by
      rwa [stood.with_.records.linkLog, same, stood.with_.holds.link] at runs
    obtain ⟨cs', rfl, back⟩ := runs_back left runs'
    have clockEq : cs'.state.arp.clock = (linkConfigRfc m.base.linkCfg).latest (m.linkLog.drop n) :=
      linkConfigRuns_clock_eq_latest back
    have clockLe : cs'.state.arp.clock ≤ (linkConfigRfc m.base.linkCfg).latest m.linkLog := by
      rw [clockEq]
      conv_rhs => rw [← List.take_append_drop n m.linkLog, Machines.Calls.latest_append]
      exact Nat.le_max_right _ _
    have bound : row.2 ≤ facade.MAX_INSTANT_MS.val :=
      le.trans (clockLe.trans (latest.le.trans (early.trans reached.lower.maxTime)))
    have max64 : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
    have notRecent : ¬ (U64.max - 1 < row.2 + 1000) := by
      rw [max_instant_ms_val] at bound
      rw [max64]
      omega
    simp [notRecent]
  have zero : (([] : List _root_.Link.Bytes).eraseDups).length = 0 := rfl
  simp only [askedNil, List.map_nil, List.not_mem_nil, List.filter_nil, zero, false_or] at blocked
  exact Nat.not_le_of_lt stood.with_.sizes.neighbour blocked

end StackAccept
