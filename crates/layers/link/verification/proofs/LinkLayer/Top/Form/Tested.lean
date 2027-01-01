import LinkLayer.Top.ReceiveLimit
import LinkLayer.Inv.State.Quiet
import LinkLayer.Lemmas.Nd.Core.Results
import LinkLayer.Lemmas.Nd.Core.Sending6
import LinkLayer.Lemmas.Progress.MissedFrom
import LinkLayer.Top.Deps.Clock
import LinkLayer.Top.Form.Missed

/-! # The deadline of an address being tested

`linkConfig_none_missed`: at time 0 no deadline has passed.

`request_tests`: a link that is asked for its first address tests it.

`tested_overdue`: a tentative IPv6 address has a deadline. RFC 4862 5.4.2: it is tested by
DupAddrDetectTransmits solicitations, RetransTimer apart, the first at once. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkDriven

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {l : List LinkConfigEv} {cs : LinkConfigState}

theorem linkConfig_none_missed (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (start : cs.state.arp.clock = 0) : cs.state.nd.missedDeadline = false := by
  induction runs with
  | nil first => subst first; rfl
  | @snoc _ before after event _ step ih =>
    have one {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
        (step : _root_.Link.Calls.Step c q e q') (zero : q'.arp.clock = 0)
        (ih : q.arp.clock = 0 → q.nd.missedDeadline = false) : q'.nd.missedDeadline = false := by
      have clock := LinkLayerTop.step_clock step
      by_contra missed
      rcases LinkLayerProgress.step_missed_from step (by simpa using missed) with old | ⟨t, time, over⟩
      · refine absurd old (by simp [ih (by split at clock <;> omega)])
      · rw [time] at clock
        obtain rfl : t = 0 := by simp only at clock; omega
        exact not_overdue_zero _ _ (Late.of_overdue over)
    cases event with
    | normal _ | directAddress4 _ | directRequest6 _ _ _ _ => exact one step.1 start ih
    | directSetIpv4Broadcasts _ | directSetAddress _ => rw [step] at start ⊢; exact ih start
    | directLearn4 _ _ _ => rw [step.2] at start ⊢; exact ih start

/-- Link holds an address it is testing. -/
def TestsAddress (s : lm.State) : Prop :=
  ∃ i, i < s.nd.own_len.val ∧ ∃ row, s.nd.own.val[i]? = some row ∧ row.state = .Tentative

theorem tests_any_limit {s : lm.State} {limit : Usize} : TestsAddress (LinkLayerTop.limited limit s) ↔ TestsAddress s := by
  rw [LinkLayerTop.limited]; rfl

/-- Past `t` the address is overdue, and no refusal by the device moves that. -/
theorem tested_overdue {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (tested : TestsAddress s) :
    ∃ t, s.now.val < t ∧ q.nd.Overdue c t ∧ ∀ x, t ≤ x → q.nd.deferrals x = none := by
  obtain ⟨i, held, row, read, tentative⟩ := tested
  have test := own_test_some inv i held row read tentative
  have once := (inv.own_dad_inv i held row read tentative).sent_le
  generalize ip6Of row.address = a at test
  generalize given : (⟨row.dad.sent.val, 0⟩ : _root_.Link.Nd.Host.Dad) = d at test
  have once : d.sent ≤ 1 := given ▸ once
  have one : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
  have later : ∀ x, s.now.val < x → q.nd.deferrals x = none := by
    intro x after
    by_contra some_
    have := inv.deferral_at_now (x := x) (by omega) (Option.isSome_iff_ne_none.mpr some_)
    omega
  let first := max (max (match (q.nd.dadTimes a).getLast? with
    | none => q.nd.started a
    | some prev => prev + q.nd.vars.retransTimer) (q.nd.dadRetryAt a)) q.nd.retransChangedAt
  let last := max ((q.nd.dadTimes a).getLast?.getD 0 + q.nd.vars.retransTimer) q.nd.retransChangedAt
  refine ⟨max (max first last) s.now.val + c.timerSlack + 2, by omega, ⟨inv.ipv6_enabled, .inl ⟨a, _, test, ?_⟩⟩,
    fun x _ => later x (by omega)⟩
  by_cases none_ : d.sent = 0
  · refine .inl ⟨by omega, by change first + _ < _; omega, ?_⟩
    rintro ⟨_, some_, _⟩
    rw [later _ (by omega)] at some_
    cases some_
  · exact .inr ⟨by omega, by change last + _ < _; omega⟩

private theorem install_tested {c : _root_.Link.Calls.Config} {s : lm.State} {q q' : _root_.Link.Calls.State} {t : Nat}
    {a : _root_.Link.Nd.Ip6} {own' : List _root_.Link.Nd.Host.OwnAddress} {reports : List StackBoundary.AddressReport}
    (inv : StateInv c s q) (empty : s.nd.own_len = 0#usize) (some_ : _root_.Link.Nd.isUnspecified a = false)
    (away : _root_.Link.Nd.isLoopback a = false) (one : _root_.Link.Nd.isMulticast a = false)
    (step : _root_.Link.Calls.Step c q (.request t (.install a.toList false none none) own' reports) q') :
    q'.nd.test a = some ⟨0, 0⟩ := by
  have count : s.nd.own_len.val = 0 := by rw [empty]; rfl
  have none_ : q.nd.own = [] := by rw [inv.own_eq, count]; rfl
  have twice : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
  have dups : q.dups = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨b, d⟩ mem => ?_
    obtain ⟨o, held, _⟩ := (inv.dups_mem b).mp ⟨d, mem⟩
    rw [count] at held
    cases held
  obtain ⟨_, m, _, ⟨refused, _⟩ | ⟨allowed, _, _, _, _, rfl⟩⟩ := step
  · exfalso
    rcases refused with off | bad | ⟨_, life⟩ | ⟨full, _⟩
    · rw [inv.ipv6_enabled] at off; cases off
    · exact bad ⟨a, rfl, some_, away, one⟩
    · simp at life
    · rw [inv.maxAddrs6_eq, none_, dups] at full; simp at full
  · rcases allowed with ⟨b, same, _, _, _, made⟩ | ⟨bad, _⟩
    · obtain rfl : b = a := Vector.toList_inj.mp same
      simp only [twice, _root_.Link.Nd.Host.NeedsDad, none_, _root_.Link.Nd.Host.without] at made
      obtain ⟨rfl, _⟩ := made
      simp [_root_.Link.Calls.NdState.test]
    · exact absurd ⟨a, rfl, some_, away, one⟩ bad

/-- A link that holds no address and is asked for a valid one tests it. -/
theorem request_tests {c : _root_.Link.Calls.Config} {s s' : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (empty : s.nd.own_len = 0#usize) {address : U128} (some_ : address ≠ 0#u128)
    (away : address ≠ 1#u128) (one : address.val / 2 ^ 120 ≠ 0xff)
    (run : discovery.Link.request lm.mem s s.now (.Install address false none none) = ok s') : TestsAddress s' := by
  obtain ⟨_, own', reports, q', post⟩ := request_spec_with_capacity inv (.Install address false none none)
  cases Library.ok_inj (run.symm.trans post.run)
  have step := post.step
  simp only [readAddressRequest, Option.map_none, ← LinkLayerState.ip6Of_toList] at step
  have test := install_tested inv empty (by rw [Bool.eq_false_iff]; exact fun h => some_ ((isUnspecified_ip6Of_iff _).mp h))
    (by rw [Bool.eq_false_iff]; exact fun h => away ((isLoopback_ip6Of_iff _).mp h))
    (by rw [Bool.eq_false_iff]; exact fun h => one ((isMulticast_ip6Of_iff _).mp h)) step
  obtain ⟨o, held, is⟩ := List.exists_of_findSome?_eq_some test
  rw [post.inv.own_eq] at held
  obtain ⟨row, held, made⟩ := List.mem_filterMap.mp held
  obtain ⟨i, place, read⟩ := List.getElem_of_mem held
  rw [List.length_take] at place
  refine ⟨i, by omega, row, by rw [← read, List.getElem_take]; exact List.getElem?_eq_getElem (by omega), ?_⟩
  cases state : row.state with
  | Tentative => rfl
  | Assigned => rw [state] at made; cases Option.some.inj made; simp at is
  | Duplicate => rw [state] at made; cases made

/-- In an empty table the search for a row ends at its end. -/
theorem own_place_empty {n : lm.NdState} (empty : n.own_len = 0#usize) {address : U128} {place : Usize}
    (run : nd.Nd.own_place lm.mem n address = ok place) : place = n.own_len := by
  have count : n.own_len.val = 0 := by rw [empty]; rfl
  obtain ⟨_, post⟩ := own_place_spec n address (by omega)
  cases Library.ok_inj (run.symm.trans post.run)
  exact UScalar.eq_of_val_eq (by have := post.le; omega)

/-- At time 0 the advertisements Link still holds are all those it owes. -/
theorem owed_na_live {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (zero : s.now.val = 0) (clean : q.nd.missedDeadline = false) :
    ∃ live, q.nd.owedNa.Perm live ∧ List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live := by
  obtain ⟨dropped, live, same, late, rows⟩ := inv.owed_nd_rel
  have none_ : dropped = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun x mem => ?_
    rcases (late x mem).2 with missed | ⟨_, early, _⟩
    · rw [clean] at missed; cases missed
    · omega
  subst none_
  exact ⟨live, same, rows⟩

/-- A state whose clock is 0 has no deadline behind it. -/
theorem overdue_zero {c : _root_.Link.Calls.Config} (q : _root_.Link.Calls.State) : ¬ q.nd.Overdue c 0 :=
  fun over => not_overdue_zero _ _ (Late.of_overdue over)

end LinkLayerForm
