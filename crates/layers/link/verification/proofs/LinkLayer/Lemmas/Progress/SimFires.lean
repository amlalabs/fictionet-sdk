import LinkLayer.Lemmas.Progress.SimEnds
import LinkLayer.Lemmas.Progress.NsDue

/-! # The timers of the record, and what each does when it is due

This file: `simDeadlines` with what stands in it, and `sim_fires`. -/

open LinkLayerState
open _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

variable {c : _root_.Link.Calls.Config} {dom rdom : List Ip6} {q : _root_.Link.Calls.State} {t : Nat}

/-- When the test `d` of the own address `a` has something to do. -/
def dadDue (n : _root_.Link.Calls.NdState) (a : Ip6) (d : Dad) : Nat :=
  if d.sent = 0 then
    max (max (match (n.dadTimes a).getLast? with
      | none => n.started a
      | some prev => prev + n.vars.retransTimer) (n.dadRetryAt a)) n.retransChangedAt
  else max ((n.dadTimes a).getLast?.getD 0 + n.vars.retransTimer) n.retransChangedAt

open Classical in
/-- The time of every Neighbor Discovery timer that runs. -/
noncomputable def simDeadlines (dom : List Ip6) (n : _root_.Link.Calls.NdState) : List Nat :=
  (n.own.filterMap fun o =>
    match o.status with
    | .assigned _ => none
    | .tentative d => some (dadDue n o.address d)) ++
  (dom.filterMap fun a => (n.cache a).bind fun en =>
    match en.reach with
    | .reachable | .stale => none
    | .delay => some (n.since a + delayFirstProbeTime)
    | .incomplete | .probe =>
      if (a, .multicastNs) ∉ n.owedNs ∧ (a, .unicastNs) ∉ n.owedNs then
        some (max (n.since a + n.vars.retransTimer) n.retransChangedAt)
      else none) ++
  if n.AwaitsTest then
    n.owedNs.map fun p => nsUnsendableDue n p.1
  else
    n.owedNs.map fun p => min (nsDue n p.1) (nsUnsendableDue n p.1)

theorem test_deadline {o : OwnAddress} {d : Dad} (held : o ∈ q.nd.own) (tests : o.status = .tentative d) :
    dadDue q.nd o.address d ∈ simDeadlines dom q.nd := by
  simp only [simDeadlines, List.mem_append, List.mem_filterMap]
  exact .inl (.inl ⟨o, held, by simp [tests]⟩)

theorem delay_deadline (si : SimInv c dom rdom q t) {a : Ip6} {en : Entry} (found : q.nd.cache a = some en)
    (delay : en.reach = .delay) : q.nd.since a + delayFirstProbeTime ∈ simDeadlines dom q.nd := by
  simp only [simDeadlines, List.mem_append, List.mem_filterMap]
  exact .inl (.inr ⟨a, si.cache_dom a en found (.inr (.inl delay)), by simp [found, delay]⟩)

theorem retrans_deadline (si : SimInv c dom rdom q t) {a : Ip6} {en : Entry} (found : q.nd.cache a = some en)
    (waits : en.reach = .incomplete ∨ en.reach = .probe) (multi : (a, .multicastNs) ∉ q.nd.owedNs)
    (uni : (a, .unicastNs) ∉ q.nd.owedNs) :
    max (q.nd.since a + q.nd.vars.retransTimer) q.nd.retransChangedAt ∈ simDeadlines dom q.nd := by
  simp only [simDeadlines, List.mem_append, List.mem_filterMap]
  exact .inl (.inr ⟨a, si.cache_dom a en found (waits.imp_right .inr),
    by rcases waits with reach | reach <;> simp [found, reach, multi, uni]⟩)

theorem owed_deadline {a : Ip6} {act : Action} (owed : (a, act) ∈ q.nd.owedNs) (sends : ¬ q.nd.AwaitsTest) :
    min (nsDue q.nd a) (nsUnsendableDue q.nd a) ∈ simDeadlines dom q.nd := by
  simp only [simDeadlines, ite_eq_right sends, List.mem_append, List.mem_map]
  exact .inr ⟨(a, act), owed, rfl⟩

theorem owed_unsendable_deadline {a : Ip6} {act : Action} (owed : (a, act) ∈ q.nd.owedNs) :
    ∃ z ∈ simDeadlines dom q.nd, z ≤ nsUnsendableDue q.nd a := by
  by_cases waits : q.nd.AwaitsTest
  · exact ⟨nsUnsendableDue q.nd a, by simp only [simDeadlines, ite_eq_left waits, List.mem_append, List.mem_map]; exact .inr ⟨(a, act), owed, rfl⟩, le_rfl⟩
  · exact ⟨min (nsDue q.nd a) (nsUnsendableDue q.nd a), owed_deadline owed waits, Nat.min_le_right _ _⟩

/-- Nothing is overdue before the first deadline has passed. -/
theorem not_overdue_until (si : SimInv c dom rdom q t) (answered : q.nd.owedNa = []) {next : Nat}
    (first : ∀ z ∈ simDeadlines dom q.nd ++ rdom.filterMap q.nd.routers, next ≤ z) : ¬ q.nd.Overdue c next := by
  have timer {z} (there : z ∈ simDeadlines dom q.nd) : next ≤ z := first z (List.mem_append_left _ there)
  rintro ⟨-, ⟨a, d, tests, wait⟩ | ⟨a, en, found, wait⟩ | ⟨a, act, owed, ⟨sends, late, -⟩ | ⟨late, -⟩⟩ | ⟨s, member, -⟩ |
    ⟨a, d, listed, late⟩⟩
  · obtain ⟨o, held, rfl, status⟩ := si.mem_of_test tests
    have due := timer (test_deadline held status)
    rcases wait with ⟨unsent, late, -⟩ | ⟨sent, late⟩
    · rw [dadDue, ite_eq_left (by rw [si.transmits_one] at unsent; omega)] at due
      exact absurd late (Nat.not_lt.mpr (due.trans (Nat.le_add_right _ _)))
    · rw [dadDue, ite_eq_right (by rw [si.transmits_one] at sent; omega)] at due
      omega
  · rcases wait with ⟨delay, late⟩ | ⟨waits, multi, uni, late⟩
    · have := timer (delay_deadline si found delay)
      omega
    · have := timer (retrans_deadline si found waits multi uni)
      omega
  · have := timer (owed_deadline owed sends)
    dsimp only [nsDue] at this
    omega
  · obtain ⟨z, hz, hle⟩ := owed_unsendable_deadline owed
    have := timer hz
    dsimp only [nsUnsendableDue] at hle
    omega
  · rw [answered] at member; cases member
  · have := first d (List.mem_append_right _ (List.mem_filterMap.mpr ⟨a, si.routers_dom a d listed, listed⟩))
    omega

/-- A timer that is due does its work. -/
theorem sim_fires (hroom : ∀ k, c.resolutionOwedUp = some k → 0 < k) (si : SimInv c dom rdom q t)
    (told : q.nd.owedUp = []) (answered : q.nd.owedNa = []) {m : Nat} (passed : m ≤ t)
    (due : m ∈ simDeadlines dom q.nd ++ rdom.filterMap q.nd.routers) :
    ∃ es q', SimProgress c dom rdom q t es q' := by
  have settled := si.not_overdue
  have room := owedUp_room_of_nil hroom told
  simp only [simDeadlines, List.mem_append, List.mem_filterMap] at due
  rcases due with ((⟨o, held, timer⟩ | ⟨a, -, timer⟩) | waits) | ⟨r, -, listed⟩
  · cases tests : o.status with
    | assigned _ => simp [tests] at timer
    | tentative d =>
      simp only [tests, Option.some.injEq, dadDue] at timer
      split at timer
      · obtain ⟨e, q', post⟩ := sim_step_dadNs si le_rfl settled held tests ‹_›
          ((le_max_left _ _).trans (timer.le.trans passed))
        exact ⟨_, q', .of_step post.step post.routers_eq post.own post.from_time post.sim_inv post.rank_lt⟩
      · have few := si.dad_inv o held d tests
        obtain ⟨q', post⟩ := sim_step_dadEnd si le_rfl settled held tests (by omega) (by omega)
        exact ⟨_, q', .of_step post.step post.routers_eq post.own post.from_at post.sim_inv post.rank_lt⟩
  · obtain ⟨en, found, timer⟩ := Option.bind_eq_some_iff.mp timer
    cases reach : en.reach <;> simp only [reach, Option.some.injEq, reduceCtorEq] at timer
    case delay =>
      obtain ⟨q', post⟩ := sim_step_delay si le_rfl settled found reach (by omega)
      exact ⟨_, q', .of_step post.step post.routers_eq post.own post.from_at post.sim_inv post.rank_lt⟩
    all_goals
      split at timer
      · have quiet := ‹_ ∧ _›
        simp only [Option.some.injEq] at timer
        obtain ⟨router, q', post⟩ := sim_step_retrans si le_rfl settled
          (fun _ member => by rw [answered] at member; cases member) found (by simp [reach]) quiet.1 quiet.2
          (by omega) room
        exact ⟨_, q', .of_step post.step post.routers_eq post.own post.from_time post.sim_inv post.rank_lt⟩
      · cases timer
  · split at waits
    · rename_i awaits
      obtain ⟨⟨a, act⟩, owed, timer⟩ := List.mem_map.mp waits
      dsimp only [nsUnsendableDue] at timer
      obtain ⟨q', post⟩ := sim_step_nsEnds si answered room owed awaits.1 (.inr (by omega))
        fun last there => by rw [Option.mem_def.mp there, Option.getD_some] at timer; omega
      exact ⟨_, q', post⟩
    · rename_i sends
      obtain ⟨⟨a, act⟩, owed, timer⟩ := List.mem_map.mp waits
      dsimp only [nsDue, nsUnsendableDue] at timer
      by_cases assigned : ∃ x, q.nd.assignedUnicast x = true
      · obtain ⟨x, assigned⟩ := assigned
        obtain ⟨e, q', post⟩ := sim_step_ns si le_rfl settled owed assigned (by omega)
        exact ⟨_, q', .of_step post.step post.routers_eq post.own post.from_time post.sim_inv post.rank_lt⟩
      · obtain ⟨q', post⟩ := sim_step_nsEnds si answered room owed assigned (.inl fun tests => sends ⟨assigned, tests⟩)
          fun last there => by rw [Option.mem_def.mp there, Option.getD_some] at timer; omega
        exact ⟨_, q', post⟩
  · obtain ⟨sel, q', post⟩ := sim_step_routerExpires si le_rfl settled listed passed
    exact ⟨_, q',
      { runs := runs_single_step post.step, own := by simpa using post.own, from_at := post.from_time
        inv := post.sim_inv, less := by have := post.rank_le; have := post.routers_lt; omega }⟩

end LinkLayerProgress
