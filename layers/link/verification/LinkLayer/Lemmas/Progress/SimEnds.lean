import LinkLayer.Lemmas.Progress.SimStep

/-! # A solicitation that no address can send ends its lookup

This file: `SimProgress`, what one round of the simulation gives, and `sim_step_nsEnds`. -/

open LinkLayerState
open _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

variable {c : _root_.Link.Calls.Config} {dom rdom : List Ip6} {q q' : _root_.Link.Calls.State} {t : Nat}

/-- The link's own events `es` at `t` lead from `q` to `q'`, which has less left to do. -/
structure SimProgress (c : _root_.Link.Calls.Config) (dom rdom : List Ip6) (q : _root_.Link.Calls.State) (t : Nat)
    (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  own : ∀ e ∈ es, (_root_.Link.Calls.rfc c).Own e
  from_at : (_root_.Link.Calls.rfc c).From t es
  inv : SimInv c dom rdom q' t
  less : simRank dom q' + simRouters rdom q' < simRank dom q + simRouters rdom q

theorem SimProgress.of_step {e : _root_.Link.Calls.Ev} (step : _root_.Link.Calls.Step c q e q')
    (routers : q'.nd.routers = q.nd.routers) (own : (_root_.Link.Calls.rfc c).Own e)
    (from_at : (_root_.Link.Calls.rfc c).From t [e]) (inv : SimInv c dom rdom q' t)
    (less : simRank dom q' < simRank dom q) : SimProgress c dom rdom q t [e] q' where
  runs := runs_single_step step
  own := by simpa using own
  from_at := from_at
  inv := inv
  less := by rw [simRouters_eq_of routers]; omega

/-- With no own address left and none under test, a solicitation that is due ends the lookup of its neighbor. -/
theorem sim_step_nsEnds (si : SimInv c dom rdom q t) (answered : q.nd.owedNa = [])
    (room : c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length) = false) {a : Ip6} {act : Action}
    (owed : (a, act) ∈ q.nd.owedNs) (unassigned : ¬ ∃ x, q.nd.assigned x = true)
    (untested : ¬ ∃ x, q.nd.tentative x = true)
    (due : ∀ last ∈ (q.nd.nsTimes a).getLast?, last + q.nd.vars.retransTimer ≤ t) :
    ∃ q', SimProgress c dom rdom q t [.nsEnds t a] q' := by
  obtain ⟨listed, few, kind⟩ := si.owedNs_inv a act owed
  obtain ⟨en, found, waits⟩ : ∃ en, q.nd.cache a = some en ∧ (en.reach = .incomplete ∨ en.reach = .probe) := by
    rcases kind with ⟨-, en, found, reach⟩ | ⟨-, en, found, reach⟩
    exacts [⟨en, found, .inl reach⟩, ⟨en, found, .inr reach⟩]
  let told : List _root_.Link.Calls.Up := if en.reach = .incomplete then [.unreachable a.toList] else []
  let q' : _root_.Link.Calls.State := { q.at t with nd := { q.nd.setEntry t a none false with
    owedUp := q.nd.owedUp ++ told, missedDeadline := false } }
  have step : _root_.Link.Calls.Step c q (.nsEnds t a) q' := LinkStep.nsEnds_iff.mpr ⟨false, en,
    { clock_le := si.clock_le, ipv6_on := si.ipv6_enabled, owed := ⟨act, owed⟩, unassigned, untested, due
      missed := missedAt_of_not_late si.missed_false si.not_overdue, found, room := fun _ => by simp [room]
      next := rfl }⟩
  have cached : ∀ x, q'.nd.cache x = if x = a then none else q.nd.cache x := fun _ => rfl
  have held {x en'} (there : q'.nd.cache x = some en') : x ≠ a ∧ q.nd.cache x = some en' := by
    rw [cached] at there
    split at there
    · cases there
    · exact ⟨‹_›, there⟩
  have since : ∀ x, x ≠ a → q'.nd.since x = q.nd.since x := fun x other => by
    simp [q', _root_.Link.Calls.NdState.setEntry, other]
  have sent : ∀ x, x ≠ a → q'.nd.sent x = q.nd.sent x := fun x other => by
    simp [q', _root_.Link.Calls.NdState.setEntry, other]
  have owes : ∀ x act', (x, act') ∈ q'.nd.owedNs ↔ (x, act') ∈ q.nd.owedNs ∧ x ≠ a := fun x act' => by
    simp [q', _root_.Link.Calls.NdState.setEntry]
  have noneOwed : ∀ s, s ∉ q'.nd.owedNa := fun s there => by
    have there : s ∈ q.nd.owedNa := there
    rw [answered] at there; cases there
  have settled : ¬ Late c q'.nd t := by
    rintro ⟨-, dad | ⟨x, en', there, wait⟩ | ⟨x, act', owed', late⟩ | ⟨s, member, -⟩ | routers⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, .inl dad⟩
    · obtain ⟨other, there⟩ := held there
      rw [since x other, owes, owes] at wait
      exact si.not_overdue ⟨si.ipv6_enabled, .inr (.inl ⟨x, en', there, wait.imp_right fun ⟨reach, multi, uni, late⟩ =>
        ⟨reach, fun h => multi ⟨h, other⟩, fun h => uni ⟨h, other⟩, late⟩⟩)⟩
    · obtain ⟨owed', other⟩ := (owes x act').mp owed'
      rw [since x other] at late
      exact si.not_overdue ⟨si.ipv6_enabled, .inr (.inr (.inl ⟨x, act', owed', late⟩))⟩
    · exact noneOwed s member
    · exact si.not_overdue ⟨si.ipv6_enabled, .inr (.inr (.inr (.inr routers)))⟩
  have inv : SimInv c dom rdom q' t :=
    { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid, arp_owed_nil := si.arp_owed_nil
      clock_le := le_refl _, ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := settled
      transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
      own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
      cache_dom := fun x en' there => si.cache_dom x en' (held there).2
      cache_link := fun x en' there => si.cache_link x en' (held there).2
      sent_le := fun x en' there => by rw [sent x (held there).1]; exact si.sent_le x en' (held there).2
      owedNs_nodup := si.owedNs_nodup.filter _
      owedNs_uniq := fun x a₁ a₂ h₁ h₂ => si.owedNs_uniq x a₁ a₂ ((owes x a₁).mp h₁).1 ((owes x a₂).mp h₂).1
      owedNs_inv := fun x act' there => by
        obtain ⟨there, other⟩ := (owes x act').mp there
        rw [sent x other, cached, ite_eq_right other]
        exact si.owedNs_inv x act' there
      owedNa_inv := fun s member => absurd member (noneOwed s)
      routers_dom := si.routers_dom, places_agree := si.places_agree }
  refine ⟨q', .of_step step rfl ⟨rfl, rfl⟩ (fun e member t' time => ?_) inv ?_⟩
  · obtain rfl := List.mem_singleton.mp member
    exact (Option.some.inj time).le
  · have cache : (dom.map (simCacheWeight q')).sum + 20 ≤ (dom.map (simCacheWeight q)).sum := by
      refine list_sum_map_sub dom _ _ a 20 si.dom_nodup listed (fun x _ other => ?_) ?_
      · simp only [simCacheWeight, cached, sent x other, owes, other, ne_eq, not_false_eq_true, and_true]
        rfl
      · simp only [simCacheWeight, cached, found, ↓reduceIte]
        rcases waits with reach | reach <;> simp only [reach] <;> omega
    have up : q'.nd.owedUp.length ≤ q.nd.owedUp.length + 1 := by
      simp only [q', told, List.length_append]
      split <;> simp
    have na : q'.nd.owedNa = [] := answered
    have own : q'.nd.own = q.nd.own := rfl
    unfold simRank
    rw [na, answered, own, List.map_nil, List.map_nil]
    omega

end LinkLayerProgress
