import LinkLayer.Lemmas.Nd.Recv.RecvClean

/-! # A place is given up before the message is learned

`apply6` gives up a neighbour's place before it writes the entry a message
teaches. `place_first` puts the run of an observation in that order: the
eviction first, from the state the message finds, then the observation, then
the queued advertisements that take the new link address. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Learning `a` and removing another neighbour `v` commute. -/
theorem setObservedEntry_remove (n : _root_.Link.Calls.NdState) (t : Nat) {a v : Ip6} (e : Option Entry)
    (other : v ≠ a) :
    (n.setEntry t v none false).setObservedEntry t a e false =
      (n.setObservedEntry t a e false).setEntry t v none false := by
  simp only [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
  congr 1
  case e_owedNs =>
    rw [List.filter_filter, List.filter_filter]
    exact List.filter_congr fun _ _ => Bool.and_comm _ _
  all_goals
    funext x
    by_cases atA : x = a
    · subst atA; simp [other, other.symm]
    · by_cases atV : x = v
      · subst atV; simp [other]
      · simp [atA, atV]

/-- Learning `a` and forgetting the failed lookup of another neighbour `v` commute. -/
theorem setObservedEntry_forget (n : _root_.Link.Calls.NdState) (t : Nat) {a v : Ip6} (e : Option Entry) :
    ({ n with failedUntil := fun x => if x = v then none else n.failedUntil x } :
        _root_.Link.Calls.NdState).setObservedEntry t a e false =
      { n.setObservedEntry t a e false with
        failedUntil := fun x => if x = v then none else (n.setObservedEntry t a e false).failedUntil x } := by
  simp only [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
  congr 1
  funext x
  split_ifs <;> rfl

/-- An eviction makes nothing late. -/
theorem late_of_evict {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {t : Nat}
    {claim : _root_.Link.Calls.EvictClaim} {v : Ip6}
    (step : _root_.Link.Calls.Step c q (.evict t claim v) q') (late : Late c q'.nd t) : Late c q.nd t := by
  obtain ⟨m, step⟩ := LinkStep.evict_iff.mp step
  have body := step.body
  cases claim with
  | peer | send =>
    rcases body with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact overdue_after_collect (m := m) late
    · exact overdue_after_failed_cleared late
  | router =>
    rcases body with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact overdue_after_collect (m := m) late
    · exact overdue_after_collect (m := m) late
    · exact overdue_after_failed_cleared late

/-- What a message makes late was late, and marked, before it. -/
theorem marked_of_late_observed {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (fresh : NoExpiredAnycast s) {m0 : Bool}
    (kept : q.nd.missedDeadline = true → m0 = true) (marked : Late c q.nd s.now.val → m0 = true)
    {a : Ip6} {after : Option Entry} {declined : Bool}
    (reach : ∀ en, after = some en → en.reach = .stale ∨ en.reach = .reachable ∨
      ∃ en0, q.nd.cache a = some en0 ∧ en0.reach = en.reach)
    (late : Late c (({ q.nd with missedDeadline := m0 } : _root_.Link.Calls.NdState).observe
      s.now.val a after declined) s.now.val) : m0 = true := by
  by_contra unmarked
  have unmissed : q.nd.missedDeadline = false := by simpa using mt kept unmarked
  have timely : ¬ Late c q.nd s.now.val := mt marked unmarked
  refine (observation_clean declined timely (owedNsReachCompat_of_inv inv)
    (no_expired_of_clean_noExpiredAnycast inv fresh unmissed timely) reach).1 ?_
  cases declined <;> exact late

/-- The state `q'` in which a message is read at `t`, once `before` gave up at
most one place in `q`. `m0` says whether a deadline was missed before it. -/
structure PlaceGiven (c : _root_.Link.Calls.Config) (q : _root_.Link.Calls.State) (t : Nat) (m0 : Bool)
    (before : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) before q'
  place : before = [] ∨ ∃ claim v, before = [.evict t claim v]
  kept : q' = { q with nd := { q.nd with
    cache := q'.nd.cache, since := q'.nd.since, entered := q'.nd.entered, sent := q'.nd.sent, lost := q'.nd.lost
    owedNs := q'.nd.owedNs, failedUntil := q'.nd.failedUntil, owedUp := q'.nd.owedUp
    missedDeadline := q'.nd.missedDeadline } }
  cache : ∀ a, (∀ claim, .evict t claim a ∉ before) → q'.nd.cache a = q.nd.cache a
  missed : _root_.Link.Calls.missedAt c q'.nd t m0

/-- No place is given up. -/
theorem PlaceGiven.none {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {t : Nat} {m0 : Bool}
    (missed : _root_.Link.Calls.missedAt c q.nd t m0) : PlaceGiven c q t m0 [] q :=
  { runs := .nil rfl, place := .inl rfl, kept := rfl, cache := fun _ _ => rfl, missed }

/-- With nothing given up the message is read in the state it found. -/
theorem PlaceGiven.same {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {t : Nat} {m0 : Bool}
    (given : PlaceGiven c q t m0 [] q') : q' = q := runs_nil_eq given.runs

theorem PlaceGiven.marked {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {t : Nat} {m0 : Bool}
    {before : List _root_.Link.Calls.Ev} (given : PlaceGiven c q t m0 before q') :
    (q'.nd.missedDeadline || m0) = m0 := by
  cases h : q'.nd.missedDeadline
  · rfl
  · exact (given.missed.mpr (.inl h)).symm

section Kept

variable {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {t : Nat} {m0 : Bool}
  {before : List _root_.Link.Calls.Ev} (given : PlaceGiven c q t m0 before q')
include given

theorem PlaceGiven.arp : q'.arp = q.arp := congrArg (·.arp) given.kept
theorem PlaceGiven.own : q'.nd.own = q.nd.own := congrArg (·.nd.own) given.kept
theorem PlaceGiven.routers : q'.nd.routers = q.nd.routers := congrArg (·.nd.routers) given.kept
theorem PlaceGiven.dest : q'.nd.dest = q.nd.dest := congrArg (·.nd.dest) given.kept
theorem PlaceGiven.vars : q'.nd.vars = q.nd.vars := congrArg (·.nd.vars) given.kept
theorem PlaceGiven.owedNa : q'.nd.owedNa = q.nd.owedNa := congrArg (·.nd.owedNa) given.kept
theorem PlaceGiven.ras : q'.nd.ras = q.nd.ras := congrArg (·.nd.ras) given.kept
theorem PlaceGiven.retransChangedAt : q'.nd.retransChangedAt = q.nd.retransChangedAt := congrArg (·.nd.retransChangedAt) given.kept
theorem PlaceGiven.ipv6Disabled : q'.nd.ipv6Disabled = q.nd.ipv6Disabled := congrArg (·.nd.ipv6Disabled) given.kept
theorem PlaceGiven.routerPlaces : q'.nd.routerPlaces = q.nd.routerPlaces := congrArg (·.nd.routerPlaces) given.kept
theorem PlaceGiven.routerNext : q'.nd.routerNext = q.nd.routerNext := congrArg (·.nd.routerNext) given.kept
theorem PlaceGiven.routerTold : q'.nd.routerTold = q.nd.routerTold := congrArg (·.nd.routerTold) given.kept

end Kept

/-- An eviction from the state after the message is one from the state before it. -/
theorem evict_before_observed {c : _root_.Link.Calls.Config} {q q1 : _root_.Link.Calls.State} {t : Nat}
    {claim : _root_.Link.Calls.EvictClaim} {a v : Ip6} {after : Option Entry} {m0 : Bool}
    (clock : q.arp.clock = t) (missed : _root_.Link.Calls.missedAt c q.nd t m0)
    (late : Late c q.nd t → m0 = true)
    (observedLate : Late c (({ q.nd with missedDeadline := m0 } : _root_.Link.Calls.NdState).setObservedEntry
      t a after false) t → m0 = true)
    (other : v ≠ a)
    (step : _root_.Link.Calls.Step c
      { q with nd := ({ q.nd with missedDeadline := m0 } : _root_.Link.Calls.NdState).setObservedEntry t a after false }
      (.evict t claim v) q1) :
    ∃ q', PlaceGiven c q t m0 [.evict t claim v] q' ∧ q'.nd.missedDeadline = m0 ∧
      { q' with nd := q'.nd.setObservedEntry t a after false } = q1 := by
  subst clock
  obtain ⟨m, step⟩ := LinkStep.evict_iff.mp step
  have same : m = m0 := by
    rw [Bool.eq_iff_iff]
    exact step.missed.trans ⟨fun h => h.elim id fun over => observedLate (.of_overdue over), .inl⟩
  subst same
  have cacheV : (({ q.nd with missedDeadline := m } : _root_.Link.Calls.NdState).setObservedEntry
      q.arp.clock a after false).cache v = q.nd.cache v := by
    simp [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, other]
  have failedV : (({ q.nd with missedDeadline := m } : _root_.Link.Calls.NdState).setObservedEntry
      q.arp.clock a after false).failedUntil v = q.nd.failedUntil v := by
    simp [_root_.Link.Calls.NdState.setObservedEntry, other]
  have owedV (act : Action) (h : (v, act) ∈ q.nd.owedNs) :
      (v, act) ∈ (({ q.nd with missedDeadline := m } : _root_.Link.Calls.NdState).setObservedEntry
        q.arp.clock a after false).owedNs := by
    simp [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, h, other]
  have allowed : claim.Allowed q.nd v := by
    have allowed := step.claim_allowed
    cases claim with
    | peer | router => exact allowed
    | send => exact ⟨allowed.1, allowed.2.1,
        allowed.2.2.imp (fun h => (List.mem_filter.mp h).1) fun h => (List.mem_filter.mp h).1⟩
  have finish (n : _root_.Link.Calls.NdState) (removes : claim.Removes c q q.arp.clock v m { q with nd := n })
      (kept : n = { q.nd with
        cache := n.cache, since := n.since, entered := n.entered, sent := n.sent, lost := n.lost, owedNs := n.owedNs
        failedUntil := n.failedUntil, owedUp := n.owedUp, missedDeadline := n.missedDeadline })
      (cache : ∀ x, x ≠ v → n.cache x = q.nd.cache x) (mark : n.missedDeadline = m)
      (next : { q with nd := n.setObservedEntry q.arp.clock a after false } = q1) :
      ∃ q', PlaceGiven c q q.arp.clock m [.evict q.arp.clock claim v] q' ∧ q'.nd.missedDeadline = m ∧
        { q' with nd := q'.nd.setObservedEntry q.arp.clock a after false } = q1 := by
    have evict : _root_.Link.Calls.Step c q (.evict q.arp.clock claim v) { q with nd := n } :=
      LinkStep.evict_iff.mpr ⟨m, {
        clock_le := le_rfl, enabled := step.enabled, vacant := step.vacant.imp_right cacheV.symm.trans
        claim_allowed := allowed, missed, body := removes }⟩
    exact ⟨_, {
      runs := runs_single evict
      place := .inr ⟨claim, v, rfl⟩
      kept := congrArg (fun n => ({ q with nd := n } : _root_.Link.Calls.State)) kept
      cache := fun x kept => cache x fun h => kept claim (by simp [h])
      missed := ⟨fun h => .inl (mark.trans h), fun h => h.elim mark.symm.trans fun over =>
        late (late_of_evict evict (.of_overdue over))⟩ }, mark, next⟩
  have removed (up : List _root_.Link.Calls.Up) :=
    congrArg (fun n : _root_.Link.Calls.NdState =>
      ({ q with nd := { n with owedUp := up, missedDeadline := m } } : _root_.Link.Calls.State))
      (setObservedEntry_remove q.nd q.arp.clock after other)
  have forgotten := congrArg (fun n : _root_.Link.Calls.NdState =>
      ({ q with nd := { n with missedDeadline := m } } : _root_.Link.Calls.State))
      (setObservedEntry_forget (v := v) q.nd q.arp.clock (a := a) after)
  have gone (up : List _root_.Link.Calls.Up) (x : Ip6) (h : x ≠ v) :
      ({ q.nd.setEntry q.arp.clock v none false with owedUp := up, missedDeadline := m } :
        _root_.Link.Calls.NdState).cache x = q.nd.cache x := by
    simp [_root_.Link.Calls.NdState.setEntry, h]
  have body := step.body
  cases claim with
  | peer | send =>
    rcases body with ⟨en, found, stale, noMulticast, noUnicast, rfl⟩ | ⟨found, failed, rfl⟩
    · exact finish { q.nd.setEntry q.arp.clock v none false with missedDeadline := m }
        (.inl ⟨en, cacheV ▸ found, stale, mt (owedV _) noMulticast, mt (owedV _) noUnicast, rfl⟩)
        rfl (gone q.nd.owedUp) rfl (removed q.nd.owedUp)
    · exact finish { q.nd with
          failedUntil := fun x => if x = v then none else q.nd.failedUntil x, missedDeadline := m }
        (.inr ⟨cacheV ▸ found, failedV ▸ failed, rfl⟩) rfl (fun _ _ => rfl) rfl forgotten
  | router =>
    rcases body with ⟨en, found, unresolved, room, rfl⟩ | ⟨en, found, resolved, rfl⟩ | ⟨found, failed, rfl⟩
    · exact finish { q.nd.setEntry q.arp.clock v none false with
          owedUp := q.nd.owedUp ++ [.unreachable v.toList false], missedDeadline := m }
        (.inl ⟨en, cacheV ▸ found, unresolved, room, rfl⟩) rfl (gone _) rfl (removed _)
    · exact finish { q.nd.setEntry q.arp.clock v none false with missedDeadline := m }
        (.inr (.inl ⟨en, cacheV ▸ found, resolved, rfl⟩)) rfl (gone q.nd.owedUp) rfl
        (removed q.nd.owedUp)
    · exact finish { q.nd with
          failedUntil := fun x => if x = v then none else q.nd.failedUntil x, missedDeadline := m }
        (.inr (.inr ⟨cacheV ▸ found, failedV ▸ failed, rfl⟩)) rfl (fun _ _ => rfl) rfl forgotten

/-- The run after a message `a` was learned from, with the place given up put
before the message. -/
theorem place_first {c : _root_.Link.Calls.Config} {q q1 : _root_.Link.Calls.State} {t : Nat} {a : Ip6}
    {after : Option Entry} {m0 declined : Bool} {es : List _root_.Link.Calls.Ev}
    (clock : q.arp.clock = t) (missed : _root_.Link.Calls.missedAt c q.nd t m0)
    (late : Late c q.nd t → m0 = true)
    (observedLate : Late c (({ q.nd with missedDeadline := m0 } : _root_.Link.Calls.NdState).observe
      t a after declined) t → m0 = true)
    (kind : ∀ e ∈ es, (∃ claim v, v ≠ a ∧ e = .evict t claim v) ∨ ∃ sol mac, e = .retargetNa sol mac)
    (once : ∀ e ∈ es.tail, ¬ ∃ claim v, e = .evict t claim v)
    (refused : declined = true → es = [])
    (run : Machines.Rfc.Runs (fun x => x = { q with
        nd := ({ q.nd with missedDeadline := m0 } : _root_.Link.Calls.NdState).observe t a after declined })
      (_root_.Link.Calls.Step c) es q1) :
    ∃ before rest q', es = before ++ rest ∧ PlaceGiven c q t m0 before q' ∧
      q'.nd.cache a = q.nd.cache a ∧ (∀ e ∈ rest, ∃ sol mac, e = .retargetNa sol mac) ∧
      Machines.Rfc.Runs (fun x => x = { q' with
          nd := ({ q'.nd with missedDeadline := m0 } : _root_.Link.Calls.NdState).observe t a after declined })
        (_root_.Link.Calls.Step c) rest q1 := by
  by_cases unmoved : ∀ e ∈ es, ∃ sol mac, e = .retargetNa sol mac
  · exact ⟨[], es, q, rfl, .none missed, rfl, unmoved, run⟩
  cases es with
  | nil => exact (unmoved (by simp)).elim
  | cons first rest =>
    have later : ∀ e ∈ rest, ∃ sol mac, e = .retargetNa sol mac := fun e member =>
      (kind e (List.mem_cons_of_mem _ member)).resolve_left fun ⟨claim, v, _, h⟩ => once e member ⟨claim, v, h⟩
    rcases kind first List.mem_cons_self with ⟨claim, v, other, rfl⟩ | retarget
    · obtain rfl : declined = false := by
        cases declined
        · rfl
        · cases refused rfl
      obtain ⟨q2, step, remaining⟩ := runs_cons_split run
      obtain ⟨q', given, mark, rfl⟩ := evict_before_observed clock missed late observedLate other step
      refine ⟨[_], rest, q', rfl, given, given.cache a (by simp [other.symm]), later, ?_⟩
      subst mark
      exact remaining
    · exact (unmoved (List.forall_mem_cons.mpr ⟨retarget, later⟩)).elim

end LinkLayerNdRecv
