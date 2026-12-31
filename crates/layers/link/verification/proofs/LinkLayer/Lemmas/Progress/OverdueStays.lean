import LinkLayer.Lemmas.Progress.OverdueNext
import LinkLayer.Lemmas.Progress.Agree
import LinkLayer.Inv.State.Invariant.Cooldown

/-! # A send makes nothing overdue the time after

`Back` leaves two deadlines to a deferral recorded at `T`: the next Duplicate Address Detection
solicitation and an owed anycast advertisement. `Stays` says of a state change that it starts and
moves neither. So with `Back` and `Stays` a state overdue at `T + 1` was overdue then before the
change, with a deferral or without. Every silent event at `T` has both, and so has an IPv6 send. -/

open Machines Aeneas.Std
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

/-- The Neighbor Cache entry is there and not INCOMPLETE. -/
abbrev Ready (e : Option Entry) : Prop := e.any (·.reach != .incomplete) = true

/-- `n'` runs no address test `n` did not run, with the same times, and owes no advertisement `n`
did not owe or could not yet send. -/
structure Stays (n n' : _root_.Link.Calls.NdState) : Prop where
  test : ∀ a d, n'.test a = some d → n.test a = some d
  times : n'.dadTimes = n.dadTimes
  started : n'.started = n.started
  refused : n'.dadRefused = n.dadRefused
  retrans : n'.vars.retransTimer = n.vars.retransTimer
  changed : n'.retransChangedAt = n.retransChangedAt
  owed : ∀ s ∈ n'.owedNa, ∃ s₀ ∈ n.owedNa,
    s₀.received = s.received ∧ s₀.ip = s.ip ∧ s₀.target = s.target
  anycast : ∀ a, (n'.own.any fun o => o.address == a && o.anycast) = true →
    (n.own.any fun o => o.address == a && o.anycast) = true
  ready : ∀ a, Ready (n'.cache a) → Ready (n.cache a)
  deferrals : n'.deferrals = n.deferrals

theorem Stays.refl (n : _root_.Link.Calls.NdState) : Stays n n :=
  ⟨fun _ _ h => h, rfl, rfl, rfl, rfl, rfl, fun s h => ⟨s, h, rfl, rfl, rfl⟩, fun _ h => h,
    fun _ h => h, rfl⟩

theorem Stays.trans {n n₁ n₂ : _root_.Link.Calls.NdState} (h₁ : Stays n n₁) (h₂ : Stays n₁ n₂) :
    Stays n n₂ where
  test a d h := h₁.test a d (h₂.test a d h)
  times := h₂.times.trans h₁.times
  started := h₂.started.trans h₁.started
  refused := h₂.refused.trans h₁.refused
  retrans := h₂.retrans.trans h₁.retrans
  changed := h₂.changed.trans h₁.changed
  owed s h := by
    obtain ⟨s₁, m₁, r₁, i₁, t₁⟩ := h₂.owed s h
    obtain ⟨s₀, m₀, r₀, i₀, t₀⟩ := h₁.owed s₁ m₁
    exact ⟨s₀, m₀, r₀.trans r₁, i₀.trans i₁, t₀.trans t₁⟩
  anycast a h := h₁.anycast a (h₂.anycast a h)
  ready a h := h₁.ready a (h₂.ready a h)
  deferrals := h₂.deferrals.trans h₁.deferrals

/-- The frame: a state that keeps every field `Stays` reads, but may drop owed advertisements. -/
theorem Stays.frame {n n' : _root_.Link.Calls.NdState} (own : n'.own = n.own)
    (times : n'.dadTimes = n.dadTimes) (started : n'.started = n.started)
    (refused : n'.dadRefused = n.dadRefused) (vars : n'.vars = n.vars)
    (changed : n'.retransChangedAt = n.retransChangedAt)
    (owed : ∀ s ∈ n'.owedNa, ∃ s₀ ∈ n.owedNa,
      s₀.received = s.received ∧ s₀.ip = s.ip ∧ s₀.target = s.target)
    (cache : n'.cache = n.cache) (deferrals : n'.deferrals = n.deferrals) : Stays n n' where
  test a d h := by unfold _root_.Link.Calls.NdState.test at h ⊢; rwa [own] at h
  times := times
  started := started
  refused := refused
  retrans := by rw [vars]
  changed := changed
  owed := owed
  anycast a h := by rwa [own] at h
  ready a h := by rwa [cache] at h
  deferrals := deferrals

/-- Closes `Stays n n'` when `n'` keeps every field `Stays` reads. -/
macro "stays_same" : tactic => `(tactic|
  exact Stays.frame rfl rfl rfl rfl rfl rfl (fun s h => ⟨s, h, rfl, rfl, rfl⟩) rfl rfl)

theorem stays_setEntry {n : _root_.Link.Calls.NdState} {t : Nat} {a : Ip6} {e : Option Entry}
    {confirmed : Bool} (h : Ready e → Ready (n.cache a)) : Stays n (n.setEntry t a e confirmed) :=
  { Stays.refl n with
    ready := fun x hx => by
      dsimp only [_root_.Link.Calls.NdState.setEntry] at hx
      split at hx
      · next same => subst same; exact h hx
      · exact hx }

theorem stays_act (n : _root_.Link.Calls.NdState) (a : Ip6) (acts : List Action) (cap : Option Nat) :
    Stays n (n.act a acts cap) :=
  Stays.frame rfl rfl rfl rfl rfl rfl (fun s h => ⟨s, by
    dsimp only [_root_.Link.Calls.NdState.act] at h
    split at h
    · exact List.mem_of_mem_filter h
    · exact h, rfl, rfl, rfl⟩) rfl rfl

/-- No event of an entry's own makes it leave INCOMPLETE. -/
theorem nudStep_ready (e : Option Entry) (ev : Event) (h : Ready (nudStep e ev).1) : Ready e := by
  unfold Ready at h ⊢
  rcases e with _ | ⟨reach, link, router⟩
  · cases ev <;> simp [nudStep] at h
  · cases reach <;> cases ev <;> simp_all [nudStep]
    split at h <;> simp_all

theorem stays_applyNud (n : _root_.Link.Calls.NdState) (cap : Option Nat) (t : Nat) (a : Ip6)
    (ev : Event) : Stays n (n.applyNud cap t a ev) := by
  have step : Stays n ((n.setEntry t a (nudStep (n.cache a) ev).1 false).act a
      (nudStep (n.cache a) ev).2 cap) :=
    (stays_setEntry (nudStep_ready _ ev)).trans (stays_act _ a _ cap)
  unfold _root_.Link.Calls.NdState.applyNud
  dsimp only
  split
  · exact Stays.refl n
  · cases ev <;> dsimp only <;> split <;>
      first | exact step | exact step.trans (by stays_same)

theorem stays_ends {c : _root_.Link.Calls.Config} {n n' : _root_.Link.Calls.NdState} {a : Ip6}
    (distinct : OwnNodup n) (h : n.Ends c a .unique n') : Stays n n' := by
  obtain ⟨own', reports, ⟨disabled, -, -, own⟩, rfl⟩ := h
  subst own
  have from_own : ∀ o ∈ n.own.map (fun o => if o.address = a then { o with status := .assigned false } else o),
      ∃ o₀ ∈ n.own, o₀.address = o.address ∧ o₀.anycast = o.anycast ∧
        ∀ d, o.status = .tentative d → o = o₀ := by
    intro o ho
    obtain ⟨o₀, h₀, rfl⟩ := List.mem_map.mp ho
    refine ⟨o₀, h₀, ?_⟩
    split
    · exact ⟨rfl, rfl, fun d h => by cases h⟩
    · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  refine { Stays.refl n with test := ?_, owed := ?_, anycast := ?_, ready := ?_ }
  · intro x d hx
    refine test_of_sub distinct (fun o ho d hs => ?_) hx
    dsimp only at ho
    have ho' : o ∈ n.own.map (fun o => if o.address = a then { o with status := .assigned false } else o) := by
      split at ho
      · exact List.mem_of_mem_filter ho
      · exact ho
    obtain ⟨o₀, h₀, -, -, same⟩ := from_own o ho'
    exact same d hs ▸ h₀
  · intro s hs
    dsimp only at hs
    split at hs
    · cases hs
    · exact ⟨s, hs, rfl, rfl, rfl⟩
  · intro x hx
    obtain ⟨o, ho, hp⟩ := List.any_eq_true.mp hx
    dsimp only at ho
    have ho' : o ∈ n.own.map (fun o => if o.address = a then { o with status := .assigned false } else o) := by
      split at ho
      · exact List.mem_of_mem_filter ho
      · exact ho
    obtain ⟨o₀, h₀, addr, any, -⟩ := from_own o ho'
    exact List.any_eq_true.mpr ⟨o₀, h₀, by rw [addr, any]; exact hp⟩
  · intro x hx
    dsimp only at hx
    split at hx
    · cases hx
    · exact hx

theorem age_keeps {now : Nat} {o₀ o : OwnAddress} (h : (age now o₀).1 = some o) :
    o.address = o₀.address ∧ o.anycast = o₀.anycast := by
  unfold age at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩

theorem stays_age {n : _root_.Link.Calls.NdState} (distinct : OwnNodup n) (now : Nat)
    (up : List _root_.Link.Calls.Up) (m : Bool) :
    Stays n { n with
      own := n.own.filterMap fun o => (age now o).1
      owedNa := _root_.Link.Calls.filterAssignedNa (n.own.filterMap fun o => (age now o).1) n.owedNa
      owedUp := up
      missedDeadline := m } :=
  { Stays.refl n with
    test := fun x d hx => test_of_sub distinct (fun o ho d hs => by
      obtain ⟨o₀, h₀, aged⟩ := List.mem_filterMap.mp ho
      rw [age_tentative aged hs]
      exact h₀) hx
    owed := fun s hs => ⟨s, List.mem_of_mem_filter hs, rfl, rfl, rfl⟩
    anycast := fun x hx => by
      obtain ⟨o, ho, hp⟩ := List.any_eq_true.mp hx
      obtain ⟨o₀, h₀, aged⟩ := List.mem_filterMap.mp ho
      obtain ⟨addr, any⟩ := age_keeps aged
      exact List.any_eq_true.mpr ⟨o₀, h₀, by rw [← addr, ← any]; exact hp⟩ }

theorem overdue_next_back {c : _root_.Link.Calls.Config} {T : Nat} {n n' : _root_.Link.Calls.NdState}
    (back : Back c T n n') (stays : Stays n n') (slack : 1 ≤ c.timerSlack)
    (late : LinkLayerState.Late c n' (T + 1)) : LinkLayerState.Late c n (T + 1) := by
  obtain ⟨enabled, cases'⟩ := late
  have moved : ∀ due src, n'.Moved (T + 1) due src ↔ n.Moved (T + 1) due src := by
    intro due src; unfold _root_.Link.Calls.NdState.Moved; rw [stays.deferrals]
  refine ⟨back.1 enabled, ?_⟩
  rcases cases' with ⟨a, d, tested, due⟩ | entry | solicit | ⟨s, member, anycast, ready, late, still⟩ | router
  · refine Or.inl ⟨a, d, stays.test a d tested, ?_⟩
    simpa only [moved, _root_.Link.Calls.NdState.dadRetryAt, stays.times, stays.started, stays.refused,
      stays.retrans, stays.changed] using due
  · obtain ⟨-, vars, -, cache, -, -, -⟩ := back
    obtain ⟨a, en', held, timer⟩ := entry
    refine Or.inr (Or.inl ?_)
    rcases cache a en' held with fresh | ⟨en, before, reach, since, owed⟩
    · rcases timer with ⟨-, late⟩ | ⟨-, -, -, late⟩ <;> omega
    · refine ⟨a, en, before, ?_⟩
      rcases timer with ⟨delay, late⟩ | ⟨probing, noMulti, noUni, late⟩
      · exact Or.inl ⟨reach.trans delay, by omega⟩
      · rw [stays.retrans, stays.changed] at late
        exact Or.inr ⟨reach ▸ probing, fun h => noMulti (owed _ h), fun h => noUni (owed _ h), by omega⟩
  · obtain ⟨-, -, -, -, fine, -, uns⟩ := back
    obtain ⟨a, act, member, ⟨late, still⟩ | ⟨late, still⟩⟩ := solicit
    · have late' : nsDue n' a + c.timerSlack < T + 1 := late
      refine Or.inr (Or.inr (Or.inl ?_))
      rcases fine (a, act) member with fresh | ⟨before, sooner⟩
      · dsimp only at fresh; omega
      · dsimp only at sooner
        refine ⟨a, act, before, Or.inl ⟨(by omega : nsDue n a + c.timerSlack < T + 1), ?_⟩⟩
        rintro ⟨src, recorded, due, assigned⟩
        exact still ⟨src, by rw [stays.deferrals]; exact recorded, by omega, assigned⟩
    · have late' : nsUnsendableDue n' a + c.timerSlack < T + 1 := late
      rcases uns (a, act) member with fresh | ⟨before, sooner⟩ | ⟨en, held, reach, noM, noU, le⟩
      · dsimp only at fresh; omega
      · refine Or.inr (Or.inr (Or.inl ⟨a, act, before, Or.inr ⟨
          Nat.lt_of_le_of_lt (Nat.add_le_add_right (by simpa only [nsUnsendableDue] using sooner) c.timerSlack) late', ?_⟩⟩))
        rintro ⟨src, recorded, due, assigned⟩
        exact still ⟨src, by rw [stays.deferrals]; exact recorded, by dsimp only [nsUnsendableDue] at sooner; omega, assigned⟩
      · exact Or.inr (Or.inl ⟨a, en, held, Or.inr ⟨reach, noM, noU,
          Nat.lt_of_le_of_lt (Nat.add_le_add_right (by simpa only using le) c.timerSlack) late'⟩⟩)
  · obtain ⟨s₀, member₀, received, ip, target⟩ := stays.owed s member
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨s₀, member₀, ?_, ?_, by omega, ?_⟩)))
    · rw [target]; exact stays.anycast _ anycast
    · rw [ip]; exact ready.imp id (stays.ready _)
    · rw [received, ← moved]; exact still
  · obtain ⟨-, -, -, -, -, routers, -⟩ := back
    obtain ⟨a, d, listed, late⟩ := router
    rcases routers a d listed with fresh | before
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, d, before, late⟩)))

/-- A step stamped `T` leaves the clock at `T`. -/
theorem clock_of_time {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {e : _root_.Link.Calls.Ev} {T : Nat} (step : _root_.Link.Calls.Step c q e q')
    (time : (_root_.Link.Calls.rfc c).time e = some T) : q'.arp.clock = T := by
  have h := step_clock_eq step
  rwa [time] at h

theorem silent_step_next {c : _root_.Link.Calls.Config} {T : Nat} {q q' : _root_.Link.Calls.State}
    {e : _root_.Link.Calls.Ev} (step : _root_.Link.Calls.Step c q e q')
    (silent : LinkLayerState.LinkSilentAt c T e) (kind : NsKind q.nd) (distinct : OwnNodup q.nd) :
    Back c T q.nd q'.nd ∧ Stays q.nd q'.nd := by
  have timed : (_root_.Link.Calls.rfc c).time e = some T → Back c T q.nd q'.nd := fun time =>
    step_back step (fun t h => by subst h; cases silent.below_nil) (clock_of_time step time) kind distinct
  have stamped : (_root_.Link.Calls.rfc c).time e ≠ none → Back c T q.nd q'.nd := fun h =>
    timed (silent.time_eq.resolve_left h)
  cases e with
  | station se =>
    obtain ⟨arp', m, step⟩ := LinkStep.station_iff.mp step
    obtain rfl := step.next
    exact ⟨by back_same, by stays_same⟩
  | arpResolutionFailed _ =>
    obtain rfl := (LinkStep.arpResolutionFailed_iff.mp step).next
    exact ⟨by back_same, by stays_same⟩
  | collectDest _ =>
    subst step
    exact ⟨by back_same, by stays_same⟩
  | retargetNa s mac =>
    obtain ⟨pre, post, step⟩ := LinkStep.retargetNa_iff.mp step
    have split := step.owed_split
    obtain rfl := step.next
    refine ⟨by back_same, Stays.frame rfl rfl rfl rfl rfl rfl (fun x hx => ?_) rfl rfl⟩
    dsimp only at hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with h | rfl | h
    · exact ⟨x, by rw [split]; simp [h], rfl, rfl, rfl⟩
    · exact ⟨s, by rw [split]; simp, rfl, rfl, rfl⟩
    · exact ⟨x, by rw [split]; simp [h], rfl, rfl, rfl⟩
  | tick t =>
    refine ⟨stamped (by intro h; cases h), ?_⟩
    obtain ⟨-, m, -, rfl⟩ := step
    stays_same
  | collect t a =>
    refine ⟨stamped (by intro h; cases h), ?_⟩
    obtain ⟨en, m, step⟩ := LinkStep.collect_iff.mp step
    obtain rfl := step.next
    exact (stays_setEntry (t := t) (a := a) (e := none) (confirmed := false)
      (fun h => by cases h)).trans (by stays_same)
  | evict t claim a =>
    refine ⟨stamped (by intro h; cases h), ?_⟩
    obtain ⟨m, step⟩ := LinkStep.evict_iff.mp step
    have body := step.body
    have cleared : Stays q.nd (q.nd.setEntry t a none false) := stays_setEntry (fun h => by cases h)
    cases claim with
    | peer | send =>
      rcases body with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact cleared.trans (by stays_same)
      · stays_same
    | router =>
      rcases body with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact cleared.trans (by stays_same)
      · exact cleared.trans (by stays_same)
      · stays_same
  | collectRouter t a =>
    refine ⟨stamped (by intro h; cases h), ?_⟩
    obtain ⟨m, step⟩ := LinkStep.collectRouter_iff.mp step
    obtain ⟨_, _, rfl⟩ := step.next_eq
    stays_same
  | routerExpires t a =>
    refine ⟨stamped (by intro h; cases h), ?_⟩
    obtain ⟨d, m, step⟩ := LinkStep.routerExpires_iff.mp step
    obtain ⟨_, _, rfl⟩ := step.next_eq
    stays_same
  | dropUnresolvedNa t s =>
    refine ⟨stamped (by intro h; cases h), ?_⟩
    obtain ⟨pre, post, m, step⟩ := LinkStep.dropUnresolvedNa_iff.mp step
    have split := step.owed_split
    obtain rfl := step.next
    refine Stays.frame rfl rfl rfl rfl rfl rfl (fun x hx => ⟨x, ?_, rfl, rfl, rfl⟩) rfl rfl
    rw [split]
    rcases List.mem_append.mp hx with h | h <;> simp [h]
  | expireUnresolvedAnycastNa t s =>
    refine ⟨stamped (by intro h; cases h), ?_⟩
    obtain ⟨pre, post, m, step⟩ := LinkStep.expireUnresolvedAnycastNa_iff.mp step
    have split := step.owed_split
    obtain rfl := step.next
    refine Stays.frame rfl rfl rfl rfl rfl rfl (fun x hx => ⟨x, ?_, rfl, rfl, rfl⟩) rfl rfl
    rw [split]
    rcases List.mem_append.mp hx with h | h <;> simp [h]
  | nsUnsendable t target act =>
    refine ⟨stamped (by intro h; cases h), ?_⟩
    obtain ⟨m, step⟩ := LinkStep.nsUnsendable_iff.mp step
    obtain rfl := step.next
    stays_same
  | nsEnds t a =>
    refine ⟨stamped (by intro h; cases h), ?_⟩
    obtain ⟨m, en, step⟩ := LinkStep.nsEnds_iff.mp step
    obtain rfl := step.next
    exact (stays_setEntry (t := t) (a := a) (e := none) (confirmed := false)
      (fun h => by cases h)).trans (by stays_same)
  | dadEnd t a =>
    refine ⟨stamped (by intro h; cases h), ?_⟩
    obtain ⟨d, n', m, step⟩ := LinkStep.dadEnd_iff.mp step
    have ends := step.ends
    obtain rfl := step.next
    exact (stays_ends distinct ends).trans (by stays_same)
  | nud t a ev _ =>
    refine ⟨stamped (by intro h; cases h), ?_⟩
    obtain ⟨m, step⟩ := LinkStep.nud_iff.mp step
    obtain ⟨_, _, _, rfl⟩ := step.next_applyNud
    exact (stays_applyNud q.nd _ t a ev).trans (by stays_same)
  | resolve t a =>
    refine ⟨stamped (by intro h; cases h), ?_⟩
    obtain ⟨m, step⟩ := LinkStep.resolve_iff.mp step
    obtain rfl := step.next
    have asked : Stays q.nd ((q.nd.setEntry t a (nudStep none (.send (q.nd.routers a).isSome)).1 false).act a
        (nudStep none (.send (q.nd.routers a).isSome)).2) :=
      (stays_setEntry (fun h => absurd (nudStep_ready none _ h) (by simp [Ready]))).trans
        (stays_act _ a _ none)
    exact asked.trans (by stays_same)
  | age t own' reports =>
    refine ⟨stamped (by intro h; cases h), ?_⟩
    obtain ⟨m, step⟩ := LinkStep.age_iff.mp step
    have ages := step.ages
    obtain rfl := step.next
    obtain ⟨rfl, -⟩ := ages
    exact stays_age distinct t _ m
  | ipv6DisabledDrop _ _ | nd _ _ _ _ _ _ _ _ | deviceRefusedSend _ _ _ | deviceRefusedOwn _ _ | bareIpIn _ _
  | deferred _ =>
    cases silent.below_nil
  | send6 _ _ _ _ _ | address4 _ | request _ _ _ _ | confirm _ _ | queryReport _ _
  | queryParameters _ | sendRefused _ _ _ =>
    cases silent.above_nil
  | up _ _ =>
    cases silent.up_nil
  | na _ _ _ _ _ _ _ _ | ns _ _ _ _ _ _ _ _ | dadNs _ _ _ _ _ _ _ | rs _ _ _ _ _ _ | bareIpOut _ =>
    cases silent.down_nil

theorem send6_step_next {c : _root_.Link.Calls.Config} {T : Nat} {q q' : _root_.Link.Calls.State}
    {f : StackBoundary.Frame} {hop : Ip6} {r : Request} {w : _root_.Link.Bytes}
    (step : _root_.Link.Calls.Step c q (.send6 T f hop r w) q') (kind : NsKind q.nd)
    (distinct : OwnNodup q.nd) : Back c T q.nd q'.nd ∧ Stays q.nd q'.nd := by
  refine ⟨step_back step (fun t h => by cases h) (clock_of_time step rfl) kind distinct, ?_⟩
  obtain ⟨m, step⟩ := LinkStep.send6_iff.mp step
  have next := step.next
  dsimp only at next
  by_cases group : isMulticast hop = true
  · simp only [group, ↓reduceIte] at next
    subst next
    split <;> stays_same
  · simp only [group, Bool.false_eq_true, ↓reduceIte] at next
    obtain ⟨en, _, held, -, -, -, rfl⟩ := next
    have sent : ∀ n : _root_.Link.Calls.NdState, n.cache = q.nd.cache → ∀ router,
        Stays n ((n.setEntry T hop (nudStep (some en) (.send router)).1 false).act hop
          (nudStep (some en) (.send router)).2) := fun n same router =>
      (stays_setEntry (fun h => by rw [same, held]; exact nudStep_ready _ _ h)).trans (stays_act _ _ _ _)
    split
    · refine Stays.trans ?_ (sent _ ?_ _)
      · stays_same
      · rfl
    · refine Stays.trans ?_ (sent _ ?_ _)
      · stays_same
      · rfl

/-- Silent events at `T` make nothing overdue the time after. -/
theorem silent_runs_next {c : _root_.Link.Calls.Config} {T : Nat} {q q' : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev}
    (runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (silent : ∀ e ∈ es, LinkLayerState.LinkSilentAt c T e) (slack : 1 ≤ c.timerSlack)
    (kind : NsKind q.nd) (distinct : OwnNodup q.nd) (late : LinkLayerState.Late c q'.nd (T + 1)) :
    LinkLayerState.Late c q.nd (T + 1) := by
  induction runs with
  | nil h => subst h; exact late
  | snoc before step ih =>
    have silent₁ := fun e he => silent e (List.mem_append_left _ he)
    obtain ⟨back, stays⟩ := silent_step_next step
      (silent _ (List.mem_append_right _ (List.mem_singleton_self _)))
      (runs_keep_nsKind before kind) (runs_keep_ownNodup before distinct)
    exact ih silent₁ (overdue_next_back back stays slack late)

end LinkLayerProgress
