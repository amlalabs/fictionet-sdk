import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Own
import LinkLayer.Record.Clause.Station

/-! # When an owed solicitation is due, across a step

`nsDue n a` is the deadline `Overdue`'s third disjunct reads for the
solicitation owed for `a`, without the slack. A step either leaves an owed
solicitation as it was with its deadline no earlier, or its deadline is no
earlier than the clock before the step: a step that owes a new solicitation,
sends one, moves the entry's state or changes RetransTimer stamps the step's
time. -/

open Machines Aeneas.Std
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

/-- The deadline of the solicitation owed for `a` (`Overdue`, without the slack). -/
def nsDue (n : _root_.Link.Calls.NdState) (a : Ip6) : Nat :=
  max (max ((n.nsTimes a).getLast?.getD 0) (n.since a) + n.vars.retransTimer) n.retransChangedAt

/-- Every solicitation owed in `n'` is due no earlier than `t`, or was owed in
`n` and its deadline did not move earlier. -/
def NsFine (t : Nat) (n n' : _root_.Link.Calls.NdState) : Prop :=
  ∀ p ∈ n'.owedNs, t ≤ nsDue n' p.1 ∨ (p ∈ n.owedNs ∧ nsDue n p.1 ≤ nsDue n' p.1)

theorem nsFine_refl (t : Nat) (n : _root_.Link.Calls.NdState) : NsFine t n n :=
  fun _ hp => Or.inr ⟨hp, Nat.le_refl _⟩

theorem NsFine.mono {t t' : Nat} {n n' : _root_.Link.Calls.NdState}
    (h : NsFine t n n') (ht : t' ≤ t) : NsFine t' n n' :=
  fun p hp => (h p hp).imp (fun h => Nat.le_trans ht h) id

theorem NsFine.trans {t : Nat} {n n₁ n₂ : _root_.Link.Calls.NdState}
    (h₁ : NsFine t n n₁) (h₂ : NsFine t n₁ n₂) : NsFine t n n₂ := by
  intro p hp
  rcases h₂ p hp with h | ⟨hp₁, hle⟩
  · exact Or.inl h
  · rcases h₁ p hp₁ with h | ⟨hp₀, hle₀⟩
    · exact Or.inl (Nat.le_trans h hle)
    · exact Or.inr ⟨hp₀, Nat.le_trans hle₀ hle⟩

/-- The frame: a state with the same owed solicitations and the same fields
`nsDue` reads. -/
theorem NsFine.frame {t : Nat} {n n₁ n₂ : _root_.Link.Calls.NdState} (h : NsFine t n n₁)
    (ho : n₂.owedNs = n₁.owedNs) (hs : n₂.since = n₁.since) (hn : n₂.nsTimes = n₁.nsTimes)
    (hv : n₂.vars.retransTimer = n₁.vars.retransTimer)
    (hr : n₂.retransChangedAt = n₁.retransChangedAt) : NsFine t n n₂ := by
  intro p hp
  rw [ho] at hp
  have he : nsDue n₂ p.1 = nsDue n₁ p.1 := by simp only [nsDue, hs, hn, hv, hr]
  rw [he]
  exact h p hp

theorem nsFine_of_eq {t : Nat} {n n' : _root_.Link.Calls.NdState}
    (ho : n'.owedNs = n.owedNs) (hs : n'.since = n.since) (hn : n'.nsTimes = n.nsTimes)
    (hv : n'.vars.retransTimer = n.vars.retransTimer)
    (hr : n'.retransChangedAt = n.retransChangedAt) : NsFine t n n' :=
  (nsFine_refl t n).frame ho hs hn hv hr

/-- Pointwise: an owed solicitation whose entry's timer or RetransTimer anchor
was stamped at `t` or later, or one owed before with what `nsDue` reads unchanged. -/
theorem nsFine_intro {t : Nat} {n n' : _root_.Link.Calls.NdState}
    (h : ∀ p ∈ n'.owedNs, t ≤ n'.since p.1 ∨ t ≤ n'.retransChangedAt ∨
      (p ∈ n.owedNs ∧ n'.since p.1 = n.since p.1 ∧ n'.nsTimes p.1 = n.nsTimes p.1 ∧
        n'.vars.retransTimer = n.vars.retransTimer ∧ n'.retransChangedAt = n.retransChangedAt)) :
    NsFine t n n' := by
  intro p hp
  unfold nsDue
  rcases h p hp with h | h | ⟨h0, h1, h2, h3, h4⟩
  · left; omega
  · left; omega
  · right; refine ⟨h0, ?_⟩; rw [h1, h2, h3, h4]

/-! ## The changes to the Neighbor Discovery state -/

theorem nsFine_setEntry (n : _root_.Link.Calls.NdState) (t : Nat) (a : Ip6) (e : Option Entry)
    (cf : Bool) : NsFine t n (n.setEntry t a e cf) := by
  apply nsFine_intro
  intro p hp
  dsimp only [_root_.Link.Calls.NdState.setEntry] at hp ⊢
  rw [List.mem_filter] at hp
  split
  · exact Or.inl (Nat.le_refl _)
  · exact Or.inr (Or.inr ⟨hp.1, rfl, rfl, rfl, rfl⟩)

theorem setEntry_since_self {n : _root_.Link.Calls.NdState} {t : Nat} {a : Ip6}
    {e : Option Entry} {cf : Bool}
    (h : (n.cache a).map (·.reach) ≠ e.map (·.reach) ∨ cf = true) :
    (n.setEntry t a e cf).since a = t := by
  dsimp only [_root_.Link.Calls.NdState.setEntry]
  rcases h with h | h
  · simp [h]
  · simp [h]

theorem nsFine_act {n : _root_.Link.Calls.NdState} {t : Nat} {a : Ip6} {acts : List Action}
    {cap : Option Nat}
    (h : (∃ x ∈ acts, (x == .multicastNs || x == .unicastNs) = true) → t ≤ n.since a) :
    NsFine t n (n.act a acts cap) := by
  apply nsFine_intro
  intro p hp
  dsimp only [_root_.Link.Calls.NdState.act] at hp ⊢
  rcases List.mem_append.mp hp with hp | hp
  · exact Or.inr (Or.inr ⟨hp, rfl, rfl, rfl, rfl⟩)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    rw [List.mem_filter] at hx
    exact Or.inl (h ⟨x, hx.1, hx.2⟩)

/-- `act` stamping `a`'s timer at `t` (`applyNud` on a retransmit timeout). -/
theorem nsFine_act_stamp (n : _root_.Link.Calls.NdState) (t : Nat) (a : Ip6) (acts : List Action)
    (cap : Option Nat) :
    NsFine t n { n.act a acts cap with
      since := fun x => if x = a then t else (n.act a acts cap).since x } := by
  apply nsFine_intro
  intro p hp
  dsimp only [_root_.Link.Calls.NdState.act] at hp ⊢
  by_cases hpa : p.1 = a
  · left; simp [hpa]
  · rcases List.mem_append.mp hp with hp | hp
    · right; right; refine ⟨hp, ?_, rfl, rfl, rfl⟩; simp [hpa]
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
      exact absurd rfl hpa

theorem nsFine_setTest (n : _root_.Link.Calls.NdState) (t : Nat) (a : Ip6) (d : Dad) :
    NsFine t n (n.setTest a d) :=
  nsFine_of_eq rfl rfl rfl rfl rfl

theorem nsFine_observe (n : _root_.Link.Calls.NdState) (t : Nat) (a : Ip6) (e : Option Entry)
    (d : Bool) : NsFine t n (n.observe t a e d) := by
  unfold _root_.Link.Calls.NdState.observe
  split
  · exact nsFine_refl t n
  · exact (nsFine_setEntry n t a e false).frame rfl rfl rfl rfl rfl

theorem nsFine_ends {c : _root_.Link.Calls.Config} {n n' : _root_.Link.Calls.NdState}
    {a : Ip6} {v : DadVerdict} (t : Nat) (h : n.Ends c a v n') : NsFine t n n' := by
  obtain ⟨own', reports, -, rfl⟩ := h
  intro p hp
  dsimp only at hp
  split at hp
  · simp at hp
  · exact Or.inr ⟨hp, Nat.le_refl _⟩

/-- A step of the Neighbor Cache owes a solicitation only when it moves the
entry or is a retransmit timeout. -/
theorem nudStep_ns {e : Option Entry} {ev : Event}
    (h : ∃ x ∈ (nudStep e ev).2, (x == .multicastNs || x == .unicastNs) = true) :
    e.map (·.reach) ≠ (nudStep e ev).1.map (·.reach) ∨ ∃ k, ev = .retransTimeout k := by
  obtain ⟨x, hx, hns⟩ := h
  rcases e with _ | ⟨r, l, ir⟩ <;> cases ev <;> (try cases r) <;> simp_all [nudStep]

theorem naUpdate_no_ns (router solicited override : Bool) (tl : Option Mac) (e : Option Entry) :
    ¬ ∃ x ∈ (naUpdate router solicited override tl e).2,
      (x == .multicastNs || x == .unicastNs) = true := by
  rintro ⟨x, hx, hns⟩
  have hx' : x = .removeRouter ∨ x = .sendQueued := by
    rcases e with _ | en
    · simp [naUpdate] at hx
    · simp only [naUpdate] at hx
      repeat' split at hx
      all_goals simp_all
  rcases hx' with rfl | rfl <;> simp at hns

theorem nsFine_applyNud (n : _root_.Link.Calls.NdState) (cap : Option Nat) (hold t : Nat)
    (a : Ip6) (ev : Event) : NsFine t n (n.applyNud cap hold t a ev) := by
  have hs := nsFine_setEntry n t a (nudStep (n.cache a) ev).1 false
  have hu : (∀ k, ev ≠ .retransTimeout k) →
      NsFine t n ((n.setEntry t a (nudStep (n.cache a) ev).1 false).act a
        (nudStep (n.cache a) ev).2 cap) := fun hk =>
    hs.trans (nsFine_act fun hns => by
      rcases nudStep_ns hns with hm | ⟨k, hk'⟩
      · exact Nat.le_of_eq (setEntry_since_self (Or.inl hm)).symm
      · exact absurd hk' (hk k))
  cases ev with
  | retransTimeout k =>
    have h := hs.trans (nsFine_act_stamp _ t a (nudStep (n.cache a) (.retransTimeout k)).2 cap)
    unfold _root_.Link.Calls.NdState.applyNud
    dsimp only
    split
    · exact nsFine_refl t n
    · split
      · exact h.frame rfl rfl rfl rfl rfl
      · exact h
  | send _ | upperConfirm | reachableTimeout | delayTimeout | linkFailure =>
    have h := hu (fun k hk => by cases hk)
    unfold _root_.Link.Calls.NdState.applyNud
    dsimp only
    split
    · exact nsFine_refl t n
    · split
      · exact h.frame rfl rfl rfl rfl rfl
      · exact h

theorem nsFine_accepts {c : _root_.Link.Calls.Config} {n n' : _root_.Link.Calls.NdState}
    {t : Nat} {ip : IpFields} {icmp : List UInt8} {body : Body} {os : List Option'} {declined : Bool}
    (h : _root_.Link.Calls.Accepts c n t ip icmp body os n' declined) : NsFine t n n' := by
  cases body with
  | ns target =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    split at h
    · split at h
      · exact h.elim
      · split at h
        · split at h
          · rw [h]; exact nsFine_refl t n
          · exact nsFine_ends t h
        · split at h
          · rw [h]; exact nsFine_setTest n t _ _
          · exact (nsFine_setTest n t _ _).trans (nsFine_ends t h)
    · split at h
      · obtain ⟨-, h⟩ := h
        have hob := nsFine_observe n t ip.src (nsLearn ip.src (_root_.Link.Calls.slla os) (n.cache ip.src)) declined
        split at h
        · split at h
          · rw [h]; exact hob.frame rfl rfl rfl rfl rfl
          · split at h
            · rw [h]; exact hob.frame rfl rfl rfl rfl rfl
            · rw [h]; exact hob
        · rw [h]; exact hob.frame rfl rfl rfl rfl rfl
      · split at h
        · exact h.elim
        · rw [h]; exact nsFine_refl t n
  | na router solicited override target =>
    simp only [_root_.Link.Calls.Accepts] at h
    split at h
    · exact h.elim
    · split at h
      · exact nsFine_ends t h
      · split at h
        · rw [h]; exact nsFine_refl t n
        · rw [h]
          refine ((nsFine_setEntry n t target _ _).frame rfl rfl rfl rfl rfl).trans
            (nsFine_act fun hns => absurd hns (naUpdate_no_ns _ _ _ _ _))
  | ra hop a b lifetime reachable retrans =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    obtain ⟨sample, vars', -, -, -, h⟩ := h
    have hob := nsFine_observe n t ip.src (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined
    have hbase : ∀ n₂ : _root_.Link.Calls.NdState,
        n₂.owedNs = (n.observe t ip.src (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined).owedNs →
        n₂.since = (n.observe t ip.src (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined).since →
        n₂.nsTimes = (n.observe t ip.src (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined).nsTimes →
        n₂.vars = vars' →
        n₂.retransChangedAt = (if vars'.retransTimer ≠ n.vars.retransTimer then t
          else n.retransChangedAt) → NsFine t n n₂ := by
      intro n₂ ho hs hn hv hr
      refine hob.trans (nsFine_intro fun p hp => ?_)
      rw [ho] at hp
      by_cases hrt : vars'.retransTimer ≠ n.vars.retransTimer
      · right; left; rw [hr]; simp [hrt]
      · right; right
        refine ⟨hp, by rw [hs], by rw [hn], ?_, ?_⟩
        · rw [hv, _root_.Link.Calls.NdState.observe_vars]; exact Classical.not_not.mp hrt
        · rw [hr, _root_.Link.Calls.NdState.observe_retransChangedAt]; simp [hrt]
    rcases h with ⟨-, -, -, h⟩ | ⟨-, h⟩ <;> (rw [h]; exact hbase _ rfl rfl rfl rfl rfl)
  | redirect target destination =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    obtain ⟨-, h⟩ := h
    rw [h]
    exact (nsFine_observe n t target _ declined).frame rfl rfl rfl rfl rfl
  | rs =>
    simp only [_root_.Link.Calls.Accepts] at h
    split at h
    · exact h.elim
    · rw [h]; exact nsFine_refl t n

/-! ## Steps -/

theorem station_clock_le {sc : _root_.Link.Station.Config}
    {arp arp' : _root_.Link.Station.State} {se : _root_.Link.Station.Ev}
    (hs : _root_.Link.Station.Step sc arp se arp') : arp.clock ≤ arp'.clock := by
  cases se with
  | bad _ _ => obtain ⟨-, rfl⟩ := hs; exact Nat.le_refl _
  | ip _ _ _ => obtain ⟨-, -, -, rfl⟩ := hs; exact Nat.le_refl _
  | arpBad _ _ _ => obtain ⟨-, -, -, rfl⟩ := hs; exact Nat.le_refl _
  | arpIgnored _ _ => obtain ⟨-, -, -, rfl⟩ := hs; exact Nat.le_refl _
  | arp _ _ t _ _ =>
    replace hs := LinkStationStep.arp_iff.mp hs
    have hle := hs.clock_le
    obtain rfl := hs.next
    exact hle
  | reply _ _ =>
    replace hs := LinkStationStep.reply_iff.mp hs
    obtain ⟨_, _, hs⟩ := hs
    obtain rfl := hs.next
    exact Nat.le_refl _
  | send _ _ => obtain ⟨-, rfl⟩ := hs; exact Nat.le_refl _
  | request t _ _ _ _ =>
    replace hs := LinkStationStep.request_iff.mp hs
    have hle := hs.clock_le
    obtain rfl := hs.next
    exact hle
  | flush t _ _ =>
    obtain ⟨hle, -, -, rfl⟩ := hs
    exact hle
  | taken => subst hs; exact Nat.le_refl _
  | forget _ _ => obtain ⟨-, -, rfl⟩ := hs; exact Nat.le_refl _

/-- Closes a step whose next state keeps the clock and every field `nsDue`
and `NsFine` read. -/
macro "ns_same" : tactic => `(tactic| exact ⟨Nat.le_refl _, nsFine_of_eq rfl rfl rfl rfl rfl⟩)

/-- Closes a timed step at `t` whose next state keeps every field `nsDue` and
`NsFine` read. -/
macro "ns_timed" hle:term : tactic =>
  `(tactic| exact ⟨$hle, (nsFine_of_eq rfl rfl rfl rfl rfl).mono $hle⟩)

theorem step_nsFine {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q') (hne : ∀ t, e ≠ .deferred t) :
    q.arp.clock ≤ q'.arp.clock ∧ NsFine q.arp.clock q.nd q'.nd := by
  cases e with
  | station se =>
    replace hstep := LinkStep.station_iff.mp hstep
    obtain ⟨arp', m, hstep⟩ := hstep
    have hst := hstep.station
    obtain rfl := hstep.next
    exact ⟨station_clock_le hst, nsFine_of_eq rfl rfl rfl rfl rfl⟩
  | ipv6DisabledDrop _ _ =>
    replace hstep := LinkStep.ipv6DisabledDrop_iff.mp hstep
    obtain rfl := hstep.next
    ns_same
  | deferred t =>
    exact absurd rfl (hne t)
  | tick t =>
    obtain ⟨hle, m, -, rfl⟩ := hstep
    ns_timed hle
  | arpResolutionFailed _ =>
    replace hstep := LinkStep.arpResolutionFailed_iff.mp hstep
    obtain rfl := hstep.next
    ns_same
  | nd _ _ t _ _ out _ _ =>
    replace hstep := LinkStep.nd_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hle := hstep.clock_le
    have hrest := hstep.outcome
    cases out with
    | discard =>
      obtain rfl := hstep.discard_next
      ns_timed hle
    | accept body os =>
      obtain ⟨n', hacc, -, rfl⟩ := hrest
      exact ⟨hle, ((nsFine_accepts hacc).frame rfl rfl rfl rfl rfl).mono hle⟩
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.na_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    have hle := hstep.clock_le
    obtain rfl := hstep.next
    ns_timed hle
  | dropUnresolvedNa t _ =>
    replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    have hle := hstep.clock_le
    obtain rfl := hstep.next
    ns_timed hle
  | expireUnresolvedAnycastNa t _ =>
    replace hstep := LinkStep.expireUnresolvedAnycastNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    have hle := hstep.clock_le
    obtain rfl := hstep.next
    ns_timed hle
  | ns t target act _ _ _ _ _ =>
    replace hstep := LinkStep.ns_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hle := hstep.clock_le
    obtain rfl := hstep.next
    refine ⟨hle, NsFine.mono (nsFine_intro fun p hp => ?_) hle⟩
    dsimp only at hp ⊢
    by_cases hpt : p.1 = target
    · left; simp [hpt]
    · right; right
      exact ⟨List.mem_of_mem_erase hp, by simp [hpt], by simp [hpt], rfl, rfl⟩
  | nsUnsendable t target act =>
    replace hstep := LinkStep.nsUnsendable_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hle := hstep.clock_le
    obtain rfl := hstep.next
    refine ⟨hle, NsFine.mono (nsFine_intro fun p hp => ?_) hle⟩
    dsimp only at hp ⊢
    by_cases hpt : p.1 = target
    · left; simp [hpt]
    · right; right
      exact ⟨List.mem_of_mem_erase hp, by simp [hpt], rfl, rfl, rfl⟩
  | dadNs t _ _ _ _ _ _ =>
    replace hstep := LinkStep.dadNs_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    have hle := hstep.clock_le
    obtain rfl := hstep.next
    ns_timed hle
  | dadEnd t _ =>
    replace hstep := LinkStep.dadEnd_iff.mp hstep
    obtain ⟨d, n', m, hstep⟩ := hstep
    have hle := hstep.clock_le
    have hends := hstep.ends
    obtain rfl := hstep.next
    exact ⟨hle, ((nsFine_ends t hends).frame rfl rfl rfl rfl rfl).mono hle⟩
  | rs t _ _ _ _ _ =>
    replace hstep := LinkStep.rs_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hle := hstep.clock_le
    obtain rfl := hstep.next
    ns_timed hle
  | nud t a ev =>
    replace hstep := LinkStep.nud_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hle := hstep.clock_le
    obtain rfl := hstep.next
    exact ⟨hle, ((nsFine_applyNud _ _ _ t a ev).frame rfl rfl rfl rfl rfl).mono hle⟩
  | resolve t a =>
    replace hstep := LinkStep.resolve_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hle := hstep.clock_le
    have hnone := hstep.uncached
    obtain rfl := hstep.next
    have hmv : (q.nd.cache a).map (·.reach) ≠
        (nudStep none (.send (q.nd.routers a).isSome)).1.map (·.reach) := by
      rw [hnone]; simp [nudStep]
    have h : NsFine t q.nd ((q.nd.setEntry t a (nudStep none (.send (q.nd.routers a).isSome)).1
        false).act a (nudStep none (.send (q.nd.routers a).isSome)).2) :=
      (nsFine_setEntry _ t a _ false).trans
        (nsFine_act fun _ => Nat.le_of_eq (setEntry_since_self (Or.inl hmv)).symm)
    exact ⟨hle, (h.frame rfl rfl rfl rfl rfl).mono hle⟩
  | send6 t f hop r w =>
    replace hstep := LinkStep.send6_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hle := hstep.clock_le
    have hrest := hstep.next
    dsimp only at hrest
    by_cases hmc : isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest
      subst hrest
      split
      · ns_timed hle
      · ns_timed hle
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨en, m', -, -, -, -, rfl⟩ := hrest
      have hno : ∀ r', (nudStep (some en) (.send r')).2 = [] := by
        intro r'; simp only [nudStep]; split <;> rfl
      split
      · refine ⟨hle, NsFine.mono ((nsFine_of_eq rfl rfl rfl rfl rfl).trans
          ((nsFine_setEntry _ t hop _ false).trans (nsFine_act fun ⟨x, hx, _⟩ => ?_))) hle⟩
        rw [hno] at hx; cases hx
      · refine ⟨hle, NsFine.mono ((nsFine_of_eq rfl rfl rfl rfl rfl).trans
          ((nsFine_setEntry _ t hop _ false).trans (nsFine_act fun ⟨x, hx, _⟩ => ?_))) hle⟩
        rw [hno] at hx; cases hx
  | collect t _ =>
    replace hstep := LinkStep.collect_iff.mp hstep
    obtain ⟨en, m, hstep⟩ := hstep
    have hle := hstep.clock_le
    obtain rfl := hstep.next
    exact ⟨hle, ((nsFine_setEntry _ t _ _ false).frame rfl rfl rfl rfl rfl).mono hle⟩
  | evict t cl a =>
    replace hstep := LinkStep.evict_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hle := hstep.clock_le
    have hb := hstep.body
    cases cl with
    | peer =>
      obtain ⟨_, _, _, _, _, rfl⟩ := hb
      exact ⟨hle, ((nsFine_setEntry q.nd t a none false).frame rfl rfl rfl rfl rfl).mono hle⟩
    | send =>
      rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
        exact ⟨hle, ((nsFine_setEntry q.nd t a none false).frame rfl rfl rfl rfl rfl).mono hle⟩
    | router =>
      rcases hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact ⟨hle, ((nsFine_setEntry q.nd t a none false).frame rfl rfl rfl rfl rfl).mono hle⟩
      · exact ⟨hle, ((nsFine_setEntry q.nd t a none false).frame rfl rfl rfl rfl rfl).mono hle⟩
      · ns_timed hle
  | retargetNa _ _ =>
    replace hstep := LinkStep.retargetNa_iff.mp hstep
    obtain ⟨_, _, hstep⟩ := hstep
    obtain rfl := hstep.next
    ns_same
  | collectDest _ =>
    subst hstep
    ns_same
  | collectRouter t _ =>
    replace hstep := LinkStep.collectRouter_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hle := hstep.clock_le
    obtain rfl := hstep.next
    ns_timed hle
  | routerExpires t _ =>
    replace hstep := LinkStep.routerExpires_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    have hle := hstep.clock_le
    obtain rfl := hstep.next
    ns_timed hle
  | age t _ _ =>
    replace hstep := LinkStep.age_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hle := hstep.clock_le
    obtain rfl := hstep.next
    ns_timed hle
  | address4 rq =>
    cases rq with
    | install _ =>
      subst hstep
      split
      · ns_same
      · ns_same
    | withdraw _ =>
      subst hstep
      ns_same
  | request t _ _ _ =>
    obtain ⟨hle, m, -, hdisj⟩ := hstep
    rcases hdisj with ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, -, rfl⟩
    · ns_timed hle
    · ns_timed hle
  | confirm t cf =>
    obtain ⟨hle, m, -, hrest⟩ := hstep
    rcases hrest with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
    · have hno : (nudStep (q.nd.cache a) (Confirm.event cf)).2 = [] := by
        simp only [Confirm.event]
        rcases q.nd.cache a with _ | en
        · rfl
        · simp only [nudStep]; split <;> rfl
      have h : NsFine t q.nd ((q.nd.setObservedEntry t a (nudStep (q.nd.cache a) (Confirm.event cf)).1
          ((nudStep (q.nd.cache a) (Confirm.event cf)).1.any (·.reach == .reachable))).act a
          (nudStep (q.nd.cache a) (Confirm.event cf)).2) :=
        ((nsFine_setEntry _ t a _ _).frame rfl rfl rfl rfl rfl).trans
          (nsFine_act fun ⟨x, hx, _⟩ => by rw [hno] at hx; cases hx)
      exact ⟨hle, (h.frame rfl rfl rfl rfl rfl).mono hle⟩
    · ns_timed hle
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ =>
    obtain ⟨-, rfl⟩ := hstep
    ns_same
  | deviceRefusedSend _ _ _ =>
    subst hstep
    ns_same
  | deviceRefusedOwn _ dropped =>
    change _root_.Link.Calls.StepOwn c q dropped q' at hstep
    cases dropped with
    | dadNs t a =>
      replace hstep := LinkStepOwn.dadNs_iff.mp hstep
      obtain ⟨d, m, hstep⟩ := hstep
      have hle := hstep.clock_le
      obtain rfl := hstep.next
      ns_timed hle
    | keep => subst hstep; ns_same
    | reply _ _ | request _ _ _ _ _ | na _ _ _ _ _ _ _ _
    | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at hstep
      exact step_nsFine hstep (fun t h => by cases h)
  | up _ =>
    obtain ⟨pre, post, -, rfl⟩ := hstep
    ns_same
  | bareIpIn _ _ | bareIpOut _ =>
    obtain ⟨-, rfl, -⟩ := hstep
    ns_same
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

theorem step_nsDue {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q') (hne : ∀ t, e ≠ .deferred t) :
    ∀ p ∈ q'.nd.owedNs, q.arp.clock ≤ nsDue q'.nd p.1 ∨
      (p ∈ q.nd.owedNs ∧ nsDue q.nd p.1 ≤ nsDue q'.nd p.1) :=
  (step_nsFine hstep hne).2

theorem runs_nsFine {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hruns : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hne : ∀ e ∈ es, ∀ t, e ≠ .deferred t) :
    q.arp.clock ≤ q'.arp.clock ∧ NsFine q.arp.clock q.nd q'.nd := by
  induction hruns with
  | nil h => subst h; exact ⟨Nat.le_refl _, nsFine_refl _ _⟩
  | snoc _ hstep ih =>
    obtain ⟨hc, hf⟩ := ih (fun e he => hne e (List.mem_append_left _ he))
    obtain ⟨hc', hf'⟩ :=
      step_nsFine hstep (hne _ (List.mem_append_right _ (List.mem_singleton_self _)))
    exact ⟨Nat.le_trans hc hc', hf.trans (hf'.mono hc)⟩

theorem runs_nsDue {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hruns : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hne : ∀ e ∈ es, ∀ t, e ≠ .deferred t) :
    ∀ p ∈ q'.nd.owedNs, q.arp.clock ≤ nsDue q'.nd p.1 ∨
      (p ∈ q.nd.owedNs ∧ nsDue q.nd p.1 ≤ nsDue q'.nd p.1) :=
  (runs_nsFine hruns hne).2

end LinkLayerProgress
