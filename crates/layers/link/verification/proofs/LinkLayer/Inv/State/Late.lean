import RfcFormLinkCalls.Events

/-! # `NdState.Overdue` without the wait for an address test

While an own address is under test and none is assigned, an owed solicitation is
never overdue (`NdState.AwaitsTest`). The test may end inside a call, so a call
keeps more: nothing is late, a waiting solicitation included (`Late`). At its
start a call puts the time of every waiting solicitation to its clock
(`Ev.nsUnsendable`), and what was not overdue is not late from there on. -/

open _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerState

/-- `NdState.Overdue`, a solicitation that waits for an address test included. -/
def Late (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState) (t : Nat) : Prop :=
  n.ipv6Disabled = false ∧ (
    (∃ a d, n.test a = some d ∧
      ((d.sent < c.transmits ∧
        max (max (match (n.dadTimes a).getLast? with
          | none => n.started a
          | some prev => prev + n.vars.retransTimer) (n.dadRetryAt a)) n.retransChangedAt +
          c.timerSlack < t ∧
        ¬ n.Moved t (max (max (match (n.dadTimes a).getLast? with
          | none => n.started a
          | some prev => prev + n.vars.retransTimer) (n.dadRetryAt a)) n.retransChangedAt +
          c.timerSlack) (fun _ => True)) ∨
       (d.sent = c.transmits ∧
        max ((n.dadTimes a).getLast?.getD 0 + n.vars.retransTimer) n.retransChangedAt + c.timerSlack < t))) ∨
    (∃ a en, n.cache a = some en ∧
      ((en.reach = .delay ∧ n.since a + delayFirstProbeTime + c.timerSlack < t) ∨
       ((en.reach = .incomplete ∨ en.reach = .probe) ∧
        (a, .multicastNs) ∉ n.owedNs ∧ (a, .unicastNs) ∉ n.owedNs ∧
        max (n.since a + n.vars.retransTimer) n.retransChangedAt + c.timerSlack < t))) ∨
    (∃ a act, (a, act) ∈ n.owedNs ∧
      ((max (max ((n.nsTimes a).getLast?.getD 0) (n.since a) + n.vars.retransTimer) n.retransChangedAt +
          c.timerSlack < t ∧
        ¬ n.Moved t (max (max ((n.nsTimes a).getLast?.getD 0) (n.since a) + n.vars.retransTimer)
          n.retransChangedAt + c.timerSlack) (· = true)) ∨
       (max (max (n.unsendableBase a + maxMulticastSolicit * n.vars.retransTimer)
          ((n.nsTimes a).getLast?.getD 0 + n.vars.retransTimer)) n.retransChangedAt + c.timerSlack < t ∧
        ¬ n.Moved t (max (max (n.unsendableBase a + maxMulticastSolicit * n.vars.retransTimer)
          ((n.nsTimes a).getLast?.getD 0 + n.vars.retransTimer)) n.retransChangedAt + c.timerSlack)
          (· = true)))) ∨
    (∃ s ∈ n.owedNa, (n.own.any fun o => o.address == s.target && o.anycast) = true ∧
      (isUnspecified s.ip.src = true ∨ (n.cache s.ip.src).any (·.reach != .incomplete) = true) ∧
      s.received + maxAnycastDelayTime < t ∧
      ¬ n.Moved t (s.received + maxAnycastDelayTime) (fun _ => True)) ∨
    (∃ a d, n.routers a = some d ∧ d + c.timerSlack < t))

/-- What is overdue is late. -/
theorem Late.of_overdue {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState} {t : Nat}
    (over : n.Overdue c t) : Late c n t :=
  ⟨over.1, over.2.imp_right (Or.imp_right (Or.imp_left fun ⟨a, act, owed, h⟩ =>
    ⟨a, act, owed, h.imp_left (·.2)⟩))⟩

/-- A state that awaits no test has nothing late that is not overdue. -/
theorem Late.overdue {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState} {t : Nat}
    (late : Late c n t) (sends : ¬ n.AwaitsTest) : n.Overdue c t :=
  ⟨late.1, late.2.imp_right (Or.imp_right (Or.imp_left fun ⟨a, act, owed, h⟩ =>
    ⟨a, act, owed, h.imp_left (⟨sends, ·⟩)⟩))⟩

/-- Where nothing is late, an event marks no missed deadline. -/
theorem missedAt_of_not_late {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState} {t : Nat}
    (missed : n.missedDeadline = false) (none_ : ¬ Late c n t) : _root_.Link.Calls.missedAt c n t false := by
  have settled : ¬ n.Overdue c t := fun over => none_ (.of_overdue over)
  simp [_root_.Link.Calls.missedAt, missed, settled]

/-- An entry that goes makes nothing late. -/
theorem overdue_after_collect {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {a : _root_.Link.Nd.Ip6} {m : Bool}
    (h : Late c ({ n.setEntry t a none false with missedDeadline := m } : _root_.Link.Calls.NdState) t) :
    Late c n t := by
  rcases h with ⟨hen, h1 | ⟨x, ex, hcx, hbody⟩ | ⟨x, act, hmem, hto⟩ | ⟨s0, hs0, hanyc, hres, hexp⟩ | h5⟩
  · exact ⟨hen, Or.inl h1⟩
  · by_cases hxa : x = a
    · subst hxa; simp [_root_.Link.Calls.NdState.setEntry] at hcx
    · simp only [_root_.Link.Calls.NdState.setEntry, hxa, ↓reduceIte, false_and] at hcx hbody
      refine ⟨hen, Or.inr (Or.inl ⟨x, ex, hcx, ?_⟩)⟩
      rcases hbody with hdel | ⟨hreach, hnm, hnu, hto⟩
      · exact Or.inl hdel
      · right
        refine ⟨hreach, ?_, ?_, hto⟩
        · intro hm; apply hnm
          rw [List.mem_filter]; exact ⟨hm, by simp [hxa]⟩
        · intro hu; apply hnu
          rw [List.mem_filter]; exact ⟨hu, by simp [hxa]⟩
  · simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at hmem hto
    have hne : x ≠ a := by
      intro hxa; subst hxa
      simp at hmem
    simp only [_root_.Link.Calls.NdState.unsendableBase, hne, false_and, ↓reduceIte] at hto
    exact ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act, hmem.1, hto⟩))⟩
  · refine ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ⟨s0, hs0, hanyc, ?_, hexp⟩)))⟩
    rcases hres with hunsp | hca
    · exact Or.inl hunsp
    · right
      by_cases hxa : s0.ip.src = a
      · simp [_root_.Link.Calls.NdState.setEntry, hxa] at hca
      · simpa [_root_.Link.Calls.NdState.setEntry, hxa] using hca
  · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩

/-- A timer put to the clock makes nothing late. -/
theorem late_after_refresh_since {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {a : Ip6} {m : Bool}
    (h : Late c ({ n with
        since := fun x => if x = a then t else n.since x
        missedDeadline := m } : _root_.Link.Calls.NdState) t) :
    Late c n t := by
  rcases h with ⟨enabled, dad | ⟨x, entry, cached, due⟩ | ⟨x, act, member, due⟩ | anycast | router⟩
  · exact ⟨enabled, .inl dad⟩
  · by_cases same : x = a
    · subst x
      rcases due with ⟨_, late⟩ | ⟨_, _, _, late⟩ <;> simp at late <;> omega
    · simp only [same, ↓reduceIte] at due
      exact ⟨enabled, .inr (.inl ⟨x, entry, cached, due⟩)⟩
  · rcases due with due | due
    · by_cases same : x = a
      · subst x; simp at due; omega
      · simp only [same, ↓reduceIte] at due
        exact ⟨enabled, .inr (.inr (.inl ⟨x, act, member, .inl due⟩))⟩
    · exact ⟨enabled, .inr (.inr (.inl ⟨x, act, member, .inr due⟩))⟩
  · exact ⟨enabled, .inr (.inr (.inr (.inl anycast)))⟩
  · exact ⟨enabled, .inr (.inr (.inr (.inr router)))⟩

/-- Routers that go make nothing late. -/
theorem late_after_routers_sub {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState} {t : Nat}
    {routers : Ip6 → Option Nat} {dest : DestinationCache} (sub : ∀ a d, routers a = some d → n.routers a = some d)
    (late : Late c { n with routers := routers, dest := dest } t) : Late c n t :=
  ⟨late.1, late.2.imp_right (Or.imp_right (Or.imp_right (Or.imp_right fun ⟨a, d, listed, over⟩ => ⟨a, d, sub a d listed, over⟩)))⟩

end LinkLayerState
