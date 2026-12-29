import LinkLayer.Inv.State.Invariant

/-! # A "later" at the link's time leaves nothing overdue then

The RFC state's `deferred t` step records whether a deadline was missed at
`t` (`missedAt`), so after a "later" at the link's time, with no deadline
missed, nothing is overdue at that time (`Quiet`). The RFC state records no
deferral past the link's time (`StateInv.deferrals_rel`), so a state that is
overdue at a time no earlier than the link's stays overdue from then on
unless `Quiet` rules it out (`no_deferral_of_quiet`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

variable {lm : _root_.Link.Calls.LinkMemory}

/-- With a "later" recorded at the link's time and no deadline missed,
nothing is overdue at the link's time. -/
def Quiet (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) : Prop :=
  (q.nd.deferrals s.now.val).isSome → q.nd.missedDeadline = false →
    ¬ q.nd.Overdue c s.now.val

/-- A deferral the RFC state records at or after the link's time is at the
link's time. -/
theorem StateInv.deferral_at_now {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {x : Nat} (hx : s.now.val ≤ x)
    (h : (q.nd.deferrals x).isSome) : x = s.now.val := by
  refine Nat.le_antisymm ?_ hx
  cases known : LinkEffect.whenAt s.last_deferral x || LinkEffect.whenAt s.prior_deferral x with
  | false => exact (inv.deferred_now_fresh.2 x (by omega) h known).1
  | true =>
    rcases Bool.or_eq_true _ _ ▸ known with last | prior
    · cases at_ : s.last_deferral with
      | Never => simp [at_, LinkEffect.whenAt] at last
      | At u =>
        simp only [at_, LinkEffect.whenAt, decide_eq_true_eq] at last
        exact last ▸ inv.last_deferral_le u at_
    · cases at_ : s.prior_deferral with
      | Never => simp [at_, LinkEffect.whenAt] at prior
      | At u =>
        simp only [at_, LinkEffect.whenAt, decide_eq_true_eq] at prior
        obtain ⟨v, last, lt⟩ := inv.prior_deferral_lt u at_
        have := inv.last_deferral_le v last
        omega

/-- The RFC state records no deferral past the link's time. -/
theorem StateInv.no_deferral_after {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {t : Nat} (ht : s.now.val < t) :
    ∀ x, t ≤ x → q.nd.deferrals x = none := by
  intro x hx
  cases hd : q.nd.deferrals x with
  | none => rfl
  | some b =>
    have := inv.deferral_at_now (x := x) (by omega) (by rw [hd]; rfl)
    omega

/-- Overdue at a time no earlier than the link's, with no deadline missed:
the RFC state records no deferral from then on. -/
theorem no_deferral_of_quiet {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (quiet : Quiet c s q)
    (hnm : q.nd.missedDeadline = false) {t : Nat} (ht : s.now.val ≤ t)
    (hod : q.nd.Overdue c t) : ∀ x, t ≤ x → q.nd.deferrals x = none := by
  intro x hx
  cases hd : q.nd.deferrals x with
  | none => rfl
  | some b =>
    exfalso
    have hsome : (q.nd.deferrals x).isSome := by rw [hd]; rfl
    have hxn := inv.deferral_at_now (by omega) hsome
    have htn : t = s.now.val := by omega
    subst hxn
    rw [htn] at hod
    exact quiet hsome hnm hod

/-- With no deadline missed and a deferral at the link's time, the RFC state
owes no advertisement the link dropped (`StateInv.owed_nd_rel`). -/
theorem StateInv.no_dropped_of_deferral {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hsome : (q.nd.deferrals s.now.val).isSome) (hnm : q.nd.missedDeadline = false) :
    ∃ live, q.nd.owedNa.Perm live ∧
      List.Forall₂ (NdNaRel c q s.address)
        (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live := by
  obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
  cases dropped with
  | nil => exact ⟨live, by simpa using hperm, hlive⟩
  | cons x rest =>
    exfalso
    rcases hdrop x List.mem_cons_self with ⟨-, hm | ⟨-, -, hnone⟩⟩
    · rw [hnm] at hm; cases hm
    · rw [hnone s.now.val (by omega)] at hsome; cases hsome

/-- The initial state records no deferral. -/
theorem quiet_of_no_deferral {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (h : q.nd.deferrals s.now.val = none) : Quiet c s q := by
  intro hsome
  rw [h] at hsome
  cases hsome

/-- With a "later" recorded at the link's time, nothing is overdue the time
after: every frame due by then is moved there, and every other timer was
settled by the `prepare` that offered the deferred frame. -/
def QuietNext (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) : Prop :=
  (q.nd.deferrals s.now.val).isSome → ¬ q.nd.Overdue c (s.now.val + 1)

theorem quietNext_of_no_deferral {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (h : q.nd.deferrals s.now.val = none) : QuietNext c s q := by
  intro hsome
  rw [h] at hsome
  cases hsome

end LinkLayerState
