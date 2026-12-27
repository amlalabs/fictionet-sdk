import RfcFormLinkCalls

/-! # A deferral not at the time before moves nothing

`NdState.Overdue` at `t` reads the last deferral only through
`NdState.Moved`, which needs one at `t - 1`. With no deferral at `t - 1`,
`Overdue` at `t` and `missedAt` at `t` are the same whatever deferral the
state holds (`overdue_with_deferred`, `missedAt_with_deferred`). This is the
frame of every step whose time is not the one after a deferral. -/

set_option autoImplicit false

namespace Link
namespace Calls

/-- No deferral at `t - 1`: no frame is moved at `t`. -/
def NdState.NoDeferralBefore (n : NdState) (t : Nat) : Prop :=
  n.deferrals (t - 1) = none

/-- With no deferral at `t - 1`, nothing is moved at `t`. -/
theorem NdState.not_moved {n : NdState} {t : Nat} (h : n.NoDeferralBefore t) (due : Nat)
    (src : Bool → Prop) : ¬ n.Moved t due src := by
  rintro ⟨s, hs, -⟩
  rw [h] at hs
  cases hs

/-- A state that never deferred moves nothing. -/
theorem NdState.noDeferralBefore_none {n : NdState} (h : ∀ x, n.deferrals x = none) (t : Nat) :
    n.NoDeferralBefore t :=
  h (t - 1)

/-- With no deferral at `t - 1` before or after, setting the deferral
changes no deadline at `t`. -/
theorem NdState.overdue_with_deferred (c : Config) {n : NdState} {t : Nat}
    (x : Nat → Option Bool) (hn : n.NoDeferralBefore t) (hx : x (t - 1) = none) :
    NdState.Overdue c { n with deferrals := x } t ↔ NdState.Overdue c n t := by
  have h₁ := NdState.not_moved hn
  have h₂ := NdState.not_moved (n := { n with deferrals := x }) hx
  simp only [NdState.Overdue, h₁, h₂, not_false_eq_true, and_true]
  exact Iff.rfl

/-- The same for `missedAt`. -/
theorem missedAt_with_deferred (c : Config) {n : NdState} {t : Nat} {m : Bool}
    (x : Nat → Option Bool) (hn : n.NoDeferralBefore t) (hx : x (t - 1) = none) :
    missedAt c { n with deferrals := x } t m ↔ missedAt c n t m := by
  unfold missedAt
  rw [NdState.overdue_with_deferred c x hn hx]

/-- With no deferral at `t - 1`, `Overdue` at `t` is that of the state
that never deferred. -/
theorem NdState.overdue_of_noDeferralBefore (c : Config) {n : NdState} {t : Nat}
    (hn : n.NoDeferralBefore t) :
    NdState.Overdue c n t ↔ NdState.Overdue c { n with deferrals := fun _ => none } t :=
  (NdState.overdue_with_deferred c (fun _ => none) hn rfl).symm

end Calls
end Link
