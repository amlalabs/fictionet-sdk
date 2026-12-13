import RfcFormLinkCalls

/-! # The default router handed up: what `tell` and `RoutersChanged` change

`NdState.tell` and `NdState.RoutersChanged` change only what is owed to IP
(`owedUp`) and the router IP was told of (`routerTold`); every other field
of the state stays. A default router always exists (`exists_defaultRouter`),
so a change of the Default Router List always has a result. -/

set_option autoImplicit false

open Machines

namespace Link
namespace Calls

open Link.Nd Link.Nd.Host

/-- `tell` changes only `owedUp` and `routerTold`. -/
theorem NdState.tell_eq (n : NdState) (cap : Option Nat) (d : Option Ip6) :
    ∃ o r, n.tell cap d = { n with owedUp := o, routerTold := r } := by
  unfold NdState.tell
  split
  · exact ⟨n.owedUp, n.routerTold, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- A state that is `n` or `n` told of a router differs from `n` only in
`owedUp` and `routerTold`. -/
theorem NdState.eq_of_tellIf {n n' : NdState} {p : Prop} [Decidable p] {cap : Option Nat}
    {d : Option Ip6} (h : n' = if p then n.tell cap d else n) :
    ∃ o r, n' = { n with owedUp := o, routerTold := r } := by
  subst h
  split
  · exact n.tell_eq cap d
  · exact ⟨n.owedUp, n.routerTold, rfl⟩

/-- The same, with the condition read the other way round. -/
theorem NdState.eq_of_tellUnless {n n' : NdState} {p : Prop} [Decidable p] {cap : Option Nat}
    {d : Option Ip6} (h : n' = if p then n else n.tell cap d) :
    ∃ o r, n' = { n with owedUp := o, routerTold := r } := by
  subst h
  split
  · exact ⟨n.owedUp, n.routerTold, rfl⟩
  · exact n.tell_eq cap d

/-- `RoutersChanged` changes only `owedUp` and `routerTold`. -/
theorem NdState.RoutersChanged.eq {n n' : NdState} {cap : Option Nat} {d : Option Ip6}
    (h : n.RoutersChanged cap d n') : ∃ o r, n' = { n with owedUp := o, routerTold := r } := by
  obtain ⟨-, rfl⟩ := h
  split
  · exact ⟨n.owedUp, n.routerTold, rfl⟩
  · exact n.tell_eq cap d

/-- A change of the Default Router List only adds to what is owed to IP. -/
theorem NdState.RoutersChanged.owedUp_length_le {n n' : NdState} {cap : Option Nat} {d : Option Ip6}
    (h : n.RoutersChanged cap d n') : n.owedUp.length ≤ n'.owedUp.length := by
  obtain ⟨-, rfl⟩ := h
  split
  · exact Nat.le_refl _
  · unfold NdState.tell
    split
    · exact Nat.le_refl _
    · simp

/-- Telling IP of a router adds at most one notice. -/
theorem NdState.tellUnless_owedUp_length (n : NdState) (cap : Option Nat) (d : Option Ip6) :
    (if d = n.routerTold then n else n.tell cap d).owedUp.length ≤ n.owedUp.length + 1 := by
  split
  · exact Nat.le_succ _
  · unfold NdState.tell
    split
    · exact Nat.le_succ _
    · simp

/-- A state that is `n` after a change of the Default Router List, or `n`
itself, differs from `n` only in `owedUp` and `routerTold`. -/
theorem NdState.eq_of_ifRoutersChanged {n n' : NdState} {p : Prop} [Decidable p] {cap : Option Nat}
    {d : Option Ip6} (h : if p then n.RoutersChanged cap d n' else n' = n) :
    ∃ o r, n' = { n with owedUp := o, routerTold := r } := by
  split at h
  · exact h.eq
  · exact ⟨n.owedUp, n.routerTold, h⟩

/-! Every field but `owedUp` and `routerTold` reads the same after `tell`. -/

@[simp] theorem NdState.tell_routers (n : NdState) (cap : Option Nat) (d : Option Ip6) :
    (n.tell cap d).routers = n.routers := by
  obtain ⟨o, r, h⟩ := n.tell_eq cap d
  rw [h]

@[simp] theorem NdState.tellIf_routers (n : NdState) (p : Prop) [Decidable p] (cap : Option Nat)
    (d : Option Ip6) : (if p then n.tell cap d else n).routers = n.routers := by
  split <;> simp

@[simp] theorem NdState.tell_dest (n : NdState) (cap : Option Nat) (d : Option Ip6) :
    (n.tell cap d).dest = n.dest := by
  obtain ⟨o, r, h⟩ := n.tell_eq cap d
  rw [h]

@[simp] theorem NdState.tellIf_dest (n : NdState) (p : Prop) [Decidable p] (cap : Option Nat)
    (d : Option Ip6) : (if p then n.tell cap d else n).dest = n.dest := by
  split <;> simp

@[simp] theorem NdState.tell_cache (n : NdState) (cap : Option Nat) (d : Option Ip6) :
    (n.tell cap d).cache = n.cache := by
  obtain ⟨o, r, h⟩ := n.tell_eq cap d
  rw [h]

@[simp] theorem NdState.tellIf_cache (n : NdState) (p : Prop) [Decidable p] (cap : Option Nat)
    (d : Option Ip6) : (if p then n.tell cap d else n).cache = n.cache := by
  split <;> simp

@[simp] theorem NdState.tell_vars (n : NdState) (cap : Option Nat) (d : Option Ip6) :
    (n.tell cap d).vars = n.vars := by
  obtain ⟨o, r, h⟩ := n.tell_eq cap d
  rw [h]

@[simp] theorem NdState.tellIf_vars (n : NdState) (p : Prop) [Decidable p] (cap : Option Nat)
    (d : Option Ip6) : (if p then n.tell cap d else n).vars = n.vars := by
  split <;> simp

@[simp] theorem NdState.tell_ras (n : NdState) (cap : Option Nat) (d : Option Ip6) :
    (n.tell cap d).ras = n.ras := by
  obtain ⟨o, r, h⟩ := n.tell_eq cap d
  rw [h]

@[simp] theorem NdState.tellIf_ras (n : NdState) (p : Prop) [Decidable p] (cap : Option Nat)
    (d : Option Ip6) : (if p then n.tell cap d else n).ras = n.ras := by
  split <;> simp

@[simp] theorem NdState.tell_own (n : NdState) (cap : Option Nat) (d : Option Ip6) :
    (n.tell cap d).own = n.own := by
  obtain ⟨o, r, h⟩ := n.tell_eq cap d
  rw [h]

@[simp] theorem NdState.tellIf_own (n : NdState) (p : Prop) [Decidable p] (cap : Option Nat)
    (d : Option Ip6) : (if p then n.tell cap d else n).own = n.own := by
  split <;> simp

@[simp] theorem NdState.tell_missedDeadline (n : NdState) (cap : Option Nat) (d : Option Ip6) :
    (n.tell cap d).missedDeadline = n.missedDeadline := by
  obtain ⟨o, r, h⟩ := n.tell_eq cap d
  rw [h]

@[simp] theorem NdState.tellIf_missedDeadline (n : NdState) (p : Prop) [Decidable p] (cap : Option Nat)
    (d : Option Ip6) : (if p then n.tell cap d else n).missedDeadline = n.missedDeadline := by
  split <;> simp

/-- Every state has a default router (RFC 4861 section 6.3.6): one whose
entry is not INCOMPLETE when there is one, else any listed router, else
none. -/
theorem NdState.exists_defaultRouter (n : NdState) : ∃ d, n.DefaultRouter d := by
  classical
  by_cases hr : ∃ x en, (n.routers x).isSome ∧ n.cache x = some en ∧ en.reach ≠ .incomplete
  · obtain ⟨x, en, hx, hen, hreach⟩ := hr
    exact ⟨some x, hx, fun _ => ⟨en, hen, hreach⟩⟩
  · by_cases hl : ∃ x, (n.routers x).isSome
    · obtain ⟨x, hx⟩ := hl
      exact ⟨some x, hx, fun h => (hr h).elim⟩
    · refine ⟨none, fun a => ?_⟩
      cases h : n.routers a with
      | none => rfl
      | some _ => exact (hl ⟨a, by simp [h]⟩).elim

/-- A change of the Default Router List always has a result. -/
theorem NdState.exists_routersChanged (n : NdState) (cap : Option Nat) :
    ∃ d n', n.RoutersChanged cap d n' := by
  obtain ⟨d, hd⟩ := n.exists_defaultRouter
  exact ⟨d, _, hd, rfl⟩

/-- Pulling a notice changes the queue and can record a new reported router. -/
theorem step_up_frame {c : Config} {q q' : State} {notice : Up} {selected : Option Ip6}
    (step : Step c q (.up notice selected) q') :
    ∃ owed router,
      q' = { q with nd := { q.nd with owedUp := owed, routerTold := router } } := by
  obtain ⟨pre, post, _, after⟩ := step
  split at after
  · obtain ⟨_, rfl⟩ := after
    obtain ⟨owed, router, frame⟩ := NdState.eq_of_tellUnless
      (n := { q.nd with owedUp := pre ++ post }) (p := selected = q.nd.routerTold)
      (cap := c.maxOwedUp) (d := selected) rfl
    exact ⟨owed, router, congrArg (fun nd => { q with nd := nd }) frame⟩
  · subst q'
    exact ⟨_, _, rfl⟩

/-- Pulling from a full notice queue replaces an invalid reported router
with a report naming a permitted selection. -/
theorem up_reports_replacement_router {c : Config} {q q' : State} {notice : Up} {selected : Option Ip6}
    (step : Step c q (.up notice selected) q')
    (ethernet : c.bareIp = false) (full : c.maxOwedUp = some q.nd.owedUp.length)
    (stale : ¬ q.nd.DefaultRouter q.nd.routerTold) :
    ∃ pre post,
      q.nd.owedUp = pre ++ notice :: post ∧ q.nd.DefaultRouter selected ∧
      q'.nd.routerTold = selected ∧
      q'.nd.owedUp = (pre ++ post) ++ [.parameters (q.nd.vars.parameters selected)] := by
  simp only [Step, ethernet, full, true_and, ↓reduceIte] at step
  obtain ⟨pre, post, queue, allowed, next⟩ := step
  have changed : selected ≠ q.nd.routerTold := fun same => stale (same ▸ allowed)
  have room : ¬ q.nd.owedUp.length ≤ (pre ++ post).length := by
    rw [queue]
    simp
  simp only [ite_eq_right changed, NdState.tell, Option.any_some, room, decide_false,
    Bool.false_eq_true, ↓reduceIte] at next
  subst q'
  exact ⟨pre, post, queue, allowed, rfl, rfl⟩

end Calls
end Link
