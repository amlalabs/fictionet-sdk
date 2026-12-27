import RfcFormLinkCalls
import Link.Facts.NdHost

/-! # The default router handed up: what `tell` and `RoutersChanged` change

`NdState.tell` and `NdState.RoutersChanged` change only what is owed to IP
(`owedUp`) and the router IP was told of (`routerTold`); every other field
of the state stays. A default router exists whenever the places of the
Default Router List hold exactly the routers listed (`exists_defaultRouter`),
so a change of the list then always has a result. -/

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

/-- A neighbor timer that passes over no router is `applyNud` alone. -/
theorem NdState.afterNud_of_not_passes {n : NdState} {c : Config} {t : Nat} {a : Ip6} {ev : Event}
    (router : Option Ip6) (h : n.passesRouter c.resolutionOwedUp a ev = false) :
    n.afterNud c t a ev router = n.applyNud c.resolutionOwedUp c.unreachableMs t a ev := by
  simp [NdState.afterNud, NdState.passedNud, h]

/-- A neighbor timer that fails no address resolution passes over no router. -/
theorem NdState.passesRouter_of_not_failed {n : NdState} {cap : Option Nat} {a : Ip6} {ev : Event}
    (h : (nudStep (n.cache a) ev).2.contains .addressUnreachable = false) :
    n.passesRouter cap a ev = false := by
  unfold NdState.passesRouter
  rw [h]
  rfl

/-- A REACHABLE entry's timer fails no address resolution. -/
theorem NdState.passesRouter_reachableTimeout (n : NdState) (cap : Option Nat) (a : Ip6) :
    n.passesRouter cap a .reachableTimeout = false := by
  apply NdState.passesRouter_of_not_failed
  cases n.cache a with
  | none => rfl
  | some en => by_cases h : en.reach = .reachable <;> simp [nudStep, h]

/-- A DELAY entry's timer fails no address resolution. -/
theorem NdState.passesRouter_delayTimeout (n : NdState) (cap : Option Nat) (a : Ip6) :
    n.passesRouter cap a .delayTimeout = false := by
  apply NdState.passesRouter_of_not_failed
  cases n.cache a with
  | none => rfl
  | some en => by_cases h : en.reach = .delay <;> simp [nudStep, h]

/-- After a neighbor timer, the state is `applyNud`'s with at most where
selection in turn starts, what is owed to IP and the router IP was told of
changed. -/
theorem NdState.afterNud_eq (n : NdState) (c : Config) (t : Nat) (a : Ip6) (ev : Event)
    (router : Option Ip6) :
    ∃ k o r, n.afterNud c t a ev router =
      { n.applyNud c.resolutionOwedUp c.unreachableMs t a ev with
        routerNext := k, owedUp := o, routerTold := r } := by
  have passed : ∃ k, n.passedNud c t a ev =
      { n.applyNud c.resolutionOwedUp c.unreachableMs t a ev with routerNext := k } := by
    simp only [NdState.passedNud]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := passed
  simp only [NdState.afterNud]
  split
  · obtain ⟨o, r, h⟩ := NdState.tell_eq (n.passedNud c t a ev) c.maxOwedUp router
    rw [h, hk]
    exact ⟨k, o, r, rfl⟩
  · rw [hk]
    exact ⟨k, _, _, rfl⟩

/-- A Neighbor Cache timer never takes a router off the list. -/
theorem nudStep_not_removeRouter (e : Option Entry) (ev : Event) :
    (nudStep e ev).2.contains .removeRouter = false := by
  unfold nudStep
  split <;> repeat' (first | rfl | split)

/-- A neighbor timer keeps the Default Router List and its places. -/
theorem NdState.applyNud_routers (n : NdState) (cap : Option Nat) (hold t : Nat) (a : Ip6)
    (ev : Event) :
    (n.applyNud cap hold t a ev).routers = n.routers ∧
      (n.applyNud cap hold t a ev).routerPlaces = n.routerPlaces := by
  have keep : Action.removeRouter ∉ (nudStep (n.cache a) ev).2 := by
    simpa [List.contains_iff_mem] using nudStep_not_removeRouter (n.cache a) ev
  unfold NdState.applyNud
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · cases ev <;> dsimp only <;> split <;> simp [NdState.act, NdState.setEntry, keep]

/-- Passing over a router keeps the Default Router List and its places. -/
theorem NdState.passedNud_routers (n : NdState) (c : Config) (t : Nat) (a : Ip6) (ev : Event) :
    (n.passedNud c t a ev).routers = n.routers ∧ (n.passedNud c t a ev).routerPlaces = n.routerPlaces := by
  have keep := n.applyNud_routers c.resolutionOwedUp c.unreachableMs t a ev
  unfold NdState.passedNud
  dsimp only
  split
  · exact keep
  · exact keep

/-- A neighbor timer tells IP at most one more notice than `applyNud` owes. -/
theorem NdState.afterNud_owedUp_length (n : NdState) (c : Config) (t : Nat) (a : Ip6) (ev : Event)
    (router : Option Ip6) :
    (n.afterNud c t a ev router).owedUp.length ≤
      (n.applyNud c.resolutionOwedUp c.unreachableMs t a ev).owedUp.length + 1 := by
  have passed : (n.passedNud c t a ev).owedUp = (n.applyNud c.resolutionOwedUp c.unreachableMs t a ev).owedUp := by
    unfold NdState.passedNud
    dsimp only
    split <;> rfl
  simp only [NdState.afterNud]
  split
  · unfold NdState.tell
    split
    · rw [passed]; omega
    · simp [passed]
  · rw [passed]; omega

/-- A neighbor timer owes IP at least what `applyNud` owes. -/
theorem NdState.applyNud_owedUp_le_afterNud (n : NdState) (c : Config) (t : Nat) (a : Ip6)
    (ev : Event) (router : Option Ip6) :
    (n.applyNud c.resolutionOwedUp c.unreachableMs t a ev).owedUp.length ≤
      (n.afterNud c t a ev router).owedUp.length := by
  have passed : (n.passedNud c t a ev).owedUp = (n.applyNud c.resolutionOwedUp c.unreachableMs t a ev).owedUp := by
    unfold NdState.passedNud
    dsimp only
    split <;> rfl
  simp only [NdState.afterNud]
  split
  · unfold NdState.tell
    split
    · rw [passed]
    · simp [passed]
  · rw [passed]

/-- The places of the Default Router List hold exactly the routers listed. -/
def NdState.PlacesAgree (n : NdState) : Prop :=
  ∀ x, (n.routers x).isSome = true ↔ some x ∈ n.routerPlaces

/-- Places agree after a step that keeps the routers and their places. -/
theorem NdState.placesAgree_of_eq {n n' : NdState} (h : n.PlacesAgree)
    (routers : n'.routers = n.routers) (places : n'.routerPlaces = n.routerPlaces) : n'.PlacesAgree := by
  intro x
  rw [routers, places]
  exact h x

/-- Places agree after router `a` leaves the list. -/
theorem NdState.placesAgree_unlist {n n' : NdState} (h : n.PlacesAgree) (a : Ip6)
    (routers : n'.routers = fun x => if x = a then none else n.routers x)
    (places : n'.routerPlaces = unlistRouter n.routerPlaces a) : n'.PlacesAgree := by
  intro x
  rw [routers, places]
  unfold unlistRouter
  by_cases hx : x = a
  · subst hx
    simp
  · simp only [hx, ite_false, List.mem_map]
    rw [h x]
    constructor
    · intro mem
      exact ⟨some x, mem, by simp [hx]⟩
    · rintro ⟨p, mem, eq⟩
      by_cases hp : p = some a
      · rw [ite_eq_left hp] at eq; cases eq
      · rw [ite_eq_right hp] at eq; rw [← eq]; exact mem

/-- Places agree after router `a`, not listed, joins the list. -/
theorem NdState.placesAgree_list {n n' : NdState} (h : n.PlacesAgree) (a : Ip6) (d : Nat)
    (routers : n'.routers = fun x => if x = a then some d else n.routers x)
    (places : n'.routerPlaces = listRouter n.routerPlaces a) : n'.PlacesAgree := by
  intro x
  rw [routers, places]
  unfold listRouter
  by_cases hx : x = a
  · subst hx
    simp only [ite_true, Option.isSome_some, true_iff]
    split
    · rename_i i found
      obtain ⟨lt, -, -⟩ := List.findIdx?_eq_some_iff_getElem.mp found
      exact List.mem_iff_getElem.mpr ⟨i, by simpa using lt, by simp⟩
    · simp
  · simp only [hx, ite_false]
    rw [h x]
    split
    · rename_i i found
      obtain ⟨lt, empty, -⟩ := List.findIdx?_eq_some_iff_getElem.mp found
      have empty' : n.routerPlaces[i] = none := by simpa using empty
      constructor
      · intro mem
        obtain ⟨j, jLt, get⟩ := List.mem_iff_getElem.mp mem
        refine List.mem_iff_getElem.mpr ⟨j, by simpa using jLt, ?_⟩
        by_cases ij : i = j
        · subst ij; rw [empty'] at get; cases get
        · rw [List.getElem_set_ne ij]; exact get
      · intro mem
        obtain ⟨j, jLt, get⟩ := List.mem_iff_getElem.mp mem
        have jLt' : j < n.routerPlaces.length := by simpa using jLt
        refine List.mem_iff_getElem.mpr ⟨j, jLt', ?_⟩
        by_cases ij : i = j
        · subst ij; rw [List.getElem_set_self] at get; cases get; exact absurd rfl hx
        · rw [List.getElem_set_ne ij] at get; exact get
    · simp [hx]

/-- Places agree after a neighbor timer passes over a router. -/
theorem NdState.placesAgree_passedNud {n : NdState} (h : n.PlacesAgree) (c : Config) (t : Nat)
    (a : Ip6) (ev : Event) : (n.passedNud c t a ev).PlacesAgree :=
  NdState.placesAgree_of_eq h (n.passedNud_routers c t a ev).1 (n.passedNud_routers c t a ev).2

/-- Every state whose places hold exactly the routers listed has a default
router (RFC 4861 section 6.3.6): one whose entry is not INCOMPLETE when
there is one, else the router selection in turn reaches, else none. -/
theorem NdState.exists_defaultRouter (n : NdState) (agree : n.PlacesAgree) :
    ∃ d, n.DefaultRouter d := by
  classical
  by_cases hr : ∃ x en, (n.routers x).isSome ∧ n.cache x = some en ∧ en.reach ≠ .incomplete
  · obtain ⟨x, en, hx, hen, hreach⟩ := hr
    exact ⟨some x, hx, fun _ => ⟨en, hen, hreach⟩, fun h => (h ⟨x, en, hx, hen, hreach⟩).elim⟩
  · by_cases hl : ∃ x, (n.routers x).isSome
    · obtain ⟨x, hx⟩ := hl
      obtain ⟨r, turn⟩ := Option.isSome_iff_exists.mp
        (nextInTurn_isSome ⟨x, (agree x).mp hx⟩ n.routerNext)
      exact ⟨some r, (agree r).mpr (nextInTurn_mem turn), fun h => (hr h).elim, fun _ => turn⟩
    · refine ⟨none, fun a => ?_⟩
      cases h : n.routers a with
      | none => rfl
      | some _ => exact (hl ⟨a, by simp [h]⟩).elim

/-- A change of the Default Router List always has a result when its places
hold exactly the routers listed. -/
theorem NdState.exists_routersChanged (n : NdState) (agree : n.PlacesAgree) (cap : Option Nat) :
    ∃ d n', n.RoutersChanged cap d n' := by
  obtain ⟨d, hd⟩ := n.exists_defaultRouter agree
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
