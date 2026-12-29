import LinkLayer.Step.Driven.Notices.Count

/-! # What writing one place of the Neighbor Cache does to the notices left

`RowWritten.due`: the written place counts for its new entry in place of its old one, no other place
counts more, and one report of the default router may be due. `RowWritten.due_same_router`: none is when
no listed router's entry becomes known or unknown. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkLayerResCap

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `b` is `a` with `new` over `old` in the cache's place `at'`, but for parts the count does not read. -/
structure RowWritten (a b : lm.State) (at' : Nat) (old new : nd.Neighbour6) : Prop where
  read : a.nd.cache.val[at']? = some old
  write : b.nd.cache.val = a.nd.cache.val.set at' new
  kept : LinkRecord.Keeps [.ndCache, .due, .owed, .owedStart, .owedLen, .ndNsUnheld] a b

/-- The link-layer address of `row` is known. -/
def Known (row : nd.Neighbour6) : Prop :=
  row.address ≠ 0#u128 ∧ row.failed = false ∧ row.entry.reach ≠ .Incomplete

theorem sum_set_le {α : Type} {before after : α → Nat} {x : α} : ∀ {l : List α} {i : Nat} (inside : i < l.length),
    (∀ j y, j ≠ i → l[j]? = some y → after y ≤ before y) →
    ((l.set i x).map after).sum + before l[i] ≤ (l.map before).sum + after x
  | y :: l, 0, _, others => by
    have rest : (l.map after).sum ≤ (l.map before).sum := List.sum_le_sum fun z member => by
      obtain ⟨j, read⟩ := List.mem_iff_getElem?.mp member
      exact others (j + 1) z (by omega) (by simpa using read)
    simp only [List.set_cons_zero, List.map_cons, List.sum_cons, List.getElem_cons_zero]
    omega
  | y :: l, i + 1, inside, others => by
    have first := others 0 y (by omega) rfl
    have rest := sum_set_le (x := x) (l := l) (i := i) (by simpa using inside)
      fun j z other read => others (j + 1) z (by omega) (by simpa using read)
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    omega

attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer in
theorem routerResolved_iff {s : lm.State} (distinct : CacheNodup s) (router : nd.Router6) :
    routerResolved s.nd router = true ↔ ∃ row ∈ s.nd.cache.val, Known row ∧ row.address = router.address := by
  obtain ⟨sought, here, eq⟩ : ∃ sought : nd.Neighbour6 → Bool,
      (∀ row, sought row = true ↔ row.address ≠ 0#u128 ∧ row.address = router.address) ∧
      routerResolved s.nd router = ((router.address != 0#u128) && ((s.nd.cache.val.find? sought).bind fun row =>
        if row.failed then none else if row.entry.reach = .Incomplete then none else some row.entry.link).isSome) := by
    refine ⟨_, fun row => ?_, rfl⟩
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    exact and_congr_right fun _ => ⟨ip6Of_inj, congrArg ip6Of⟩
  rw [eq]
  constructor
  · intro resolved
    cases found : s.nd.cache.val.find? sought with
    | none => simp [found] at resolved
    | some row =>
      obtain ⟨held, same⟩ := (here row).mp (List.find?_some found)
      refine ⟨row, List.mem_of_find?_eq_some found, ⟨held, ?_⟩, same⟩
      cases live : row.failed <;> by_cases waits : row.entry.reach = .Incomplete <;>
        simp [found, live, waits] at resolved ⊢
  · rintro ⟨row, member, ⟨held, live, known⟩, same⟩
    cases found : s.nd.cache.val.find? sought with
    | none => exact absurd ((here row).mpr ⟨held, same⟩) (List.find?_eq_none.mp found row member)
    | some first =>
      obtain ⟨held', same'⟩ := (here first).mp (List.find?_some found)
      have one : first = row := by
        obtain ⟨i, inI, rfl⟩ := List.getElem_of_mem member
        obtain ⟨j, inJ, rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some found)
        by_cases place : j = i
        · subst place; rfl
        · exact absurd (same'.trans same.symm) (distinct j i (by simpa using inJ) (by simpa using inI) place _ _
            (List.getElem?_eq_getElem inJ) (List.getElem?_eq_getElem inI) held' held)
      simp [one, live, known, ← same, held]

theorem selectedRouter_congr {a b : lm.NdState} (routers : b.routers = a.routers) (next : b.router_next = a.router_next)
    (resolved : ∀ router ∈ a.routers.val, routerResolved b router = routerResolved a router) :
    selectedRouter b = selectedRouter a := by
  have first : ∀ (l : List nd.Router6), (∀ router ∈ l, routerResolved b router = routerResolved a router) →
      l.find? (routerResolved b) = l.find? (routerResolved a) := by
    intro l
    induction l with
    | nil => simp
    | cons router l ih =>
      intro same
      rw [List.find?_cons, List.find?_cons, same router (by simp), ih fun r member => same r (by simp [member])]
  unfold selectedRouter firstRouterAddress
  rw [routers, next, first _ resolved]

namespace RowWritten

variable {a b : lm.State} {at' : Nat} {old new : nd.Neighbour6}

theorem places (w : RowWritten a b at' old new) :
    (b.nd.cache.val.map (placeLeft b.nd b.now)).sum + placeLeft a.nd a.now old ≤
      (a.nd.cache.val.map (placeLeft a.nd a.now)).sum + placeLeft b.nd b.now new := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp w.read
  rw [w.write, w.kept.now, placeLeft_congr w.kept.nd_routers w.kept.nd_retrans_ms w.kept.nd_reachable_ms
    (by unfold noSource; rw [w.kept.nd_own, w.kept.nd_own_len])]
  exact sum_set_le inside fun _ _ _ _ => le_refl _

/-- All `noticesDue` counts but the report of the default router and the cache is the same. -/
private theorem rest (w : RowWritten a b at' old new) {report places : Nat}
    (left : noticesLeft b ≤ noticesLeft a + report)
    (cache : (b.nd.cache.val.map (placeLeft b.nd b.now)).sum + places ≤
      (a.nd.cache.val.map (placeLeft a.nd a.now)).sum + placeLeft b.nd b.now new) :
    noticesDue b + places ≤ noticesDue a + placeLeft b.nd b.now new + report := by
  unfold noticesDue testsRunning lookupsSpent
  rw [w.kept.neighbours, w.kept.nd_own, w.kept.nd_own_len, w.kept.nd_routers, w.kept.now] at *
  omega

theorem due (w : RowWritten a b at' old new) :
    noticesDue b + placeLeft a.nd a.now old ≤ noticesDue a + placeLeft b.nd b.now new + 1 := by
  refine w.rest ?_ w.places
  unfold noticesLeft
  rw [w.kept.owed_up_len]
  split_ifs <;> omega

theorem due_same_router (w : RowWritten a b at' old new) (before : CacheNodup a) (distinct : CacheNodup b)
    (known : ∀ router, Listed a.nd router →
      ((Known old ∧ old.address = router) ↔ (Known new ∧ new.address = router))) :
    noticesDue b + placeLeft a.nd a.now old ≤ noticesDue a + placeLeft b.nd b.now new := by
  refine w.rest (report := 0) ?_ w.places
  have chosen : selectedRouter b.nd = selectedRouter a.nd := by
    refine selectedRouter_congr w.kept.nd_routers w.kept.nd_router_next fun router member => Bool.eq_iff_iff.mpr ?_
    rw [routerResolved_iff before, routerResolved_iff distinct, w.write]
    obtain ⟨inside, atOld⟩ := List.getElem?_eq_some_iff.mp w.read
    have swap {x y : nd.Neighbour6} {l : List nd.Neighbour6} (inL : at' < l.length) (atX : l[at'] = x)
        (same : Known x ∧ x.address = router.address → Known y ∧ y.address = router.address) :
        (∃ row ∈ l, Known row ∧ row.address = router.address) →
          ∃ row ∈ l.set at' y, Known row ∧ row.address = router.address := by
      rintro ⟨row, member, is⟩
      obtain ⟨j, inJ, rfl⟩ := List.getElem_of_mem member
      by_cases here : at' = j
      · subst here
        exact ⟨y, List.mem_iff_getElem.mpr ⟨at', by simpa using inL, by simp⟩, same (atX ▸ is)⟩
      · exact ⟨l[j], List.mem_iff_getElem.mpr ⟨j, by simpa using inJ, by simp [here]⟩, is⟩
    by_cases zero : router.address = 0#u128
    · have none (l : List nd.Neighbour6) : ¬ ∃ row ∈ l, Known row ∧ row.address = router.address :=
        fun ⟨_, _, known, same⟩ => known.1 (same.trans zero)
      exact iff_of_false (none _) (none _)
    · have here := known router.address ⟨zero, router, member, rfl⟩
      refine ⟨fun found => ?_, swap inside atOld here.mp⟩
      have back := swap (l := a.nd.cache.val.set at' new) (by simpa using inside) (by simp) here.mpr found
      rwa [List.set_set, ← atOld, List.set_getElem_self] at back
  unfold noticesLeft
  rw [w.kept.owed_up_len, chosen, w.kept.nd_router_told]
  omega

end RowWritten

end LinkDriven
