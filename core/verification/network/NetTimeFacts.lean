module

public import NetworkSpec
public import NetRouteFacts

@[expose] public section

/-! # Facts about the spec's windows

Spec-only facts, importing no translation. `condition` looks only at the
windows of one pair of ports, so it is the first of that pair's windows live
at the time. The boundary fold inside `wake` finds the least window start or
stop of the pair after `now` (`IsNext`). The timeline answers in these terms.
-/

namespace NetTimeFacts

open NetworkSpec

/-- The time part of `Window.applies`. -/
def live (w : Window) (now : Nat) : Bool :=
  decide (w.start ≤ now) && (w.stop.map (fun stop => decide (now < stop))).getD true

/-- The windows from `f` to `t`, in configured order. -/
def pairOf (windows : List Window) (f t : Port) : List Window :=
  windows.filter (fun w => w.fromPort == f && w.toPort == t)

theorem condition_pair (c : Config) (now : Nat) (f t : Port) :
    condition c now f t =
      (((pairOf c.windows f t).find? (fun w => live w now)).map Window.effect).getD (.open 0) := by
  simp only [condition, pairOf, List.find?_filter]
  congr 2
  apply NetRouteFacts.find?_congr'
  intro w _
  simp only [Window.applies, live, Bool.and_assoc]
  by_cases h1 : w.fromPort = f <;> by_cases h2 : w.toPort = t <;> simp [h1, h2]

/-- The starts and stops of some windows. -/
def bounds (ws : List Window) : List Nat := ws.flatMap (fun w => [w.start] ++ w.stop.toList)

/-- One boundary of the fold in `wake`. -/
def stepB (now : Nat) (best : Option Nat) (b : Nat) : Option Nat :=
  if now < b then sooner best (some b) else best

/-- The boundary fold inside `wake`, for one pair's windows. -/
def nextBoundary (ws : List Window) (now : Nat) : Option Nat :=
  ws.foldl (fun best w => ([w.start] ++ w.stop.toList).foldl (stepB now) best) none

theorem nextBoundary_flat (ws : List Window) (now : Nat) :
    nextBoundary ws now = (bounds ws).foldl (stepB now) none := by
  unfold nextBoundary bounds
  generalize (none : Option Nat) = init
  induction ws generalizing init with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, List.flatMap_cons, List.foldl_append, ih]
    simp only [List.foldl_append]

/-- `r` is the least of `L` after `now`, or `none` when no element is after it. -/
def IsNext (L : List Nat) (now : Nat) : Option Nat → Prop
  | none => ∀ b ∈ L, b ≤ now
  | some m => m ∈ L ∧ now < m ∧ ∀ b ∈ L, now < b → m ≤ b

theorem isNext_snoc (now b : Nat) (l : List Nat) :
    ∀ r, IsNext l now r → IsNext (l ++ [b]) now (stepB now r b) := by
  intro r ih
  by_cases hb : now < b
  · cases r with
    | none =>
      rw [show stepB now none b = some b by simp [stepB, hb, sooner]]
      refine ⟨by simp, hb, fun x hx hlt => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · have := ih x hx; omega
      · omega
    | some m =>
      obtain ⟨hm, hlt, hleast⟩ := ih
      rw [show stepB now (some m) b = some (min m b) by simp [stepB, hb, sooner]]
      refine ⟨?_, by omega, fun x hx hx' => ?_⟩
      · rcases Nat.le_total m b with h | h
        · rw [Nat.min_eq_left h]; simp [hm]
        · rw [Nat.min_eq_right h]; simp
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · have := hleast x hx hx'; omega
        · omega
  · have hs : stepB now r b = r := by simp [stepB, hb]
    rw [hs]
    cases r with
    | none =>
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact ih x hx
      · omega
    | some m =>
      obtain ⟨hm, hlt, hleast⟩ := ih
      refine ⟨by simp [hm], hlt, fun x hx hx' => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact hleast x hx hx'
      · omega

theorem isNext_fold (now : Nat) : ∀ L : List Nat, IsNext L now (L.foldl (stepB now) none) := by
  intro L
  induction L using NetRouteFacts.rev_ind with
  | nil => intro b hb; cases hb
  | snoc l b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact isNext_snoc now b l _ ih

theorem isNext_unique {L : List Nat} {now : Nat} :
    ∀ {r r' : Option Nat}, IsNext L now r → IsNext L now r' → r = r'
  | none, none, _, _ => rfl
  | none, some m, h, ⟨hm, hlt, _⟩ => absurd (h m hm) (by omega)
  | some m, none, ⟨hm, hlt, _⟩, h => absurd (h m hm) (by omega)
  | some m, some m', ⟨hm, hlt, hl⟩, ⟨hm', hlt', hl'⟩ => by
    have := hl m' hm' hlt'
    have := hl' m hm hlt
    congr 1
    omega

/-- The boundary fold is the least boundary after `now`. -/
theorem nextBoundary_iff (ws : List Window) (now : Nat) (r : Option Nat) :
    IsNext (bounds ws) now r → nextBoundary ws now = r := by
  intro h
  rw [nextBoundary_flat]
  exact isNext_unique (isNext_fold now _) h

#print axioms condition_pair
#print axioms nextBoundary_iff

end NetTimeFacts
