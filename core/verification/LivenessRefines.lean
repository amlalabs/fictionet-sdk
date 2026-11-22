module
public import Refinement
public import Liveness
@[expose] public section

/-! # From a translated machine's calls to a course of its spec

`Refines.reach` in `Refinement.lean` is the finite form: every state a refining
machine reaches is related to a spec state. This file is the infinite form.
An infinite sequence of calls of a refining machine, from its constructor,
is a course of its spec, moment for moment (`Refines.course`). A driver that
is fair to the translated machine gives a fair course (`Refines.course_fair`),
because the translated wake and the translated `holds` are the spec's. So
every `Leads` fact about the spec's states is a fact about the translated
machine. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines

/-- What a neighbor offers a step of a translated machine: a translated
source whose pulls an outlet allows, at a state related to the outlet's. -/
structure Offer (In : Type) where
  {I : Type}
  {Bs : Type}
  src : Source I In
  O : Outlet Bs In
  Rs : I → Bs → Prop
  meets : SourceRefines src O Rs
  i : I
  b : Bs
  related : Rs i b

/-- One call of a translated machine that can change it: a step from below
or from above at `now` on what a neighbor offers, one pull of an output, or
a skip of `n` items an output shows. The reads `room`, `holds` and `wake`
change nothing, so a moment with only reads is a moment with no call. -/
inductive Layer.Call (B W : Type) where
  | below (now : Time) (offer : Offer (stack.Up B))
  | above (now : Time) (offer : Offer (stack.Down W))
  | nextUp
  | nextDown
  | skipUp (n : Usize)
  | skipDown (n : Usize)

variable {S A B U W D : Type}

/-- A call from `s` returns normally and ends at `s'`. -/
def Layer.Called (m : Layer S B U W D) (s : S) : Layer.Call B W → S → Prop
  | .below now o, s' => ∃ w i', m.below.step o.src s now o.i = ok (w, s', i')
  | .above now o, s' => ∃ w i', m.above.step o.src s now o.i = ok (w, s', i')
  | .nextUp, s' => ∃ x, m.up.next s = ok (x, s')
  | .nextDown, s' => ∃ x, m.down.next s = ok (x, s')
  | .skipUp n, s' => ∃ sl, m.up.ready s = ok sl ∧ n.val ≤ sl.val.length ∧ m.up.skip s n = ok s'
  | .skipDown n, s' =>
    ∃ sl, m.down.ready s = ok sl ∧ n.val ≤ sl.val.length ∧ m.down.skip s n = ok s'

/-- An infinite sequence of calls of a translated machine, from the machine
its constructor returns for `cfg`. At each moment there is one call or none,
and a moment with no call keeps the state. -/
structure Layer.Calls {Cfg : Type} (m : Layer S B U W D) (new : Cfg → Result (Option S))
    (cfg : Cfg) where
  state : Nat → S
  call : Nat → Option (Layer.Call B W)
  start : new cfg = ok (some (state 0))
  calls : ∀ n c, call n = some c → m.Called (state n) c (state (n + 1))
  rests : ∀ n, call n = none → state (n + 1) = state n

/-- A moment of the calls and a moment of a course agree. A step's spec move
is at the same `now`, takes the items the neighbor's outlet gave, in order,
and its flag is whether the step answered `now`. With room and an item held,
it took one. An answer other than `now` is the spec's wake after the step. A
pull's spec move gives the item the pull gave, and a skip's gives the items
skipped. No call is no move. -/
def Layer.Matches (m : Layer S B U W D) (Sp : Spec A B U W D) (s : S) (a : A) :
    Option (Layer.Call B W) → S → Option (Spec.Move B U W D) → A → Prop
  | none, _, mv, _ => mv = none
  | some (.below now o), s', mv, a' => ∃ w i' xs b',
    m.below.step o.src s now o.i = ok (w, s', i') ∧ Gives o.O.give o.b xs b' ∧ o.Rs i' b' ∧
      mv = some (.below now xs (decide (w = some now))) ∧
      (o.O.fits o.b (Sp.roomBelow a) → xs ≠ []) ∧ (w ≠ some now → w = Sp.wake a')
  | some (.above now o), s', mv, a' => ∃ w i' ws b',
    m.above.step o.src s now o.i = ok (w, s', i') ∧ Gives o.O.give o.b ws b' ∧ o.Rs i' b' ∧
      mv = some (.above now ws (decide (w = some now))) ∧
      (o.O.fits o.b (Sp.roomAbove a) → ws ≠ []) ∧ (w ≠ some now → w = Sp.wake a')
  | some .nextUp, s', mv, _ => ∃ x, m.up.next s = ok (x, s') ∧ mv = some (.up x.toList)
  | some .nextDown, s', mv, _ => ∃ x, m.down.next s = ok (x, s') ∧ mv = some (.down x.toList)
  | some (.skipUp n), _, mv, _ => ∃ sl, m.up.ready s = ok sl ∧ mv = some (.up (sl.val.take n.val))
  | some (.skipDown n), _, mv, _ =>
    ∃ sl, m.down.ready s = ok sl ∧ mv = some (.down (sl.val.take n.val))

/-- A course of the spec matches the calls at every moment. -/
def Spec.Course.Matches {Cfg : Type} {Sp : Spec A B U W D} {m : Layer S B U W D}
    {new : Cfg → Result (Option S)} {cfg : Cfg} (c : Sp.Course) (calls : m.Calls new cfg) :
    Prop :=
  ∀ n, m.Matches Sp (calls.state n) (c.state n) (calls.call n) (calls.state (n + 1)) (c.move n)
    (c.state (n + 1))

namespace Layer.Calls

variable {Cfg : Type} {m : Layer S B U W D} {new : Cfg → Result (Option S)} {cfg : Cfg}

/-- The machine was stepped at moment `n`, from below or from above, at a
time at or after `t`. -/
def SteppedAt (calls : m.Calls new cfg) (n : Nat) (t : Time) : Prop :=
  ∃ now, t ≤ now ∧
    ((∃ o, calls.call n = some (.below now o)) ∨ (∃ o, calls.call n = some (.above now o)))

/-- Fair scheduling of the translated machine: the clock reaches every wake
the machine's `wake` reports, and an output its `holds` reports is pulled
until `holds` reports none. -/
structure Fair (calls : m.Calls new cfg) : Prop where
  wakes : ∀ i w, m.wake.wake (calls.state i) = ok (some w) → ∃ j, i ≤ j ∧ calls.SteppedAt j w
  up : Leads (fun i => m.holdsUp.holds (calls.state i) = ok true)
    (fun j => m.holdsUp.holds (calls.state j) = ok false)
  down : Leads (fun i => m.holdsDown.holds (calls.state i) = ok true)
    (fun j => m.holdsDown.holds (calls.state j) = ok false)

/-- A constructor that returns a machine has calls from it: the sequence
with no call at any moment. -/
def idle (m : Layer S B U W D) {s : S} (e : new cfg = ok (some s)) : m.Calls new cfg where
  state _ := s
  call _ := none
  start := e
  calls _ _ ec := nomatch ec
  rests _ _ := rfl

end Layer.Calls

section Course

variable {Sp : Spec A B U W D} {m : Layer S B U W D} {R : S → A → Prop}

/-- One pull is a run of pulls that gives what it gave. -/
theorem Gives.of_give {B' T : Type} {O : Outlet B' T} {b b' : B'} {x : Option T}
    (g : O.give b x b') : Gives O.give b x.toList b' := by
  cases x with
  | none => exact Gives.none g (Gives.nil _)
  | some x => exact Gives.some g (Gives.nil _)

/-- One moment. From a translated state related to a spec state that keeps
the invariant, a call that returns, or no call, has a spec move, or none,
to a related state that keeps the invariant, and the two agree. -/
theorem Refines.moment (h : Refines m Sp R) (L : Sp.Laws) {s s' : S} {a : A}
    (r : R s a) (inv : Sp.Inv a) {cl : Option (Layer.Call B W)}
    (called : ∀ c, cl = some c → m.Called s c s') (rest : cl = none → s' = s) :
    ∃ mv a', R s' a' ∧ Sp.Inv a' ∧ (∀ x, mv = some x → Sp.Moves a x a') ∧
      (mv = none → a' = a) ∧ m.Matches Sp s a cl s' mv a' := by
  cases cl with
  | none =>
    rw [rest rfl]
    exact ⟨none, a, r, inv, (fun _ e => nomatch e), fun _ => rfl, rfl⟩
  | some c =>
    have cd := called c rfl
    cases c with
    | below now o =>
      obtain ⟨w₀, i₀, e₀⟩ := cd
      obtain ⟨w, s₁, i', xs, a', b', e, g, rs, tk, r', room, wk⟩ :=
        h.below o.src o.O o.Rs o.meets now s a o.i o.b r inv o.related
      rw [e₀] at e
      simp only [ok.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      refine ⟨some (.below now xs (decide (w₀ = some now))), a', r', L.inv_takeBelow inv tk,
        fun x ex => ?_, (fun e => nomatch e), w₀, i₀, xs, b', e₀, g, rs, rfl, room, wk⟩
      cases ex
      exact tk
    | above now o =>
      obtain ⟨w₀, i₀, e₀⟩ := cd
      obtain ⟨w, s₁, i', ws, a', b', e, g, rs, tk, r', room, wk⟩ :=
        h.above o.src o.O o.Rs o.meets now s a o.i o.b r inv o.related
      rw [e₀] at e
      simp only [ok.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      refine ⟨some (.above now ws (decide (w₀ = some now))), a', r', L.inv_takeAbove inv tk,
        fun x ex => ?_, (fun e => nomatch e), w₀, i₀, ws, b', e₀, g, rs, rfl, room, wk⟩
      cases ex
      exact tk
    | nextUp =>
      obtain ⟨x₀, e₀⟩ := cd
      obtain ⟨x, s₁, a', e, g, r'⟩ := h.up.next s a r
      rw [e₀] at e
      simp only [ok.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨some (.up x₀.toList), a', r', L.inv_giveUp inv g, fun y ey => ?_,
        (fun e => nomatch e), x₀, e₀, rfl⟩
      cases ey
      exact Gives.of_give g
    | nextDown =>
      obtain ⟨x₀, e₀⟩ := cd
      obtain ⟨x, s₁, a', e, g, r'⟩ := h.down.next s a r
      rw [e₀] at e
      simp only [ok.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨some (.down x₀.toList), a', r', L.inv_giveDown inv g, fun y ey => ?_,
        (fun e => nomatch e), x₀, e₀, rfl⟩
      cases ey
      exact Gives.of_give g
    | skipUp n =>
      obtain ⟨sl₀, er₀, hn, ek₀⟩ := cd
      obtain ⟨sl, er, k⟩ := h.up.skips r
      rw [er₀] at er
      simp only [ok.injEq] at er
      subst er
      obtain ⟨s₁, a', ek, g, r'⟩ := k n hn
      rw [ek₀] at ek
      simp only [ok.injEq] at ek
      subst ek
      refine ⟨some (.up (sl₀.val.take n.val)), a', r', (L.givesUp g).2 inv, fun y ey => ?_,
        (fun e => nomatch e), sl₀, er₀, rfl⟩
      cases ey
      exact g
    | skipDown n =>
      obtain ⟨sl₀, er₀, hn, ek₀⟩ := cd
      obtain ⟨sl, er, k⟩ := h.down.skips r
      rw [er₀] at er
      simp only [ok.injEq] at er
      subst er
      obtain ⟨s₁, a', ek, g, r'⟩ := k n hn
      rw [ek₀] at ek
      simp only [ok.injEq] at ek
      subst ek
      refine ⟨some (.down (sl₀.val.take n.val)), a', r', (L.givesDown g).2 inv, fun y ey => ?_,
        (fun e => nomatch e), sl₀, er₀, rfl⟩
      cases ey
      exact g

#print axioms Refines.moment

/-- An infinite sequence of calls of a refining machine, from its
constructor, is a course of its spec, moment for moment: each translated
state is related to the course's state at the same moment, and each call is
the course's move at that moment. -/
theorem Refines.course {Cfg : Type} {Sps : Cfg → Spec A B U W D} {Valid : Cfg → Prop}
    {new : Cfg → Result (Option S)} {cfg : Cfg}
    (h : Refines m (Sps cfg) R) (L : (Sps cfg).Laws) (st : Starts new Sps R Valid)
    (calls : m.Calls new cfg) :
    ∃ c : (Sps cfg).Course, (∀ n, R (calls.state n) (c.state n)) ∧ c.Matches calls := by
  obtain ⟨result, e, start⟩ := st cfg
  rw [calls.start] at e
  simp only [ok.injEq] at e
  subst e
  obtain ⟨a₀, init, r₀⟩ := start
  let Good : Nat → Type := fun n => {a : A // R (calls.state n) a ∧ (Sps cfg).Inv a}
  have step : ∀ n (p : Good n), ∃ q : Option (Spec.Move B U W D) × Good (n + 1),
      (∀ x, q.1 = some x → (Sps cfg).Moves p.1 x q.2.1) ∧ (q.1 = none → q.2.1 = p.1) ∧
        m.Matches (Sps cfg) (calls.state n) p.1 (calls.call n) (calls.state (n + 1)) q.1
          q.2.1 := by
    intro n p
    obtain ⟨mv, a', r', inv', mvs, rs, mt⟩ :=
      Refines.moment h L p.2.1 p.2.2 (calls.calls n) (calls.rests n)
    exact ⟨(mv, ⟨a', r', inv'⟩), mvs, rs, mt⟩
  let pick : ∀ n, Good n → Option (Spec.Move B U W D) × Good (n + 1) :=
    fun n p => Classical.choose (step n p)
  have pick_spec : ∀ n (p : Good n),
      (∀ x, (pick n p).1 = some x → (Sps cfg).Moves p.1 x (pick n p).2.1) ∧
        ((pick n p).1 = none → (pick n p).2.1 = p.1) ∧
        m.Matches (Sps cfg) (calls.state n) p.1 (calls.call n) (calls.state (n + 1))
          (pick n p).1 (pick n p).2.1 :=
    fun n p => Classical.choose_spec (step n p)
  let g : ∀ n, Good n := fun n =>
    Nat.rec (motive := Good) ⟨a₀, r₀, L.inv_init init⟩ (fun n p => (pick n p).2) n
  have g_succ : ∀ n, g (n + 1) = (pick n (g n)).2 := fun _ => rfl
  refine ⟨{ state := fun n => (g n).1
            move := fun n => (pick n (g n)).1
            init := init
            moves := fun n x ex => ?_
            rests := fun n ex => ?_ }, fun n => (g n).2.1, fun n => ?_⟩
  · show (Sps cfg).Moves (g n).1 x (g (n + 1)).1
    rw [g_succ]
    exact (pick_spec n (g n)).1 x ex
  · show (g (n + 1)).1 = (g n).1
    rw [g_succ]
    exact (pick_spec n (g n)).2.1 ex
  · show m.Matches (Sps cfg) (calls.state n) (g n).1 (calls.call n) (calls.state (n + 1))
      (pick n (g n)).1 (g (n + 1)).1
    rw [g_succ]
    exact (pick_spec n (g n)).2.2

#print axioms Refines.course

/-- A driver that is fair to the translated machine gives a fair course of
its spec: the translated wake and `holds` are the spec's, and each step's
spec move is at the step's `now`. -/
theorem Refines.course_fair {Cfg : Type} {new : Cfg → Result (Option S)} {cfg : Cfg}
    (h : Refines m Sp R) {calls : m.Calls new cfg} {c : Sp.Course}
    (rel : ∀ n, R (calls.state n) (c.state n)) (mt : c.Matches calls) (fair : calls.Fair) :
    c.Fair where
  wakes := by
    intro i w e
    have ew := h.wake _ _ (rel i)
    rw [e] at ew
    obtain ⟨j, ij, now, le, cl⟩ := fair.wakes i w ew
    refine ⟨j, ij, now, le, ?_⟩
    have mj := mt j
    rcases cl with ⟨o, ec⟩ | ⟨o, ec⟩
    · rw [ec] at mj
      obtain ⟨w', i', xs, b', -, -, -, emv, -⟩ := mj
      exact .inl ⟨xs, _, emv⟩
    · rw [ec] at mj
      obtain ⟨w', i', ws, b', -, -, -, emv, -⟩ := mj
      exact .inr ⟨ws, _, emv⟩
  up := by
    intro i held
    obtain ⟨r, er, hr⟩ := h.holdsUp _ _ (rel i)
    have rt : r = true := hr.mpr held
    subst rt
    obtain ⟨j, ij, ej⟩ := fair.up i er
    obtain ⟨r', er', hr'⟩ := h.holdsUp _ _ (rel j)
    rw [ej] at er'
    simp only [ok.injEq] at er'
    subst er'
    exact ⟨j, ij, fun hj => Bool.false_ne_true (hr'.mpr hj)⟩
  down := by
    intro i held
    obtain ⟨r, er, hr⟩ := h.holdsDown _ _ (rel i)
    have rt : r = true := hr.mpr held
    subst rt
    obtain ⟨j, ij, ej⟩ := fair.down i er
    obtain ⟨r', er', hr'⟩ := h.holdsDown _ _ (rel j)
    rw [ej] at er'
    simp only [ok.injEq] at er'
    subst er'
    exact ⟨j, ij, fun hj => Bool.false_ne_true (hr'.mpr hj)⟩

#print axioms Refines.course_fair

end Course

end Machines
