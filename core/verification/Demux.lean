module
public import FictionetCore
public import Machine
public import Refinement
@[expose] public section

/-! The demux: where one item goes.

The theorems are over the translation of `core/src/stack/demux.rs`. The
routes' machines, the lower machine's items and the source the demux reads
are arbitrary.

The spec of the demux going up is one sentence: an item numbered `N` goes to
the machine registered under `N` and to no other.

A route is stepped on a source that holds at most one item
(`endpoints::One`), and that source is a lawful one (`one_refines`): it
shows the item it gives, as every source a machine's proof is stated over
must. The route that claims the number of the item the lower machine shows,
and has room for that item, is stepped on a source holding that item, which
the demux moved out of the lower machine. Every other route is stepped on an
empty source, and only when its own work is waiting (`offer_spec`).

Routes are one route (`On`), or two or three in a tuple, each of which may
itself be routes, so any number nest. `Lawful` states once what a set of
routes does with an offer, and `lawful_on`, `lawful_pair` and
`lawful_triple` give it for every form, so for every nesting. In a tuple
the gift goes to the first member registered under its number and to no
other (`gift_once`); a single route is stepped on a source holding the gift
alone. `step_spec` states the whole step from below over any lawful routes:
the routes turn as `Lawful.turn` says, the item leaves the lower machine
exactly when a route is given it, and an item no route claims is dropped
with its number held as a notice. When two routes are registered under one
number, the first one claims it.

The room question carries the item: the demux answers it with the room of
the route that claims the item, or with its notice slot when no route does,
and asks no other route (`room_for_spec`). So a full route whose item is at
the front of the lower machine leaves the demux no room for that item while
another route has room. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option linter.unusedSimpArgs false

namespace Machines.Demux

/-! ## The source a route is stepped on -/

/-- A source of at most one item, as an outlet: it gives its item once. -/
def oneOutlet (T : Type) : Outlet (Option T) T where
  K := Nat
  rank := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩
  measure o := if o.isSome then 1 else 0
  give o x o' := x = o ∧ o' = none
  holds o := o ≠ none
  some_lt := by
    rintro o o' x ⟨rfl, rfl⟩
    simp
  some_holds := by
    rintro o o' x ⟨rfl, rfl⟩
    simp
  none_same := by
    rintro o o' ⟨rfl, rfl⟩
    simp

/-- The source a route is stepped on gives the one item it holds, shows it
where it sits before that, and drops it with `discard` as `next` does. -/
theorem one_refines (T : Type) :
    SourceRefines (endpoints.One.Insts.Fictionet_coreSource T) (oneOutlet T) (· = ·) := by
  refine ⟨?_, ready_default rfl rfl, ?_⟩
  · rintro s b rfl
    refine ⟨s, none, none, ?_, ⟨rfl, rfl⟩, rfl⟩
    cases s <;> rfl
  · rintro s b rfl
    refine ⟨s, none, ?_, rfl, ?_⟩
    · cases s <;> rfl
    · cases s <;> rfl

/-! ## One offer -/

section Offer

variable {P S M : Type} (src : Source S (stack.Up P))
  (sm : SM M (stack.Up P)) (rm : Room M (stack.Up P)) (wk : Wake M)

/-- What one offer did to a route: when `stepped`, the route was stepped
once on a source that holds `o` and nothing else; otherwise it is as it
was. -/
def Turn (m : M) (now : Time) (stepped : Bool) (o : Option (stack.Up P)) (m' : M) : Prop :=
  if stepped = true then
    ∃ r g, sm.step (endpoints.One.Insts.Fictionet_coreSource (stack.Up P)) m now o =
      ok (r, m', g)
  else m' = m

/-- Whether the inputs show an item the route has room for. -/
def shown (room : stack.Up P → Bool) (fo : Option (stack.Up P)) : Bool :=
  match fo with
  | some x => room x
  | none => false

/-- Whether an offer gives the route the item: the offer is of the route's
number, and the route has room for the item the inputs show. -/
def gives (n : U8) (prot : Option U8) (room : stack.Up P → Bool)
    (fo : Option (stack.Up P)) : Bool :=
  decide (prot = some n) && shown room fo

theorem fits_spec {m : M} {s : S} {fo : Option (stack.Up P)} (room : stack.Up P → Bool)
    (hroom : ∀ x, rm.room_for m x = ok (room x)) (hf : src.front s = ok fo) :
    stack.demux.fits rm src m s = ok (shown room fo) := by
  cases fo <;> simp [stack.demux.fits, shown, hf, hroom]

theorem claimed_spec (prot : Option U8) (n : U8) :
    (match prot with | none => ok false | some carried => ok (decide (carried = n)) :
      Result Bool) = ok (decide (prot = some n)) := by
  cases prot <;> simp

/-- One offer of the item the inputs show to the route that claims `n`. It
says whether the route claims the offered number. If the route claims it and
has room for the item, the item is moved out of the inputs and the route is
stepped on a source that holds it alone. Otherwise the inputs are as they
were, and the route is stepped, on a source that holds nothing, only when
its own work is waiting. -/
theorem offer_spec {n : U8} {m : M} {now : Time} {prot : Option U8} {s s₁ : S}
    {fo : Option (stack.Up P)} {w : Option Time} {d : Bool} (room : stack.Up P → Bool)
    (hroom : ∀ x, rm.room_for m x = ok (room x)) (hw : wk.wake m = ok w)
    (hd : Time.due w now = ok d)
    (hstep : ∀ o, ∃ r m' g,
      sm.step (endpoints.One.Insts.Fictionet_coreSource (stack.Up P)) m now o = ok (r, m', g))
    (hf : src.front s = ok fo) (hn : gives n prot room fo = true → src.next s = ok (fo, s₁)) :
    ∃ did m' s', stack.demux.offer sm rm wk src n m now prot s =
        ok (⟨decide (prot = some n), did⟩, m', s') ∧
      s' = (if gives n prot room fo then s₁ else s) ∧
      Turn sm m now (d || gives n prot room fo)
        (if gives n prot room fo then fo else none) m' := by
  have hfits := fits_spec src rm room hroom hf
  obtain ⟨r₁, m₁, g₁, e₁⟩ := hstep fo
  obtain ⟨r₀, m₀, g₀, e₀⟩ := hstep none
  cases hg : gives n prot room fo with
  | true =>
    have hnext := hn hg
    refine ⟨decide (r₁ = some now), m₁, s₁, ?_, by simp, ?_⟩
    · cases prot with
      | none => simp [gives] at hg
      | some c =>
        simp only [gives, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at hg
        obtain ⟨rfl, hs⟩ := hg
        simp [stack.demux.offer, hfits, hw, hd, hs, hnext, e₁, busy_spec]
    · simp only [Turn, Bool.or_true, ↓reduceIte]
      exact ⟨r₁, g₁, e₁⟩
  | false =>
    cases d with
    | true =>
      refine ⟨decide (r₀ = some now), m₀, s, ?_, by simp, ?_⟩
      · cases prot with
        | none => simp [stack.demux.offer, hfits, hw, hd, e₀, busy_spec]
        | some c =>
          by_cases hcn : c = n
          · subst hcn
            have hs : shown room fo = false := by simpa [gives] using hg
            simp [stack.demux.offer, hfits, hw, hd, hs, e₀, busy_spec]
          · simp [stack.demux.offer, hfits, hw, hd, hcn, e₀, busy_spec]
      · simp only [Turn, Bool.true_or, ↓reduceIte]
        exact ⟨r₀, g₀, e₀⟩
    | false =>
      refine ⟨false, m, s, ?_, by simp, by simp [Turn]⟩
      cases prot with
      | none => simp [stack.demux.offer, hfits, hw, hd]
      | some c =>
        by_cases hcn : c = n
        · subst hcn
          have hs : shown room fo = false := by simpa [gives] using hg
          simp [stack.demux.offer, hfits, hw, hd, hs]
        · simp [stack.demux.offer, hfits, hw, hd, hcn]

/-- An offer that does not give the route the item leaves the inputs as
they were, and steps the route on an empty source when its work is
waiting. -/
theorem offer_skip {n : U8} {m : M} {now : Time} {prot : Option U8} {s : S}
    {fo : Option (stack.Up P)} {w : Option Time} {d : Bool} (room : stack.Up P → Bool)
    (hroom : ∀ x, rm.room_for m x = ok (room x)) (hw : wk.wake m = ok w)
    (hd : Time.due w now = ok d)
    (hstep : ∀ o, ∃ r m' g,
      sm.step (endpoints.One.Insts.Fictionet_coreSource (stack.Up P)) m now o = ok (r, m', g))
    (hf : src.front s = ok fo) (hg : gives n prot room fo = false) :
    ∃ did m', stack.demux.offer sm rm wk src n m now prot s =
        ok (⟨decide (prot = some n), did⟩, m', s) ∧ Turn sm m now d none m' := by
  obtain ⟨did, m', s', e, es, t⟩ :=
    offer_spec src sm rm wk (s₁ := s) room hroom hw hd hstep hf (fun h => by
      rw [hg] at h
      cases h)
  rw [hg] at es t
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false] at es t
  subst es
  exact ⟨did, m', e, t⟩

/-- An offer that gives the route the item `x` the inputs show moves it out
of them, and steps the route on a source that holds `x` alone. -/
theorem offer_take {n : U8} {m : M} {now : Time} {prot : Option U8} {s s₁ : S}
    {x : stack.Up P} {w : Option Time} {d : Bool} (room : stack.Up P → Bool)
    (hroom : ∀ y, rm.room_for m y = ok (room y)) (hw : wk.wake m = ok w)
    (hd : Time.due w now = ok d)
    (hstep : ∀ o, ∃ r m' g,
      sm.step (endpoints.One.Insts.Fictionet_coreSource (stack.Up P)) m now o = ok (r, m', g))
    (hf : src.front s = ok (some x)) (hn : src.next s = ok (some x, s₁))
    (hg : gives n prot room (some x) = true) :
    ∃ did m', stack.demux.offer sm rm wk src n m now prot s =
        ok (⟨decide (prot = some n), did⟩, m', s₁) ∧ Turn sm m now true (some x) m' := by
  obtain ⟨did, m', s', e, es, t⟩ :=
    offer_spec src sm rm wk (s₁ := s₁) room hroom hw hd hstep hf (fun _ => hn)
  rw [hg] at es t
  simp only [↓reduceIte, Bool.or_true] at es t
  subst es
  exact ⟨did, m', e, t⟩

end Offer

/-! ## The step from below, after the routes' offer -/

/-- The demux's step from below is its routes' offer of the item the
inputs show, numbered `p`. When no route claims `p` and no number is held,
the item is then dropped from the inputs and `p` held; otherwise the inputs
are what the offer left. -/
theorem step_of_offer {P S R : Type} (rt : stack.demux.Routed P) (src : Source S (stack.Up P))
    (asc : stack.demux.Ascend R P) (wk : Wake R) (d : stack.demux.Demux R) {now : Time}
    {s s' s₀ : S} {p : U8} {pass : stack.demux.Pass} {t : R}
    (hc : stack.demux.carried rt src s = ok (some p))
    (ho : asc.offer src d.routes now (some p) s = ok (pass, t, s'))
    (hw : ∀ t, ∃ w, wk.wake t = ok w)
    (hd : (!pass.claimed && d.notice.isNone) = true → src.discard s' = ok s₀) :
    ∃ w, stack.demux.Demux.Insts.Fictionet_coreSMUp.step rt asc wk src d now s =
      ok (w, ⟨t, if (!pass.claimed && d.notice.isNone) = true then some p else d.notice,
          d.turn⟩,
        if (!pass.claimed && d.notice.isNone) = true then s₀ else s') := by
  obtain ⟨w, ew⟩ := hw t
  cases hcl : pass.claimed <;> cases hn : d.notice <;> cases hdid : pass.did <;>
    simp [stack.demux.Demux.Insts.Fictionet_coreSMUp.step, hc, ho, hcl, hn, hdid, ew,
      core.option.Option.is_some, core.option.Option.is_none, hd]

/-! ## Routes, in general

The routes of a demux are one route (`On`), two in a tuple, or three in a
tuple, and each member of a tuple may itself be routes, so any number of
routes nest. `Lawful` is what a set of routes does, stated once: which
numbers it claims, its room for an item, and what an offer does to it. The
item goes to the first route registered under its number when that route
has room for it, and to no other: in `turn`, a tuple hands the gift to the
first member that claims its number and to no other member (`Option.filter`
on disjoint conditions), and a single route is stepped on a source holding
the gift alone, or on an empty source when its own work is waiting.
`lawful_on`, `lawful_pair` and `lawful_triple` give it for every form of
routes, so it holds for every nesting. -/

/-- The number an offer names, when the routes claim it. -/
def claimedBy {R : Type} (claims : R → U8 → Bool) (r : R) : Option U8 → Bool
  | none => false
  | some p => claims r p

/-- Whether an offer of `fo`, under the number `prot`, gives the item to a
route: the routes claim the number, and the claiming route has room for
the item. -/
def givenBy {P R : Type} (claims : R → U8 → Bool) (roomOf : R → U8 → stack.Up P → Bool)
    (r : R) : Option U8 → Option (stack.Up P) → Bool
  | some p, some x => claims r p && roomOf r p x
  | _, _ => false

/-- The item an offer gives, with the number it was offered under. -/
def gift {P : Type} : Option U8 → Option (stack.Up P) → Option (U8 × stack.Up P)
  | some p, some x => some (p, x)
  | _, _ => none

/-- A set of routes `asc`, as it behaves. `claims r n`: a route registered
under `n` is in `r`. `roomOf r n x`: the room of the first such route for
`x`. `turn r now g r'`: one offer at `now` took the routes from `r` to `r'`
and gave them `g`, an item with the number it was offered under, or
nothing. An offer, from inputs that show `fo` and give it with `next`, says
whether the routes claim the offered number, moves the item out of the
inputs exactly when it gives it, and turns the routes. -/
structure Lawful {P R : Type} (asc : stack.demux.Ascend R P) where
  claims : R → U8 → Bool
  roomOf : R → U8 → stack.Up P → Bool
  turn : R → Time → Option (U8 × stack.Up P) → R → Prop
  room_for : ∀ r n x, asc.room_for r n x = ok (if claims r n then some (roomOf r n x) else none)
  offer : ∀ {S : Type} (src : Source S (stack.Up P)) (r : R) (now : Time) (prot : Option U8)
    (s s₁ : S) (fo : Option (stack.Up P)), src.front s = ok fo →
    (givenBy claims roomOf r prot fo = true →
      src.next s = ok (fo, s₁) ∧ ∃ fo₁, src.front s₁ = ok fo₁) →
    ∃ did r' s', asc.offer src r now prot s = ok (⟨claimedBy claims r prot, did⟩, r', s') ∧
      (givenBy claims roomOf r prot fo = true → s' = s₁) ∧
      (givenBy claims roomOf r prot fo = false → s' = s) ∧
      turn r now (if givenBy claims roomOf r prot fo then gift prot fo else none) r'

/-- Whether the wake `w` has come at `now` (`Due`). -/
def dueAt (w : Option Time) (now : Time) : Bool :=
  match w with
  | none => false
  | some t => decide (t ≤ now)

theorem dueAt_iff (w : Option Time) (now : Time) : dueAt w now = true ↔ Due w now := by
  cases w <;> simp [dueAt, Due]

theorem due_eq (w : Option Time) (now : Time) : Time.due w now = ok (dueAt w now) := by
  cases w <;> rfl

/-- One route, `On<N, M>`, whose room, wake and step always return, is
lawful. It claims `N`. It is stepped on a source holding the item it is
given alone, or, given nothing, on an empty source when its wake has come. -/
def lawful_on {P M : Type} (N : U8) (sm : SM M (stack.Up P)) (rm : Room M (stack.Up P))
    (wk : Wake M) (room : M → stack.Up P → Bool) (wake : M → Option Time)
    (hroom : ∀ m x, rm.room_for m x = ok (room m x)) (hwake : ∀ m, wk.wake m = ok (wake m))
    (hstep : ∀ m now o, ∃ r m' g,
      sm.step (endpoints.One.Insts.Fictionet_coreSource (stack.Up P)) m now o = ok (r, m', g)) :
    Lawful (stack.demux.On.Insts.Fictionet_coreStackDemuxAscend N sm rm wk) where
  claims _ n := decide (n = N)
  roomOf m _ x := room m x
  turn m now g m' := Turn sm m now (dueAt (wake m) now || g.isSome) (g.map Prod.snd) m'
  room_for m n x := by
    by_cases h : n = N <;>
      simp [stack.demux.On.Insts.Fictionet_coreStackDemuxAscend,
        stack.demux.On.Insts.Fictionet_coreStackDemuxAscend.room_for, h, hroom]
  offer := by
    intro S src m now prot s s₁ fo hf hn
    have same : ∀ fo', givenBy (fun (_ : M) n => decide (n = N)) (fun m _ x => room m x) m prot fo'
        = gives N prot (room m) fo' := by
      intro fo'
      cases prot <;> cases fo' <;> simp [givenBy, gives, shown]
    obtain ⟨did, m', s', e, es, t⟩ :=
      offer_spec src sm rm wk (n := N) (m := m) (now := now) (prot := prot) (s₁ := s₁) (fo := fo)
        (room m) (hroom m) (hwake m) (due_eq _ now) (hstep m now) hf
        (fun h => (hn (by rw [same]; exact h)).1)
    refine ⟨did, m', s', ?_, fun h => ?_, fun h => ?_, ?_⟩
    · simp only [stack.demux.On.Insts.Fictionet_coreStackDemuxAscend,
        stack.demux.On.Insts.Fictionet_coreStackDemuxAscend.offer, e, bind_tc_ok]
      cases prot <;> simp [claimedBy]
    · rw [same] at h
      rw [es, h]
      rfl
    · rw [same] at h
      rw [es, h]
      rfl
    · rw [same]
      cases hg : gives N prot (room m) fo with
      | true =>
        have hsome : ∃ p x, prot = some p ∧ fo = some x := by
          cases prot <;> cases fo <;> simp_all [gives, shown]
        obtain ⟨p, x, rfl, rfl⟩ := hsome
        simpa [hg, gift] using t
      | false => simpa [hg] using t

/-- An offer that gives the routes nothing leaves the inputs as they were. -/
theorem Lawful.skip {P R S : Type} {asc : stack.demux.Ascend R P} (L : Lawful asc)
    (src : Source S (stack.Up P)) (r : R) (now : Time) (prot : Option U8) (s : S)
    (fo : Option (stack.Up P)) (hf : src.front s = ok fo)
    (hg : givenBy L.claims L.roomOf r prot fo = false) :
    ∃ did r', asc.offer src r now prot s = ok (⟨claimedBy L.claims r prot, did⟩, r', s) ∧
      L.turn r now none r' := by
  obtain ⟨did, r', s', e, -, no, t⟩ := L.offer src r now prot s s fo hf (fun h => by
    rw [hg] at h
    cases h)
  rw [no hg] at e
  rw [hg] at t
  exact ⟨did, r', e, t⟩

/-- An offer that gives the routes the item moves it out of the inputs. -/
theorem Lawful.take {P R S : Type} {asc : stack.demux.Ascend R P} (L : Lawful asc)
    (src : Source S (stack.Up P)) (r : R) (now : Time) (p : U8) (s s₁ : S) (x : stack.Up P)
    (fo₁ : Option (stack.Up P)) (hf : src.front s = ok (some x))
    (hn : src.next s = ok (some x, s₁)) (hf₁ : src.front s₁ = ok fo₁)
    (hg : givenBy L.claims L.roomOf r (some p) (some x) = true) :
    ∃ did r', asc.offer src r now (some p) s = ok (⟨L.claims r p, did⟩, r', s₁) ∧
      L.turn r now (some (p, x)) r' := by
  obtain ⟨did, r', s', e, yes, -, t⟩ :=
    L.offer src r now (some p) s s₁ (some x) hf (fun _ => ⟨hn, fo₁, hf₁⟩)
  rw [yes hg] at e
  rw [hg] at t
  exact ⟨did, r', e, t⟩

/-- Two routes in a tuple are lawful when each is. The first claims a
number before the second: the gift goes to the first when it claims the
gift's number, and otherwise to the second. -/
def lawful_pair {P A B : Type} {asA : stack.demux.Ascend A P} {asB : stack.demux.Ascend B P}
    (LA : Lawful asA) (LB : Lawful asB) :
    Lawful (Pair.Insts.Fictionet_coreStackDemuxAscend asA asB) where
  claims r n := LA.claims r.1 n || LB.claims r.2 n
  roomOf r n x := if LA.claims r.1 n then LA.roomOf r.1 n x else LB.roomOf r.2 n x
  turn r now g r' :=
    LA.turn r.1 now (g.filter fun q => LA.claims r.1 q.1) r'.1 ∧
    LB.turn r.2 now (g.filter fun q => !LA.claims r.1 q.1) r'.2
  room_for r n x := by
    obtain ⟨a, b⟩ := r
    cases hA : LA.claims a n <;> cases hB : LB.claims b n <;>
      simp [Pair.Insts.Fictionet_coreStackDemuxAscend.room_for, LA.room_for, LB.room_for, hA, hB]
  offer := by
    intro S src r now prot s s₁ fo hf hn
    obtain ⟨a, b⟩ := r
    cases prot with
    | none =>
      obtain ⟨dA, a', eA, tA⟩ := LA.skip src a now none s fo hf rfl
      obtain ⟨dB, b', eB, tB⟩ := LB.skip src b now none s fo hf rfl
      refine ⟨dA || dB, (a', b'), s, ?_, ?_, ?_, ?_⟩
      · simp [Pair.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, stack.demux.after,
          stack.demux.Pass.or, claimedBy]
      · intro h; simp [givenBy] at h
      · intro _; rfl
      · simp only [givenBy, Bool.false_eq_true, ↓reduceIte, Option.filter_none]
        exact ⟨tA, tB⟩
    | some p =>
      cases hA : LA.claims a p with
      | true =>
        cases fo with
        | none =>
          obtain ⟨dA, a', eA, tA⟩ := LA.skip src a now (some p) s none hf rfl
          obtain ⟨dB, b', eB, tB⟩ := LB.skip src b now none s none hf rfl
          refine ⟨dA || dB, (a', b'), s, ?_, ?_, ?_, ?_⟩
          · simp [Pair.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, stack.demux.after,
              stack.demux.Pass.or, claimedBy, hA]
          · intro h; simp [givenBy] at h
          · intro _; rfl
          · simp only [givenBy, Bool.false_eq_true, ↓reduceIte, Option.filter_none]
            exact ⟨tA, tB⟩
        | some x =>
          cases hr : LA.roomOf a p x with
          | true =>
            -- The first claims the number and has room: it takes the item.
            obtain ⟨hn', fo₁, hf₁⟩ := hn (by simp [givenBy, hA, hr])
            obtain ⟨dA, a', eA, tA⟩ :=
              LA.take src a now p s s₁ x fo₁ hf hn' hf₁ (by simp [givenBy, hA, hr])
            obtain ⟨dB, b', eB, tB⟩ := LB.skip src b now none s₁ fo₁ hf₁ rfl
            refine ⟨dA || dB, (a', b'), s₁, ?_, ?_, ?_, ?_⟩
            · simp [Pair.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, stack.demux.after,
                stack.demux.Pass.or, claimedBy, hA]
            · intro _; rfl
            · intro h; simp [givenBy, hA, hr] at h
            · simp only [givenBy, gift, hA, hr, Bool.and_self, ↓reduceIte]
              exact ⟨by simpa [Option.filter, hA] using tA, by simpa [Option.filter, hA] using tB⟩
          | false =>
            -- The first claims the number and has no room: the item stays.
            obtain ⟨dA, a', eA, tA⟩ :=
              LA.skip src a now (some p) s (some x) hf (by simp [givenBy, hA, hr])
            obtain ⟨dB, b', eB, tB⟩ := LB.skip src b now none s (some x) hf rfl
            refine ⟨dA || dB, (a', b'), s, ?_, ?_, ?_, ?_⟩
            · simp [Pair.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, stack.demux.after,
                stack.demux.Pass.or, claimedBy, hA]
            · intro h; simp [givenBy, hA, hr] at h
            · intro _; rfl
            · simp only [givenBy, hA, hr, Bool.or_false, Bool.true_or, Bool.and_false,
                ↓reduceIte, Bool.false_eq_true, Option.filter_none]
              exact ⟨tA, tB⟩
      | false =>
        -- The first does not claim the number: the second is offered it.
        obtain ⟨dA, a', eA, tA⟩ := LA.skip src a now (some p) s fo hf (by
          cases fo <;> simp [givenBy, hA])
        have same : givenBy (fun r n => LA.claims r.1 n || LB.claims r.2 n)
            (fun r n x => if LA.claims r.1 n then LA.roomOf r.1 n x else LB.roomOf r.2 n x)
            (a, b) (some p) fo = givenBy LB.claims LB.roomOf b (some p) fo := by
          cases fo <;> simp [givenBy, hA]
        obtain ⟨dB, b', s', eB, yB, nB, tB⟩ :=
          LB.offer src b now (some p) s s₁ fo hf (fun h => hn (by rw [same]; exact h))
        refine ⟨dA || dB, (a', b'), s', ?_, ?_, ?_, ?_⟩
        · simp [Pair.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, stack.demux.after,
            stack.demux.Pass.or, claimedBy, hA]
        · intro h; exact yB (by rw [← same]; exact h)
        · intro h; exact nB (by rw [← same]; exact h)
        · rw [same]
          cases hg : givenBy LB.claims LB.roomOf b (some p) fo with
          | false =>
            simp only [hg, Bool.false_eq_true, ↓reduceIte, Option.filter_none] at tB ⊢
            exact ⟨tA, tB⟩
          | true =>
            simp only [hg, ↓reduceIte] at tB ⊢
            cases fo with
            | none => simp [givenBy] at hg
            | some x =>
              simp only [gift] at tB ⊢
              exact ⟨by simpa [Option.filter, hA] using tA, by simpa [Option.filter, hA] using tB⟩

/-- Three routes in a tuple are lawful when each is. They claim a number in
their order: the gift goes to the first that claims its number, and to no
other. -/
def lawful_triple {P A B C : Type} {asA : stack.demux.Ascend A P}
    {asB : stack.demux.Ascend B P} {asC : stack.demux.Ascend C P}
    (LA : Lawful asA) (LB : Lawful asB) (LC : Lawful asC) :
    Lawful (TupleABC.Insts.Fictionet_coreStackDemuxAscend asA asB asC) where
  claims r n := LA.claims r.1 n || LB.claims r.2.1 n || LC.claims r.2.2 n
  roomOf r n x :=
    if LA.claims r.1 n then LA.roomOf r.1 n x
    else if LB.claims r.2.1 n then LB.roomOf r.2.1 n x else LC.roomOf r.2.2 n x
  turn r now g r' :=
    LA.turn r.1 now (g.filter fun q => LA.claims r.1 q.1) r'.1 ∧
    LB.turn r.2.1 now (g.filter fun q => !LA.claims r.1 q.1 && LB.claims r.2.1 q.1) r'.2.1 ∧
    LC.turn r.2.2 now (g.filter fun q => !LA.claims r.1 q.1 && !LB.claims r.2.1 q.1) r'.2.2
  room_for r n x := by
    obtain ⟨a, b, c⟩ := r
    cases hA : LA.claims a n <;> cases hB : LB.claims b n <;> cases hC : LC.claims c n <;>
      simp [TupleABC.Insts.Fictionet_coreStackDemuxAscend.room_for, LA.room_for, LB.room_for,
        LC.room_for, hA, hB, hC]
  offer := by
    intro S src r now prot s s₁ fo hf hn
    obtain ⟨a, b, c⟩ := r
    cases prot with
    | none =>
      obtain ⟨dA, a', eA, tA⟩ := LA.skip src a now none s fo hf rfl
      obtain ⟨dB, b', eB, tB⟩ := LB.skip src b now none s fo hf rfl
      obtain ⟨dC, c', eC, tC⟩ := LC.skip src c now none s fo hf rfl
      refine ⟨dA || dB || dC, (a', b', c'), s, ?_, ?_, ?_, ?_⟩
      · simp [TupleABC.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, eC,
          stack.demux.after, stack.demux.Pass.or, claimedBy]
      · intro h; simp [givenBy] at h
      · intro _; rfl
      · simp only [givenBy, Bool.false_eq_true, ↓reduceIte, Option.filter_none]
        exact ⟨tA, tB, tC⟩
    | some p =>
      cases hA : LA.claims a p with
      | true =>
        cases fo with
        | none =>
          obtain ⟨dA, a', eA, tA⟩ := LA.skip src a now (some p) s none hf rfl
          obtain ⟨dB, b', eB, tB⟩ := LB.skip src b now none s none hf rfl
          obtain ⟨dC, c', eC, tC⟩ := LC.skip src c now none s none hf rfl
          refine ⟨dA || dB || dC, (a', b', c'), s, ?_, ?_, ?_, ?_⟩
          · simp [TupleABC.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, eC,
              stack.demux.after, stack.demux.Pass.or, claimedBy, hA]
          · intro h; simp [givenBy] at h
          · intro _; rfl
          · simp only [givenBy, Bool.false_eq_true, ↓reduceIte, Option.filter_none]
            exact ⟨tA, tB, tC⟩
        | some x =>
          cases hr : LA.roomOf a p x with
          | true =>
            obtain ⟨hn', fo₁, hf₁⟩ := hn (by simp [givenBy, hA, hr])
            obtain ⟨dA, a', eA, tA⟩ :=
              LA.take src a now p s s₁ x fo₁ hf hn' hf₁ (by simp [givenBy, hA, hr])
            obtain ⟨dB, b', eB, tB⟩ := LB.skip src b now none s₁ fo₁ hf₁ rfl
            obtain ⟨dC, c', eC, tC⟩ := LC.skip src c now none s₁ fo₁ hf₁ rfl
            refine ⟨dA || dB || dC, (a', b', c'), s₁, ?_, ?_, ?_, ?_⟩
            · simp [TupleABC.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, eC,
                stack.demux.after, stack.demux.Pass.or, claimedBy, hA]
            · intro _; rfl
            · intro h; simp [givenBy, hA, hr] at h
            · simp only [givenBy, gift, hA, hr, Bool.true_or, Bool.and_self, ↓reduceIte]
              exact ⟨by simpa [Option.filter, hA] using tA, by simpa [Option.filter, hA] using tB,
                by simpa [Option.filter, hA] using tC⟩
          | false =>
            obtain ⟨dA, a', eA, tA⟩ :=
              LA.skip src a now (some p) s (some x) hf (by simp [givenBy, hA, hr])
            obtain ⟨dB, b', eB, tB⟩ := LB.skip src b now none s (some x) hf rfl
            obtain ⟨dC, c', eC, tC⟩ := LC.skip src c now none s (some x) hf rfl
            refine ⟨dA || dB || dC, (a', b', c'), s, ?_, ?_, ?_, ?_⟩
            · simp [TupleABC.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, eC,
                stack.demux.after, stack.demux.Pass.or, claimedBy, hA]
            · intro h; simp [givenBy, hA, hr] at h
            · intro _; rfl
            · simp only [givenBy, hA, hr, Bool.true_or, ↓reduceIte, Bool.and_false,
                Bool.false_eq_true, Option.filter_none]
              exact ⟨tA, tB, tC⟩
      | false =>
        obtain ⟨dA, a', eA, tA⟩ := LA.skip src a now (some p) s fo hf (by
          cases fo <;> simp [givenBy, hA])
        cases hB : LB.claims b p with
        | true =>
          cases fo with
          | none =>
            obtain ⟨dB, b', eB, tB⟩ := LB.skip src b now (some p) s none hf rfl
            obtain ⟨dC, c', eC, tC⟩ := LC.skip src c now none s none hf rfl
            refine ⟨dA || dB || dC, (a', b', c'), s, ?_, ?_, ?_, ?_⟩
            · simp [TupleABC.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, eC,
                stack.demux.after, stack.demux.Pass.or, claimedBy, hA, hB]
            · intro h; simp [givenBy] at h
            · intro _; rfl
            · simp only [givenBy, Bool.false_eq_true, ↓reduceIte, Option.filter_none]
              exact ⟨tA, tB, tC⟩
          | some x =>
            cases hr : LB.roomOf b p x with
            | true =>
              obtain ⟨hn', fo₁, hf₁⟩ := hn (by simp [givenBy, hA, hB, hr])
              obtain ⟨dB, b', eB, tB⟩ :=
                LB.take src b now p s s₁ x fo₁ hf hn' hf₁ (by simp [givenBy, hB, hr])
              obtain ⟨dC, c', eC, tC⟩ := LC.skip src c now none s₁ fo₁ hf₁ rfl
              refine ⟨dA || dB || dC, (a', b', c'), s₁, ?_, ?_, ?_, ?_⟩
              · simp [TupleABC.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, eC,
                  stack.demux.after, stack.demux.Pass.or, claimedBy, hA, hB]
              · intro _; rfl
              · intro h; simp [givenBy, hA, hB, hr] at h
              · simp only [givenBy, gift, hA, hB, hr, Bool.false_or, Bool.true_or,
                  Bool.and_self, ↓reduceIte, Bool.false_eq_true]
                exact ⟨by simpa [Option.filter, hA] using tA,
                  by simpa [Option.filter, hA, hB] using tB,
                  by simpa [Option.filter, hA, hB] using tC⟩
            | false =>
              obtain ⟨dB, b', eB, tB⟩ :=
                LB.skip src b now (some p) s (some x) hf (by simp [givenBy, hB, hr])
              obtain ⟨dC, c', eC, tC⟩ := LC.skip src c now none s (some x) hf rfl
              refine ⟨dA || dB || dC, (a', b', c'), s, ?_, ?_, ?_, ?_⟩
              · simp [TupleABC.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, eC,
                  stack.demux.after, stack.demux.Pass.or, claimedBy, hA, hB]
              · intro h; simp [givenBy, hA, hB, hr] at h
              · intro _; rfl
              · simp only [givenBy, hA, hB, hr, Bool.false_or, Bool.true_or, Bool.false_eq_true,
                  ↓reduceIte, Bool.and_false, Option.filter_none]
                exact ⟨tA, tB, tC⟩
        | false =>
          -- Neither the first nor the second claims the number: the third
          -- is offered it.
          obtain ⟨dB, b', eB, tB⟩ := LB.skip src b now (some p) s fo hf (by
            cases fo <;> simp [givenBy, hB])
          have same : givenBy
              (fun r n => LA.claims r.1 n || LB.claims r.2.1 n || LC.claims r.2.2 n)
              (fun r n x => if LA.claims r.1 n then LA.roomOf r.1 n x
                else if LB.claims r.2.1 n then LB.roomOf r.2.1 n x else LC.roomOf r.2.2 n x)
              (a, b, c) (some p) fo = givenBy LC.claims LC.roomOf c (some p) fo := by
            cases fo <;> simp [givenBy, hA, hB]
          obtain ⟨dC, c', s', eC, yC, nC, tC⟩ :=
            LC.offer src c now (some p) s s₁ fo hf (fun h => hn (by rw [same]; exact h))
          refine ⟨dA || dB || dC, (a', b', c'), s', ?_, ?_, ?_, ?_⟩
          · simp [TupleABC.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, eC,
              stack.demux.after, stack.demux.Pass.or, claimedBy, hA, hB]
          · intro h; exact yC (by rw [← same]; exact h)
          · intro h; exact nC (by rw [← same]; exact h)
          · rw [same]
            cases hg : givenBy LC.claims LC.roomOf c (some p) fo with
            | false =>
              simp only [hg, Bool.false_eq_true, ↓reduceIte, Option.filter_none] at tC ⊢
              exact ⟨tA, tB, tC⟩
            | true =>
              simp only [hg, ↓reduceIte] at tC ⊢
              cases fo with
              | none => simp [givenBy] at hg
              | some x =>
                simp only [gift] at tC ⊢
                exact ⟨by simpa [Option.filter, hA] using tA,
                  by simpa [Option.filter, hA, hB] using tB,
                  by simpa [Option.filter, hA, hB] using tC⟩

/-- In a pair of routes the gift goes to one member and to no other: when
the first is given it, the second is given nothing. -/
theorem gift_once {α : Type} (g : Option α) (c : α → Bool) (h : (g.filter c).isSome = true) :
    g.filter (fun q => !c q) = none := by
  cases g with
  | none => rfl
  | some q =>
    cases hc : c q
    · simp [Option.filter, hc] at h
    · simp [Option.filter, hc]

/-! ## The demux over any lawful routes -/

/-- The step from below of `Demux<R>` over lawful routes, when the lower
machine shows an item `x` numbered `p` and `next` gives that item, as a
lawful source's does. The routes are offered `x` under `p` and turn as
`Lawful.turn` says: the first route registered under `p` is given `x` when
it has room for it, and no other route is. Given, `x` leaves the lower
machine. When no route is registered under `p` and no number is held, `x`
is dropped and `p` held as the notice. Otherwise `x` stays where it is. -/
theorem step_spec {P S R : Type} (rt : stack.demux.Routed P) (src : Source S (stack.Up P))
    {asc : stack.demux.Ascend R P} (L : Lawful asc) (wk : Wake R) {r : R}
    {notice : Option U8} {turn : Usize} {now : Time} {s s₁ s₀ : S} {x : stack.Up P} {p : U8}
    {fo₁ : Option (stack.Up P)}
    (hf : src.front s = ok (some x)) (hp : rt.protocol x = ok p)
    (hn : src.next s = ok (some x, s₁)) (hf₁ : src.front s₁ = ok fo₁)
    (hdiscard : src.discard s = ok s₀) (hwake : ∀ t, ∃ w, wk.wake t = ok w) :
    ∃ w r' notice' s',
      stack.demux.Demux.Insts.Fictionet_coreSMUp.step rt asc wk src ⟨r, notice, turn⟩ now s =
        ok (w, ⟨r', notice', turn⟩, s') ∧
      L.turn r now (if L.claims r p && L.roomOf r p x then some (p, x) else none) r' ∧
      ((L.claims r p && L.roomOf r p x) = true → s' = s₁ ∧ notice' = notice) ∧
      (L.claims r p = false → notice = none → s' = s₀ ∧ notice' = some p) ∧
      ((L.claims r p && L.roomOf r p x) = false → (L.claims r p = true ∨ notice ≠ none) →
        s' = s ∧ notice' = notice) := by
  have hc : stack.demux.carried rt src s = ok (some p) := by
    simp [stack.demux.carried, hf, hp]
  obtain ⟨did, r', s', e, yes, no, t⟩ :=
    L.offer src r now (some p) s s₁ (some x) hf (fun _ => ⟨hn, fo₁, hf₁⟩)
  have g : givenBy L.claims L.roomOf r (some p) (some x) = (L.claims r p && L.roomOf r p x) :=
    rfl
  rw [g] at yes no t
  simp only [gift] at t
  obtain ⟨w, ew⟩ := step_of_offer rt src asc wk ⟨r, notice, turn⟩ (now := now) (s' := s')
    (s₀ := s₀) (pass := ⟨claimedBy L.claims r (some p), did⟩) (t := r') hc e hwake
    (fun h => by
      have hcl : L.claims r p = false := (by simpa [claimedBy] using h : _ ∧ _).1
      rw [no (by simp [hcl])]
      exact hdiscard)
  refine ⟨w, r', _, _, ew, t, fun h => ?_, fun hcl hno => ?_, fun h k => ?_⟩
  · have hcl : L.claims r p = true := by simp_all
    exact ⟨by simp [claimedBy, hcl, yes h], by simp [claimedBy, hcl]⟩
  · subst hno
    exact ⟨by simp [claimedBy, hcl], by simp [claimedBy, hcl]⟩
  · rcases k with hcl | hno
    · exact ⟨by simp [claimedBy, hcl, no h], by simp [claimedBy, hcl]⟩
    · cases hcl : L.claims r p
      · cases notice with
        | none => exact absurd rfl hno
        | some q => exact ⟨by simp [claimedBy, hcl, no h], by simp [claimedBy, hcl]⟩
      · exact ⟨by simp [claimedBy, hcl, no h], by simp [claimedBy, hcl]⟩

/-- The room question, for an item `x` numbered `p`, is the room of the
first route registered under `p`, and no other route is asked; when no route
is, it is whether the notice slot is empty. -/
theorem room_for_spec {P R : Type} (rt : stack.demux.Routed P) {asc : stack.demux.Ascend R P}
    (L : Lawful asc) {r : R} {notice : Option U8} {turn : Usize} {x : stack.Up P} {p : U8}
    (hp : rt.protocol x = ok p) :
    stack.demux.Demux.Insts.Fictionet_coreRoomUp.room_for rt asc ⟨r, notice, turn⟩ x =
      ok (if L.claims r p then L.roomOf r p x else notice.isNone) := by
  cases h : L.claims r p <;>
    simp [stack.demux.Demux.Insts.Fictionet_coreRoomUp.room_for, hp, L.room_for, h,
      core.option.Option.is_none]

/-- A demux that holds a number gives it down next, as `Unclaimed`, whatever
its routes are, and then holds none. -/
theorem unclaimed_given {R T : Type} (routes : stack.demux.Descend R T) {r : R} {p : U8}
    {turn : Usize} :
    stack.demux.Demux.Insts.Fictionet_coreSourceDownOutgoing.next routes
        { routes := r, notice := some p, turn } =
      ok (some (stack.demux.Outgoing.Unclaimed p), { routes := r, notice := none, turn }) := by
  simp [stack.demux.Demux.Insts.Fictionet_coreSourceDownOutgoing.next]

end Machines.Demux

#print axioms Machines.Demux.one_refines
#print axioms Machines.Demux.offer_spec
#print axioms Machines.Demux.step_of_offer
#print axioms Machines.Demux.lawful_on
#print axioms Machines.Demux.lawful_pair
#print axioms Machines.Demux.lawful_triple
#print axioms Machines.Demux.gift_once
#print axioms Machines.Demux.step_spec
#print axioms Machines.Demux.room_for_spec
#print axioms Machines.Demux.unclaimed_given
