module
public import FictionetCore
public import Machine
@[expose] public section

/-! A translated two-way machine refines its spec (`Refines`): both of its
steps, both of its outputs, its room, held outputs and wake. Every state a
world can bring a refining machine to is one its spec reaches
(`Refines.reach`). -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines

/-! ## Refinement -/

/-- From `s`, translated `next` calls give the items `xs`, one each, in
order, and end at `s'`. -/
inductive Pulls {S T : Type} (src : Source S T) : S → List T → S → Prop
  | nil (s : S) : Pulls src s [] s
  | cons {s s₁ s₂ : S} {x : T} {xs : List T} :
      src.next s = ok (some x, s₁) → Pulls src s₁ xs s₂ → Pulls src s (x :: xs) s₂

/-- A translated source meets an outlet: every pull is one the outlet
allows, and the items `ready` shows are the ones the translated pulls give.
For every prefix `ready` shows, that many `next` calls from the same state
give exactly its items, and `skip` ends at the very state they end at. So a
taker sees the same items, and leaves the same source, whether it reads a
batch or pulls one item at a time. The outlet's choice stays free until an
item is shown. `front` shows, where it sits, the very item `next` would
give, and `discard` ends at the very state `next` ends at: a taker that
reads its item in place and has it dropped sees and leaves what a taker
that moves the item out does. -/
structure SourceRefines {S B T : Type} (src : Source S T) (O : Outlet B T)
    (R : S → B → Prop) : Prop where
  next : ∀ s b, R s b → ∃ o s' b', src.next s = ok (o, s') ∧ O.give b o b' ∧ R s' b'
  ready : ∀ s b, R s b → ∃ sl, src.ready s = ok sl ∧
    ∀ n : Usize, n.val ≤ sl.val.length → ∃ s', src.skip s n = ok s' ∧
      Pulls src s (sl.val.take n.val) s'
  front : ∀ s b, R s b → ∃ o s',
    src.front s = ok o ∧ src.discard s = ok s' ∧ src.next s = ok (o, s')

/-- Reading an item in place and dropping it is a pull the outlet allows. -/
theorem SourceRefines.shows {S B T : Type} {src : Source S T} {O : Outlet B T}
    {R : S → B → Prop} (h : SourceRefines src O R) {s : S} {b : B} (r : R s b) :
    ∃ o s' b', src.front s = ok o ∧ src.discard s = ok s' ∧ O.give b o b' ∧ R s' b' := by
  obtain ⟨o, s', ef, ed, en⟩ := h.front s b r
  obtain ⟨o', s'', b', en', g, r'⟩ := h.next s b r
  rw [en] at en'
  simp only [ok.injEq, Prod.mk.injEq] at en'
  obtain ⟨rfl, rfl⟩ := en'
  exact ⟨o, s', b', ef, ed, g, r'⟩

/-- A source that meets its outlet, where the outlet fits a room, gives an
item that room takes. -/
theorem SourceRefines.fits_room {S B T : Type} {src : Source S T} {O : Outlet B T}
    {R : S → B → Prop} (h : SourceRefines src O R) {s : S} {b : B} (r : R s b)
    {room : T → Prop} (fit : O.fits b room) : ∃ x, room x := by
  obtain ⟨o, -, b', -, g, -⟩ := h.next s b r
  obtain ⟨x, rfl⟩ := O.holds_some fit.1 g
  exact ⟨x, fit.2 x b' g⟩

/-- Translated pulls from a source that meets an outlet are pulls the
outlet allows. -/
theorem SourceRefines.pulls {S B T : Type} {src : Source S T} {O : Outlet B T}
    {R : S → B → Prop} (h : SourceRefines src O R) {s s' : S} {xs : List T}
    (p : Pulls src s xs s') {b : B} (r : R s b) : ∃ b', Gives O.give b xs b' ∧ R s' b' := by
  induction p generalizing b with
  | nil => exact ⟨b, Gives.nil _, r⟩
  | cons e _ ih =>
    obtain ⟨o, s₁, b₁, e', g, r₁⟩ := h.next _ b r
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨b', gs, r'⟩ := ih r₁
    exact ⟨b', Gives.some g gs, r'⟩

/-- A skip of what `ready` shows is pulls the outlet allows. -/
theorem SourceRefines.skips {S B T : Type} {src : Source S T} {O : Outlet B T}
    {R : S → B → Prop} (h : SourceRefines src O R) {s : S} {b : B} (r : R s b) :
    ∃ sl, src.ready s = ok sl ∧ ∀ n : Usize, n.val ≤ sl.val.length → ∃ s' b',
      src.skip s n = ok s' ∧ Gives O.give b (sl.val.take n.val) b' ∧ R s' b' := by
  obtain ⟨sl, e, k⟩ := h.ready s b r
  refine ⟨sl, e, fun n hn => ?_⟩
  obtain ⟨s', e', p⟩ := k n hn
  obtain ⟨b', g, r'⟩ := h.pulls p r
  exact ⟨s', b', e', g, r'⟩

/-- A translated `holds` says whether the outlet holds an item. -/
def HoldsRefines {S B T : Type} (hd : Holds S T) (O : Outlet B T) (R : S → B → Prop) : Prop :=
  ∀ s b, R s b → ∃ r, hd.holds s = ok r ∧ (r = true ↔ O.holds b)

/-- A translated room meets the spec's. `room_for` with an item says whether
the spec has room for that item. `room`, the answer for an item the taker
is not shown, says yes only when the spec has room for every item. -/
structure RoomRefines {S A T : Type} (rm : Room S T) (room : A → T → Prop) (R : S → A → Prop) :
    Prop where
  room_for : ∀ s a x, R s a → ∃ r, rm.room_for s x = ok r ∧ (r = true ↔ room a x)
  room : ∀ s a, R s a → ∃ r, rm.room s = ok r ∧ (r = true → ∀ x, room a x)

/-- A translated room whose `room_for` is `room` meets a spec whose room
does not look at the item, when `room` says whether the spec has room. -/
theorem RoomRefines.of_room {S A T : Type} {rm : Room S T} {room : A → Prop}
    {R : S → A → Prop} (hd : ∀ s x, rm.room_for s x = rm.room s)
    (h : ∀ s a, R s a → ∃ r, rm.room s = ok r ∧ (r = true ↔ room a)) :
    RoomRefines rm (fun a _ => room a) R where
  room_for s a x r := by
    rw [hd]
    exact h s a r
  room s a r := by
    obtain ⟨b, e, k⟩ := h s a r
    exact ⟨b, e, fun yes _ => k.mp yes⟩

/-- A translated `wake` is the spec's wake. -/
def WakeRefines {S A : Type} (wk : Wake S) (wake : A → Option U64) (R : S → A → Prop) : Prop :=
  ∀ s a, R s a → wk.wake s = ok (wake a)

/-- A translated step meets a spec's step. From any source that meets its
outlet, and any state the invariant holds in, the step returns, takes `xs`
from the source in order, and is the spec's step on `xs`. The spec's flag is
whether the step answered `now`. When the source holds an item and the
machine has room for the item it would be given, it takes at least one. An
answer other than `now` is the spec's wake. -/
def StepRefines {S A In : Type} (sm : SM S In)
    (take : A → U64 → List In → Bool → A → Prop) (room : A → In → Prop)
    (wake : A → Option U64) (Inv : A → Prop) (R : S → A → Prop) : Prop :=
  ∀ {I B : Type} (src : Source I In) (O : Outlet B In) (Rs : I → B → Prop),
    SourceRefines src O Rs → ∀ (now : Time) s a i b, R s a → Inv a → Rs i b →
    ∃ w s' i' xs a' b', sm.step src s now i = ok (w, s', i') ∧
      Gives O.give b xs b' ∧ Rs i' b' ∧ take a now xs (decide (w = some now)) a' ∧ R s' a' ∧
      (O.fits b (room a) → xs ≠ []) ∧ (w ≠ some now → w = wake a')

/-- The translated instances that make a type a two-way machine: its two
steps, its two outputs, and what a neighbor reads before it steps it or
pulls from it. -/
structure Layer (S B U W D : Type) where
  below : SM S (stack.Up B)
  above : SM S (stack.Down W)
  up : Source S (stack.Up U)
  down : Source S (stack.Down D)
  roomBelow : Room S (stack.Up B)
  roomAbove : Room S (stack.Down W)
  holdsUp : Holds S (stack.Up U)
  holdsDown : Holds S (stack.Down D)
  wake : Wake S

/-- A translated two-way machine refines its spec: both of its steps, both
of its outputs, and its room, held outputs and wake. -/
structure Refines {S A B U W D : Type} (m : Layer S B U W D) (Sp : Spec A B U W D)
    (R : S → A → Prop) : Prop where
  below : StepRefines m.below Sp.takeBelow Sp.roomBelow Sp.wake Sp.Inv R
  above : StepRefines m.above Sp.takeAbove Sp.roomAbove Sp.wake Sp.Inv R
  up : SourceRefines m.up Sp.up R
  down : SourceRefines m.down Sp.down R
  roomBelow : RoomRefines m.roomBelow Sp.roomBelow R
  roomAbove : RoomRefines m.roomAbove Sp.roomAbove R
  holdsUp : HoldsRefines m.holdsUp Sp.up R
  holdsDown : HoldsRefines m.holdsDown Sp.down R
  wake : WakeRefines m.wake Sp.wake R

/-! ## The translated functions -/

theorem busy_spec (w : Option Time) (now : Time) :
    stack.busy w now = ok (decide (w = some now)) := by
  cases w <;> simp [stack.busy]

theorem due_spec (w : Option Time) (now : Time) :
    ∃ r, Time.due w now = ok r ∧ (r = true ↔ Due w now) := by
  cases w with
  | none => exact ⟨false, rfl, by simp [Due]⟩
  | some t => exact ⟨_, rfl, by simp [Due]⟩

theorem earliest_spec (a b : Option Time) : Time.earliest a b = ok (earliest a b) := by
  unfold Time.earliest
  cases a with
  | none => rfl
  | some x =>
    cases b with
    | none => rfl
    | some y => by_cases h : x ≤ y <;> simp [earliest, h]

section Reads

variable {Gv M B A T : Type} {hd : Holds Gv T} {src : Source Gv T} {rm : Room M T}
  {O : Outlet B T} {room : A → T → Prop}
  {Rg : Gv → B → Prop} {Rm : M → A → Prop}

/-- `offers`: the giver holds an item, and the taker has room for the item
the giver shows. With a room that is the same for every item the giver may
give next, that is the giver fitting the taker. -/
theorem offers_spec (hs : SourceRefines src O Rg) (hh : HoldsRefines hd O Rg)
    (hr : RoomRefines rm room Rm) (gv : Gv) (b : B) (m : M) (a : A) (rg : Rg gv b)
    (rma : Rm m a) (he : O.Even b (room a)) :
    ∃ r, stack.over.offers hd src rm gv m = ok r ∧ (r = true ↔ O.fits b (room a)) := by
  obtain ⟨r₁, e₁, h₁⟩ := hh gv b rg
  cases r₁ with
  | false =>
    refine ⟨false, by simp [stack.over.offers, e₁], ?_⟩
    constructor
    · intro h
      cases h
    · rintro ⟨hb, -⟩
      exact h₁.mpr hb
  | true =>
    obtain ⟨o, -, b', ef, -, gb, -⟩ := hs.shows rg
    obtain ⟨x, rfl⟩ := O.holds_some (h₁.mp rfl) gb
    obtain ⟨r₂, e₂, h₂⟩ := hr.room_for m a x rma
    refine ⟨r₂, by simp [stack.over.offers, e₁, ef, e₂], ?_⟩
    rw [h₂]
    exact (he.fits_iff gb).symm

end Reads

/-- No octets: the two empty pieces. -/
def noOctets : Slice U8 × Slice U8 :=
  (Array.to_slice (Std.Array.empty U8), Array.to_slice (Std.Array.empty U8))

/-- A source that keeps no octets shows none beside its items. -/
theorem octets_default {S : Type} (T : Type) (s : S) :
    Source.octets.default T s = ok noOctets := by
  simp [Source.octets.default, noOctets, lift]

/-- A default `ready` shows nothing, so it agrees with its own pulls. -/
theorem ready_default {S B T : Type} {src : Source S T} {Rs : S → B → Prop}
    (hr : src.ready = Source.ready.default T) (hk : src.skip = Source.skip.default T)
    (s : S) (b : B) (_ : Rs s b) :
    ∃ sl, src.ready s = ok sl ∧
      ∀ n : Usize, n.val ≤ sl.val.length → ∃ s', src.skip s n = ok s' ∧
        Pulls src s (sl.val.take n.val) s' := by
  refine ⟨_, by rw [hr]; rfl, fun n hn => ⟨s, by rw [hk]; rfl, ?_⟩⟩
  simp [Array.to_slice] at hn
  simp [hn]
  exact Pulls.nil _


/-! ## Runs

What a world can do to a machine, and that every state it reaches is one
the spec reaches. -/

/-- The states a machine reaches from `s` by steps from below and from above
on sources that meet an outlet, and by pulls, skips and discards of its
outputs. -/
inductive Reach {S B U W D : Type} (m : Layer S B U W D) : S → S → Prop
  | start (s : S) : Reach m s s
  | fromBelow {s s₁ s₂ : S} {I Bs : Type} {now : Time} {w : Option Time} {i i' : I}
      (src : Source I (stack.Up B)) (O : Outlet Bs B) (Rs : I → Bs → Prop) (b : Bs) :
      Reach m s s₁ → SourceRefines src O Rs → Rs i b →
      m.below.step src s₁ now i = ok (w, s₂, i') → Reach m s s₂
  | fromAbove {s s₁ s₂ : S} {I Bs : Type} {now : Time} {w : Option Time} {i i' : I}
      (src : Source I (stack.Down W)) (O : Outlet Bs W) (Rs : I → Bs → Prop) (b : Bs) :
      Reach m s s₁ → SourceRefines src O Rs → Rs i b →
      m.above.step src s₁ now i = ok (w, s₂, i') → Reach m s s₂
  | giveUp {s s₁ s₂ : S} {o : Option U} :
      Reach m s s₁ → m.up.next s₁ = ok (o, s₂) → Reach m s s₂
  | giveDown {s s₁ s₂ : S} {o : Option D} :
      Reach m s s₁ → m.down.next s₁ = ok (o, s₂) → Reach m s s₂
  | skipUp {s s₁ s₂ : S} {sl : Slice (stack.Up U)} {n : Usize} :
      Reach m s s₁ → m.up.ready s₁ = ok sl → n.val ≤ sl.val.length →
      m.up.skip s₁ n = ok s₂ → Reach m s s₂
  | skipDown {s s₁ s₂ : S} {sl : Slice (stack.Down D)} {n : Usize} :
      Reach m s s₁ → m.down.ready s₁ = ok sl → n.val ≤ sl.val.length →
      m.down.skip s₁ n = ok s₂ → Reach m s s₂
  | discardUp {s s₁ s₂ : S} :
      Reach m s s₁ → m.up.discard s₁ = ok s₂ → Reach m s s₂
  | discardDown {s s₁ s₂ : S} :
      Reach m s s₁ → m.down.discard s₁ = ok s₂ → Reach m s s₂

/-- Every state a refining machine reaches is related to a spec state in
which the spec's invariant holds. -/
theorem Refines.reach {S A B U W D : Type} {m : Layer S B U W D}
    {Sp : Spec A B U W D} {R : S → A → Prop} (h : Refines m Sp R)
    (L : Sp.Laws) {s s' : S} {a : A} (r : R s a) (inv : Sp.Inv a)
    (run : Reach m s s') : ∃ a', R s' a' ∧ Sp.Inv a' := by
  induction run with
  | start => exact ⟨a, r, inv⟩
  | fromBelow src O Rs b _ hs hi e ih =>
    obtain ⟨a₁, r₁, i₁⟩ := ih
    obtain ⟨w', s', i'', xs, a', b', e', _, _, tk, r', -⟩ :=
      h.below src O Rs hs _ _ a₁ _ b r₁ i₁ hi
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨-, rfl, -⟩ := e'
    exact ⟨a', r', L.inv_takeBelow i₁ tk⟩
  | fromAbove src O Rs b _ hs hi e ih =>
    obtain ⟨a₁, r₁, i₁⟩ := ih
    obtain ⟨w', s', i'', xs, a', b', e', _, _, tk, r', -⟩ :=
      h.above src O Rs hs _ _ a₁ _ b r₁ i₁ hi
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨-, rfl, -⟩ := e'
    exact ⟨a', r', L.inv_takeAbove i₁ tk⟩
  | giveUp _ e ih =>
    obtain ⟨a₁, r₁, i₁⟩ := ih
    obtain ⟨o', s', a', e', gv, r'⟩ := h.up.next _ a₁ r₁
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨-, rfl⟩ := e'
    exact ⟨a', r', L.inv_giveUp i₁ gv⟩
  | giveDown _ e ih =>
    obtain ⟨a₁, r₁, i₁⟩ := ih
    obtain ⟨o', s', a', e', gv, r'⟩ := h.down.next _ a₁ r₁
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨-, rfl⟩ := e'
    exact ⟨a', r', L.inv_giveDown i₁ gv⟩
  | skipUp _ er hn ek ih =>
    obtain ⟨a₁, r₁, i₁⟩ := ih
    obtain ⟨sl', er', k⟩ := h.up.skips r₁
    rw [er] at er'
    simp only [ok.injEq] at er'
    subst er'
    obtain ⟨s', a', ek', gv, r'⟩ := k _ hn
    rw [ek] at ek'
    simp only [ok.injEq] at ek'
    subst ek'
    exact ⟨a', r', (L.givesUp gv).2 i₁⟩
  | skipDown _ er hn ek ih =>
    obtain ⟨a₁, r₁, i₁⟩ := ih
    obtain ⟨sl', er', k⟩ := h.down.skips r₁
    rw [er] at er'
    simp only [ok.injEq] at er'
    subst er'
    obtain ⟨s', a', ek', gv, r'⟩ := k _ hn
    rw [ek] at ek'
    simp only [ok.injEq] at ek'
    subst ek'
    exact ⟨a', r', (L.givesDown gv).2 i₁⟩
  | discardUp _ e ih =>
    obtain ⟨a₁, r₁, i₁⟩ := ih
    obtain ⟨o, s', a', -, e', gv, r'⟩ := h.up.shows r₁
    rw [e] at e'
    simp only [ok.injEq] at e'
    subst e'
    exact ⟨a', r', L.inv_giveUp i₁ gv⟩
  | discardDown _ e ih =>
    obtain ⟨a₁, r₁, i₁⟩ := ih
    obtain ⟨o, s', a', -, e', gv, r'⟩ := h.down.shows r₁
    rw [e] at e'
    simp only [ok.injEq] at e'
    subst e'
    exact ⟨a', r', L.inv_giveDown i₁ gv⟩

end Machines
