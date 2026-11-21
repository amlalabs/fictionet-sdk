module
public import FictionetCore
public import Machine
@[expose] public section

/-! A translated two-way machine refines its spec, and a `Stack` of two
machines that refine theirs refines the spec of the pair (`stack_refines`).
The pair is again a two-way machine, so the theorem applies to a stack of
any depth. -/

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

/-- The translated instances that make a type a two-way machine a `Stack`
can hold: its two steps, its two outputs, and what a stack reads before it
steps or pulls. -/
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

/-- A translated adapter is the two functions `f` and `g`, whether it
moves an item out or reads it where it sits. -/
structure AdapterRefines {Ad X X' Y' Y : Type} (ad : stack.Adapter Ad X X' Y' Y)
    (f : X → X') (g : Y' → Y) : Prop where
  up : ∀ x, ad.up x = ok (f x)
  down : ∀ y, ad.down y = ok (g y)
  up_ref : ∀ x, ad.up_ref x = ok (f x)
  down_ref : ∀ y, ad.down_ref y = ok (g y)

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
  {O : Outlet B T} {room : A → T → Prop} {wake : A → Option U64}
  {Rg : Gv → B → Prop} {Rm : M → A → Prop}

/-- `offers`: the giver holds an item, and the taker has room for the item
the giver shows. With a room that is the same for every item the giver may
give next, that is the giver fitting the taker. -/
theorem offers_spec (hs : SourceRefines src O Rg) (hh : HoldsRefines hd O Rg)
    (hr : RoomRefines rm room Rm) (gv : Gv) (b : B) (m : M) (a : A) (rg : Rg gv b)
    (rma : Rm m a) (he : O.Even b (room a)) :
    ∃ r, stack.offers hd src rm gv m = ok r ∧ (r = true ↔ O.fits b (room a)) := by
  obtain ⟨r₁, e₁, h₁⟩ := hh gv b rg
  cases r₁ with
  | false =>
    refine ⟨false, by simp [stack.offers, e₁], ?_⟩
    constructor
    · intro h
      cases h
    · rintro ⟨hb, -⟩
      exact h₁.mpr hb
  | true =>
    obtain ⟨o, -, b', ef, -, gb, -⟩ := hs.shows rg
    obtain ⟨x, rfl⟩ := O.holds_some (h₁.mp rfl) gb
    obtain ⟨r₂, e₂, h₂⟩ := hr.room_for m a x rma
    refine ⟨r₂, by simp [stack.offers, e₁, ef, e₂], ?_⟩
    rw [h₂]
    exact (he.fits_iff gb).symm

/-- `moves`: the taker's work is waiting, or the giver holds an item the
taker has room for. The taker's wake is passed in. -/
theorem moves_spec (hs : SourceRefines src O Rg) (hh : HoldsRefines hd O Rg)
    (hr : RoomRefines rm room Rm) (now : Time) (w : Option Time) (gv : Gv) (b : B) (m : M)
    (a : A) (rg : Rg gv b) (rma : Rm m a) (he : O.Even b (room a)) (hw : w = wake a) :
    ∃ r, stack.moves hd src rm now w gv m = ok r ∧
      (r = true ↔ Due (wake a) now ∨ O.fits b (room a)) := by
  subst hw
  obtain ⟨r₀, e₀, h₀⟩ := due_spec (wake a) now
  cases r₀ with
  | true =>
    exact ⟨true, by simp [stack.moves, e₀], by simpa using Or.inl (h₀.mp rfl)⟩
  | false =>
    obtain ⟨r, e, h⟩ := offers_spec hs hh hr gv b m a rg rma he
    refine ⟨r, by simp [stack.moves, e₀, e], ?_⟩
    rw [h]
    constructor
    · exact Or.inr
    · rintro (d | k)
      · cases h₀.mpr d
      · exact k

end Reads

/-- The standard `From` of a type to itself is the identity. -/
theorem convert_same (T : Type) (x : T) : (core.convert.FromSame T).«from» x = ok x := rfl

/-- Every value holds itself: the `Part` of a type in itself is the
identity. -/
theorem part_same (T : Type) (x : T) : (stack.Part.Blanket T).part x = ok x := rfl

/-- `Convert` is the two `From` instances it is built from, when the two
`Part` instances it reads in place with show the same items. -/
theorem convert_refines {LG UT UG LT : Type} {up : core.convert.From UT LG}
    {down : core.convert.From LT UG} {pu : stack.Part (stack.Up LG) (stack.Up UT)}
    {pd : stack.Part (stack.Down UG) (stack.Down LT)} {f : LG → UT} {g : UG → LT}
    (hu : ∀ x, up.«from» x = ok (f x)) (hd : ∀ y, down.«from» y = ok (g y))
    (hpu : ∀ x, pu.part x = ok (f x)) (hpd : ∀ y, pd.part y = ok (g y)) :
    AdapterRefines (stack.Convert.Insts.Fictionet_coreStackAdapter up down pu pd) f g :=
  ⟨hu, hd, hpu, hpd⟩

/-- No octets: the two empty pieces. -/
def noOctets : Slice U8 × Slice U8 :=
  (Array.to_slice (Std.Array.empty U8), Array.to_slice (Std.Array.empty U8))

/-- A source that keeps no octets shows none beside its items. -/
theorem octets_default {S : Type} (T : Type) (s : S) :
    Source.octets.default T s = ok noOctets := by
  simp [Source.octets.default, noOctets, lift]

section Side

variable {M Ad X X' Y' Y B : Type} {ad : stack.Adapter Ad X X' Y' Y} {R : M → B → Prop}

/-- A default `ready` shows nothing, so it agrees with its own pulls. -/
theorem ready_default {S T : Type} {src : Source S T} {Rs : S → B → Prop}
    (hr : src.ready = Source.ready.default T) (hk : src.skip = Source.skip.default T)
    (s : S) (b : B) (_ : Rs s b) :
    ∃ sl, src.ready s = ok sl ∧
      ∀ n : Usize, n.val ≤ sl.val.length → ∃ s', src.skip s n = ok s' ∧
        Pulls src s (sl.val.take n.val) s' := by
  refine ⟨_, by rw [hr]; rfl, fun n hn => ⟨s, by rw [hk]; rfl, ?_⟩⟩
  simp [Array.to_slice] at hn
  simp [hn]
  exact Pulls.nil _

/-- One machine of a stack, pulled from upward: what it gives up, through
the adapter's `up`. -/
theorem side_up_refines {src : Source M (stack.Up X)} {O : Outlet B X} {f : X → X'}
    (hs : SourceRefines src O R) (hu : ∀ x, ad.up x = ok (f x))
    (hr : ∀ x, ad.up_ref x = ok (f x)) :
    SourceRefines (stack.Side.Insts.Fictionet_coreSourceUp ad src) (O.map f)
      (fun (v : stack.Side M Ad) a => R v.machine a) := by
  refine ⟨?_, ready_default rfl rfl, ?_⟩
  rotate_left
  · intro s b r
    obtain ⟨o, m', ef, ed, en⟩ := hs.front s.machine b r
    cases o with
    | none =>
      exact ⟨none, { s with machine := m' },
        by simp [stack.Side.Insts.Fictionet_coreSourceUp.front, ef],
        by simp [stack.Side.Insts.Fictionet_coreSourceUp.discard, ed],
        by simp [stack.Side.Insts.Fictionet_coreSourceUp.next, en]⟩
    | some x =>
      exact ⟨some (f x), { s with machine := m' },
        by simp [stack.Side.Insts.Fictionet_coreSourceUp.front, ef, hr x],
        by simp [stack.Side.Insts.Fictionet_coreSourceUp.discard, ed],
        by simp [stack.Side.Insts.Fictionet_coreSourceUp.next, en, hu x,
          stack.SourceSideUp.next.closure.Insts.CoreOpsFunctionFnOnceTupleUpUp.call_once]⟩
  intro s b r
  obtain ⟨o, m', b', e, g, r'⟩ := hs.next s.machine b r
  cases o with
  | none =>
    exact ⟨none, { s with machine := m' }, b',
      by simp [stack.Side.Insts.Fictionet_coreSourceUp.next, e], ⟨none, g, rfl⟩, r'⟩
  | some x =>
    exact ⟨some (f x), { s with machine := m' }, b',
      by simp [stack.Side.Insts.Fictionet_coreSourceUp.next, e, hu x,
        stack.SourceSideUp.next.closure.Insts.CoreOpsFunctionFnOnceTupleUpUp.call_once],
      ⟨some x, g, rfl⟩, r'⟩

/-- One machine of a stack, pulled from downward: what it gives down,
through the adapter's `down`. -/
theorem side_down_refines {src : Source M (stack.Down Y')} {O : Outlet B Y'} {g : Y' → Y}
    (hs : SourceRefines src O R) (hd : ∀ y, ad.down y = ok (g y))
    (hr : ∀ y, ad.down_ref y = ok (g y)) :
    SourceRefines (stack.Side.Insts.Fictionet_coreSourceDown ad src) (O.map g)
      (fun (v : stack.Side M Ad) a => R v.machine a) := by
  refine ⟨?_, ready_default rfl rfl, ?_⟩
  rotate_left
  · intro s b r
    obtain ⟨o, m', ef, ed, en⟩ := hs.front s.machine b r
    cases o with
    | none =>
      exact ⟨none, { s with machine := m' },
        by simp [stack.Side.Insts.Fictionet_coreSourceDown.front, ef],
        by simp [stack.Side.Insts.Fictionet_coreSourceDown.discard, ed],
        by simp [stack.Side.Insts.Fictionet_coreSourceDown.next, en]⟩
    | some y =>
      exact ⟨some (g y), { s with machine := m' },
        by simp [stack.Side.Insts.Fictionet_coreSourceDown.front, ef, hr y],
        by simp [stack.Side.Insts.Fictionet_coreSourceDown.discard, ed],
        by simp [stack.Side.Insts.Fictionet_coreSourceDown.next, en, hd y,
          stack.SourceSideDown.next.closure.Insts.CoreOpsFunctionFnOnceTupleDownDown.call_once]⟩
  intro s b r
  obtain ⟨o, m', b', e, k, r'⟩ := hs.next s.machine b r
  cases o with
  | none =>
    exact ⟨none, { s with machine := m' }, b',
      by simp [stack.Side.Insts.Fictionet_coreSourceDown.next, e], ⟨none, k, rfl⟩, r'⟩
  | some y =>
    exact ⟨some (g y), { s with machine := m' }, b',
      by simp [stack.Side.Insts.Fictionet_coreSourceDown.next, e, hd y,
        stack.SourceSideDown.next.closure.Insts.CoreOpsFunctionFnOnceTupleDownDown.call_once],
      ⟨some y, k, rfl⟩, r'⟩

/-- What one machine of a stack holds to give up is what the machine holds. -/
theorem side_holds_up {hd : Holds M (stack.Up X)} {O : Outlet B X} {f : X → X'}
    (hh : HoldsRefines hd O R) :
    HoldsRefines (stack.Side.Insts.Fictionet_coreHoldsUp ad hd) (O.map f)
      (fun (v : stack.Side M Ad) a => R v.machine a) :=
  fun s b r => hh s.machine b r

/-- The same for what it holds to give down. -/
theorem side_holds_down {hd : Holds M (stack.Down Y')} {O : Outlet B Y'} {g : Y' → Y}
    (hh : HoldsRefines hd O R) :
    HoldsRefines (stack.Side.Insts.Fictionet_coreHoldsDown ad hd) (O.map g)
      (fun (v : stack.Side M Ad) a => R v.machine a) :=
  fun s b r => hh s.machine b r

end Side

/-! ## `settle`

Stated once for a first and a second machine, and used for both directions. -/

section Settle

variable {F G Ad I T Bk SI Bs Af Ag K : Type}
  {smI : SM F I} {smB : SM F Bk} {rmB : Room F Bk} {wkF : Wake F}
  {srcT : Source (stack.Side F Ad) T} {hdT : Holds (stack.Side F Ad) T}
  {smT : SM G T} {rmT : Room G T} {wkG : Wake G}
  {srcB : Source (stack.Side G Ad) Bk} {hdB : Holds (stack.Side G Ad) Bk}
  {src : Source SI I}
  {t : Talk Af Ag I T Bk} {takeRoom : Af → I → Prop} {If : Af → Prop} {Ig : Ag → Prop}
  {Rf : F → Af → Prop} {Rg : G → Ag → Prop}
  {O : Outlet Bs I} {Rs : SI → Bs → Prop}

/-- The first and second translated machines of a `settle` meet a talk. -/
structure TalkRefines (smI : SM F I) (smB : SM F Bk) (rmB : Room F Bk) (wkF : Wake F)
    (srcT : Source (stack.Side F Ad) T) (hdT : Holds (stack.Side F Ad) T)
    (smT : SM G T) (rmT : Room G T) (wkG : Wake G)
    (srcB : Source (stack.Side G Ad) Bk) (hdB : Holds (stack.Side G Ad) Bk)
    (t : Talk Af Ag I T Bk) (takeRoom : Af → I → Prop) (If : Af → Prop) (Ig : Ag → Prop)
    (Rf : F → Af → Prop) (Rg : G → Ag → Prop) : Prop where
  take : StepRefines smI t.take takeRoom t.firstWake If Rf
  back : StepRefines smB t.back t.backRoom t.firstWake If Rf
  backRoom : RoomRefines rmB t.backRoom Rf
  firstWake : WakeRefines wkF t.firstWake Rf
  give : SourceRefines srcT t.give (fun v a => Rf v.machine a)
  gives : HoldsRefines hdT t.give (fun v a => Rf v.machine a)
  hear : StepRefines smT t.hear t.hearRoom t.secondWake Ig Rg
  hearRoom : RoomRefines rmT t.hearRoom Rg
  secondWake : WakeRefines wkG t.secondWake Rg
  reply : SourceRefines srcB t.reply (fun v a => Rg v.machine a)
  replies : HoldsRefines hdB t.reply (fun v a => Rg v.machine a)

variable (S : t.Sound If Ig)
  (H : TalkRefines smI smB rmB wkF srcT hdT smT rmT wkG srcB hdB t takeRoom If Ig Rf Rg)
  (Ev : t.Even)

include S H Ev in
/-- The second machine's turn. It is stepped exactly when it has a reason,
and then its step did something. -/
theorem across_spec (now : Time) (sw : Option Time) (v₁ : stack.Side F Ad) (af : Af) (m₂ : G)
    (ag : Ag) (hs : sw = t.secondWake ag)
    (rf : Rf v₁.machine af) (rg : Rg m₂ ag) (jf : If af) (jg : Ig ag) :
    ∃ r, stack.moves hdT srcT rmT now sw v₁ m₂ = ok r ∧
      (r = false → ¬ t.crosses now (af, ag)) ∧
      (r = true → ∃ n v₁' ts af' ag',
        smT.step srcT m₂ now v₁ = ok (some now, n, v₁') ∧ t.crosses now (af, ag) ∧
        Gives t.give.give af ts af' ∧ t.hear ag now ts true ag' ∧
        Rf v₁'.machine af' ∧ Rg n ag' ∧ If af' ∧ Ig ag') := by
  obtain ⟨r, er, hr⟩ :=
    moves_spec H.give H.gives H.hearRoom now sw v₁ af m₂ ag rf rg (Ev.hear af ag) hs
  refine ⟨r, er, fun no cr => ?_, fun yes => ?_⟩
  · rw [no] at hr
    cases hr.mpr cr
  · have cr : t.crosses now (af, ag) := hr.mp yes
    obtain ⟨w, n, v₁', ts, ag', af', e, gv, rf', tk, rg', takes, -⟩ :=
      H.hear srcT t.give (fun v a => Rf v.machine a) H.give now m₂ ag v₁ af rg jg rf
    have hw : w = some now := by
      by_contra ne
      have idle : t.hear ag now ts false ag' := by simpa [ne] using tk
      rcases cr with due | fits
      · cases S.hear_works jg due idle
      · exact takes fits (S.hear_quiet idle)
    subst hw
    have did : t.hear ag now ts true ag' := by simpa using tk
    exact ⟨n, v₁', ts, af', ag', e, cr, gv, did, rf', rg', S.give_inv jf gv, S.hear_inv jg did⟩

include S H Ev in
/-- The first machine's turn on what the second gives back. -/
theorem back_spec (now : Time) (fw : Option Time) (m₁ : F) (af : Af) (v₂ : stack.Side G Ad)
    (ag : Ag) (hf : fw = t.firstWake af)
    (rf : Rf m₁ af) (rg : Rg v₂.machine ag) (jf : If af) (jg : Ig ag) :
    ∃ r, stack.moves hdB srcB rmB now fw v₂ m₁ = ok r ∧
      (r = false → ¬ t.returns now (af, ag)) ∧
      (r = true → ∃ m v₂' rs af' ag',
        smB.step srcB m₁ now v₂ = ok (some now, m, v₂') ∧ t.returns now (af, ag) ∧
        Gives t.reply.give ag rs ag' ∧ t.back af now rs true af' ∧
        Rf m af' ∧ Rg v₂'.machine ag' ∧ If af' ∧ Ig ag') := by
  obtain ⟨r, er, hr⟩ :=
    moves_spec H.reply H.replies H.backRoom now fw v₂ ag m₁ af rg rf (Ev.back af ag) hf
  refine ⟨r, er, fun no cr => ?_, fun yes => ?_⟩
  · rw [no] at hr
    cases hr.mpr cr
  · have cr : t.returns now (af, ag) := hr.mp yes
    obtain ⟨w, m, v₂', rs, af', ag', e, gv, rg', tk, rf', takes, -⟩ :=
      H.back srcB t.reply (fun v a => Rg v.machine a) H.reply now m₁ af v₂ ag rf jf rg
    have hw : w = some now := by
      by_contra ne
      have idle : t.back af now rs false af' := by simpa [ne] using tk
      rcases cr with due | fits
      · cases S.back_works jf due idle
      · exact takes fits (S.back_quiet idle)
    subst hw
    have did : t.back af now rs true af' := by simpa using tk
    exact ⟨m, v₂', rs, af', ag', e, cr, gv, did, rf', rg', S.back_inv jf did, S.reply_inv jg gv⟩

variable {rank : Rank K} {μ : Af × Ag → K}

include S H Ev in
/-- One pass, entered with each machine's wake in hand. If it says it did
nothing, both machines were at rest and nothing changed. If it says it did
something, it took one or two steps of the talk, each for a reason, and the
rank fell. Either way it leaves with each machine's wake in hand. -/
theorem pass_spec (E : t.Ends rank μ) (now : Time) (fw sw : Option Time)
    (v₁ : stack.Side F Ad) (af : Af) (v₂ : stack.Side G Ad) (ag : Ag)
    (hf : fw = t.firstWake af) (hs : sw = t.secondWake ag)
    (rf : Rf v₁.machine af) (rg : Rg v₂.machine ag) (jf : If af) (jg : Ig ag) :
    ∃ did v₁' v₂' af' ag',
      stack.pass smB rmB wkF srcT hdT smT rmT wkG srcB hdB now fw sw v₁ v₂ =
        ok (did, t.firstWake af', t.secondWake ag', v₁', v₂') ∧
      Rf v₁'.machine af' ∧ Rg v₂'.machine ag' ∧ If af' ∧ Ig ag' ∧
      (did = false → af' = af ∧ ag' = ag ∧ ¬ t.crosses now (af, ag) ∧
        ¬ t.returns now (af, ag)) ∧
      (did = true → rank.lt (μ (af', ag')) (μ (af, ag)) ∧
        ∀ e a'', t.Passes now (af', ag') e a'' → t.Passes now (af, ag) true a'') := by
  subst hf hs
  obtain ⟨r₁, e₁, no₁, yes₁⟩ :=
    across_spec S H Ev now (t.secondWake ag) v₁ af v₂.machine ag rfl rf rg jf jg
  cases r₁ with
  | false =>
    obtain ⟨r₂, e₂, no₂, yes₂⟩ :=
      back_spec S H Ev now (t.firstWake af) v₁.machine af { v₂ with machine := v₂.machine } ag
        rfl rf rg jf jg
    cases r₂ with
    | false =>
      exact ⟨false, v₁, { v₂ with machine := v₂.machine }, af, ag,
        by simp [stack.pass, e₁, e₂], rf, rg, jf, jg,
        fun _ => ⟨rfl, rfl, no₁ rfl, no₂ rfl⟩, fun h => by cases h⟩
    | true =>
      obtain ⟨m, v₂', rs, af', ag', e₃, ret, gv, bk, rf', rg', jf', jg'⟩ := yes₂ rfl
      have wf := H.firstWake m af' rf'
      have wg := H.secondWake v₂'.machine ag' rg'
      exact ⟨true, { v₁ with machine := m }, v₂', af', ag',
        by simp [stack.pass, e₁, e₂, e₃, busy_spec, wf, wg], rf', rg', jf', jg',
        (fun h => by cases h),
        fun _ => ⟨(E.back gv bk).2 (Or.inr rfl), fun _ _ p => Talk.Passes.back ret gv bk p⟩⟩
  | true =>
    obtain ⟨n, v₁', ts, af₁, ag₁, e₂, cr, gv, hr, rf₁, rg₁, jf₁, jg₁⟩ := yes₁ rfl
    have wf₁ := H.firstWake v₁'.machine af₁ rf₁
    have wg₁ := H.secondWake n ag₁ rg₁
    obtain ⟨r₂, e₃, no₂, yes₂⟩ :=
      back_spec S H Ev now (t.firstWake af₁) v₁'.machine af₁ { v₂ with machine := n } ag₁ rfl
        rf₁ rg₁ jf₁ jg₁
    have fall₁ := (E.hear gv hr).2 (Or.inr rfl)
    cases r₂ with
    | false =>
      exact ⟨true, v₁', { v₂ with machine := n }, af₁, ag₁,
        by simp [stack.pass, e₁, e₂, e₃, busy_spec, wf₁, wg₁], rf₁, rg₁, jf₁, jg₁,
        (fun h => by cases h),
        fun _ => ⟨fall₁, fun _ _ p => Talk.Passes.across cr gv hr p⟩⟩
    | true =>
      obtain ⟨m, v₂', rs, af₂, ag₂, e₄, ret, gv', bk, rf₂, rg₂, jf₂, jg₂⟩ := yes₂ rfl
      have wf₂ := H.firstWake m af₂ rf₂
      have wg₂ := H.secondWake v₂'.machine ag₂ rg₂
      exact ⟨true, { v₁' with machine := m }, v₂', af₂, ag₂,
        by simp [stack.pass, e₁, e₂, e₃, e₄, busy_spec, wf₁, wg₁, wf₂, wg₂], rf₂, rg₂, jf₂,
        jg₂, (fun h => by cases h),
        fun _ => ⟨rank.trans ((E.back gv' bk).2 (Or.inr rfl)) fall₁,
          fun _ _ p => Talk.Passes.across cr gv hr (Talk.Passes.back ret gv' bk p)⟩⟩

include S H Ev in
/-- The loop: passes until one says it did nothing. It returns, what it did
is a run of the talk's passes to rest, its flag is whether any pass did
something, and it leaves with each machine's wake in hand. -/
theorem rest_loop_spec (E : t.Ends rank μ) (now : Time)
    (v₁ : stack.Side F Ad) (af : Af) (v₂ : stack.Side G Ad) (ag : Ag) (did : Bool)
    (rf : Rf v₁.machine af) (rg : Rg v₂.machine ag) (jf : If af) (jg : Ig ag) :
    ∃ v₁' v₂' af' ag' e,
      stack.rest_loop smB rmB wkF srcT hdT smT rmT wkG srcB hdB now v₁ v₂ did
          (t.firstWake af) (t.secondWake ag) =
        ok (v₁', v₂', (did || e), t.firstWake af', t.secondWake ag') ∧
      t.Passes now (af, ag) e (af', ag') ∧ Rf v₁'.machine af' ∧ Rg v₂'.machine ag' := by
  suffices H' : ∀ k, ∀ (v₁ : stack.Side F Ad) (af : Af) (v₂ : stack.Side G Ad) (ag : Ag)
      (did : Bool), μ (af, ag) = k → Rf v₁.machine af → Rg v₂.machine ag → If af → Ig ag →
      ∃ v₁' v₂' af' ag' e,
        stack.rest_loop smB rmB wkF srcT hdT smT rmT wkG srcB hdB now v₁ v₂ did
            (t.firstWake af) (t.secondWake ag) =
          ok (v₁', v₂', (did || e), t.firstWake af', t.secondWake ag') ∧
        t.Passes now (af, ag) e (af', ag') ∧ Rf v₁'.machine af' ∧ Rg v₂'.machine ag' from
    H' _ v₁ af v₂ ag did rfl rf rg jf jg
  intro k
  induction k using rank.wf.induction with
  | _ k ih =>
  intro v₁ af v₂ ag did ek rf rg jf jg
  obtain ⟨d, v₁', v₂', af', ag', ep, rf', rg', jf', jg', quiet, moved⟩ :=
    pass_spec S H Ev E now (t.firstWake af) (t.secondWake ag) v₁ af v₂ ag rfl rfl rf rg jf jg
  have unfolded :
      stack.rest_loop smB rmB wkF srcT hdT smT rmT wkG srcB hdB now v₁ v₂ did
        (t.firstWake af) (t.secondWake ag) =
      if d = true
      then stack.rest_loop smB rmB wkF srcT hdT smT rmT wkG srcB hdB now v₁' v₂' true
        (t.firstWake af') (t.secondWake ag')
      else ok (v₁', v₂', did, t.firstWake af', t.secondWake ag') := by
    have once :
        stack.rest_loop smB rmB wkF srcT hdT smT rmT wkG srcB hdB now v₁ v₂ did
          (t.firstWake af) (t.secondWake ag) =
        Aeneas.Std.bind
          (stack.rest_loop.body smB rmB wkF srcT hdT smT rmT wkG srcB hdB now v₁ v₂ did
            (t.firstWake af) (t.secondWake ag))
          (fun r =>
            match r with
            | .cont x =>
              stack.rest_loop smB rmB wkF srcT hdT smT rmT wkG srcB hdB now x.1 x.2.1
                x.2.2.1 x.2.2.2.1 x.2.2.2.2
            | .done x => ok x) := by
      conv => lhs; unfold stack.rest_loop; rw [loop]
      congr 1
      funext r
      cases r with
      | cont x => obtain ⟨_, _, _, _, _⟩ := x; rfl
      | done x => rfl
    rw [once]
    cases d <;> simp [stack.rest_loop.body, ep]
  cases d with
  | false =>
    obtain ⟨rfl, rfl, hc, hr⟩ := quiet rfl
    exact ⟨v₁', v₂', af', ag', false, by rw [unfolded]; simp, Talk.Passes.rest hc hr, rf', rg'⟩
  | true =>
    obtain ⟨fall, chain⟩ := moved rfl
    obtain ⟨v₁'', v₂'', af'', ag'', e, e', run, rf'', rg''⟩ :=
      ih _ (ek ▸ fall) v₁' af' v₂' ag' true rfl rf' rg' jf' jg'
    exact ⟨v₁'', v₂'', af'', ag'', true, by rw [unfolded]; simp [e'], chain _ _ run, rf'', rg''⟩

include S H Ev in
/-- `rest`, entered after the first machine stepped and answered `ahead`,
which is its wake unless the step did something. It returns, what it did is
a run of the talk's passes to rest, and it answers `now` exactly when the
first step or a pass did something. An answer other than `now` is the
earlier of the two wakes, with both machines at rest. -/
theorem rest_spec (E : t.Ends rank μ) (now : Time) (ahead : Option Time)
    (v₁ : stack.Side F Ad) (af : Af) (v₂ : stack.Side G Ad) (ag : Ag)
    (ha : ahead ≠ some now → ahead = t.firstWake af)
    (rf : Rf v₁.machine af) (rg : Rg v₂.machine ag) (jf : If af) (jg : Ig ag) :
    ∃ w v₁' v₂' af' ag' e,
      stack.rest smB rmB wkF srcT hdT smT rmT wkG srcB hdB now ahead v₁ v₂ =
        ok (w, v₁', v₂') ∧
      t.Passes now (af, ag) e (af', ag') ∧
      decide (w = some now) = (decide (ahead = some now) || e) ∧
      Rf v₁'.machine af' ∧ Rg v₂'.machine ag' ∧
      (w ≠ some now → w = earliest (t.firstWake af') (t.secondWake ag') ∧
        ¬ t.crosses now (af', ag') ∧ ¬ t.returns now (af', ag')) := by
  obtain ⟨v₁', v₂', af', ag', e, e₂, run, rf', rg'⟩ :=
    rest_loop_spec S H Ev E now v₁ af v₂ ag (decide (ahead = some now)) rf rg jf jg
  have first : (if ahead = some now then (do
        let first_wake1 ← wkF.wake v₁.machine
        ok (v₁, first_wake1)) else ok (v₁, ahead)) = ok (v₁, t.firstWake af) := by
    by_cases h : ahead = some now
    · simp [h, H.firstWake v₁.machine af rf]
    · simp only [h, ↓reduceIte]
      rw [ha h]
  have second := H.secondWake v₂.machine ag rg
  by_cases busy : (decide (ahead = some now) || e) = true
  · refine ⟨some now, v₁', v₂', af', ag', e, ?_, run, by simp [busy], rf', rg',
      fun ne => absurd rfl ne⟩
    unfold stack.rest
    simp [busy_spec, first, second, e₂, busy]
  · have quiet : (decide (ahead = some now) || e) = false := by simpa using busy
    obtain ⟨hc, hr⟩ := run.rests
    have rest : earliest (t.firstWake af') (t.secondWake ag') ≠ some now := by
      intro h
      rcases earliest_or (t.firstWake af') (t.secondWake ag') with k | k
      · exact hr (Or.inl (by rw [← k, h]; exact due_now now))
      · exact hc (Or.inl (by rw [← k, h]; exact due_now now))
    refine ⟨earliest (t.firstWake af') (t.secondWake ag'), v₁', v₂', af', ag', e, ?_, run,
      by simp [rest, quiet], rf', rg', fun _ => ⟨rfl, hc, hr⟩⟩
    unfold stack.rest
    simp [busy_spec, first, second, e₂, quiet, earliest_spec]

include S H Ev in
/-- `settle` returns, and what it did is one `settle` of the talk whose flag
is whether it answered `now`. With room and an item held by the inputs, it
takes at least one. An answer other than `now` is the earlier of the two
wakes, with both machines at rest. -/
theorem settle_spec (E : t.Ends rank μ) (hs : SourceRefines src O Rs) (now : Time)
    (i : SI) (b : Bs) (v₁ : stack.Side F Ad) (af : Af) (v₂ : stack.Side G Ad) (ag : Ag)
    (hi : Rs i b) (rf : Rf v₁.machine af) (rg : Rg v₂.machine ag) (jf : If af) (jg : Ig ag) :
    ∃ w i' v₁' v₂' xs b' af' ag',
      stack.settle src smI smB rmB wkF srcT hdT smT rmT wkG srcB hdB now i v₁ v₂ =
        ok (w, i', v₁', v₂') ∧
      Gives O.give b xs b' ∧ Rs i' b' ∧
      t.settle now (af, ag) xs (decide (w = some now)) (af', ag') ∧
      Rf v₁'.machine af' ∧ Rg v₂'.machine ag' ∧
      (O.fits b (takeRoom af) → xs ≠ []) ∧
      (w ≠ some now → w = earliest (t.firstWake af') (t.secondWake ag') ∧
        ¬ t.crosses now (af', ag') ∧ ¬ t.returns now (af', ag')) := by
  obtain ⟨w₁, m₁, i', xs, af₁, b', e₁, gv, hi', tk, rf₁, takes, wake₁⟩ :=
    H.take src O Rs hs now v₁.machine af i b rf jf hi
  obtain ⟨w, v₁', v₂', af', ag', e, er, run, hd, rf', rg', wake⟩ :=
    rest_spec S H Ev E now w₁ { v₁ with machine := m₁ } af₁ v₂ ag wake₁ rf₁ rg
      (S.take_inv jf tk) jg
  refine ⟨w, i', v₁', v₂', xs, b', af', ag', ?_, gv, hi', ⟨af₁, _, e, tk, run, hd⟩, rf', rg',
    takes, wake⟩
  unfold stack.settle
  simp [e₁, er]

end Settle

/-! ## The stack -/

section Stack

variable {L U Ad A₁ A₂ B X X' Uo W Y Y' D : Type}
  {l : Layer L B X Y D} {u : Layer U X' Uo W Y'} {ad : stack.Adapter Ad X X' Y' Y}
  {Sp₁ : Spec A₁ B X Y D} {Sp₂ : Spec A₂ X' Uo W Y'} {f : X → X'} {g : Y' → Y}
  {R₁ : L → A₁ → Prop} {R₂ : U → A₂ → Prop}

/-- The instances of a `Stack` of two machines: the stack as a two-way
machine. -/
def Layer.stack (l : Layer L B X Y D) (u : Layer U X' Uo W Y')
    (ad : stack.Adapter Ad X X' Y' Y) : Layer (stack.Stack L U Ad) B Uo W D where
  below := stack.Stack.Insts.Fictionet_coreSMUp ad l.below l.up l.holdsUp l.above l.roomAbove
    l.wake u.below u.roomBelow u.down u.holdsDown u.wake
  above := stack.Stack.Insts.Fictionet_coreSMDown ad u.above u.down u.holdsDown u.below
    u.roomBelow u.wake l.above l.roomAbove l.up l.holdsUp l.wake
  up := stack.Stack.Insts.Fictionet_coreSourceUp L Ad u.up
  down := stack.Stack.Insts.Fictionet_coreSourceDown U Ad l.down
  roomBelow := stack.Stack.Insts.Fictionet_coreRoomUp U Ad l.roomBelow
  roomAbove := stack.Stack.Insts.Fictionet_coreRoomDown L Ad u.roomAbove
  holdsUp := stack.Stack.Insts.Fictionet_coreHoldsUp L Ad u.holdsUp
  holdsDown := stack.Stack.Insts.Fictionet_coreHoldsDown U Ad l.holdsDown
  wake := stack.Stack.Insts.Fictionet_coreWake ad l.holdsUp l.up l.roomAbove l.wake u.roomBelow
    u.holdsDown u.down u.wake

/-- A stack's state against the pair's: each machine against its own. -/
def stackR (R₁ : L → A₁ → Prop) (R₂ : U → A₂ → Prop) (s : stack.Stack L U Ad) (a : A₁ × A₂) :
    Prop :=
  R₁ s.lower.machine a.1 ∧ R₂ s.upper.machine a.2

/-- `with_adapter` holds the two machines it is given. -/
theorem with_adapter_spec (lower : L) (upper : U) (adapter : Ad) :
    ∃ s, stack.Stack.with_adapter lower upper adapter = ok s ∧
      s.lower.machine = lower ∧ s.upper.machine = upper :=
  ⟨_, rfl, rfl, rfl⟩

/-- `new` holds the two machines it is given. -/
theorem new_spec (LG UT UG LT : Type) (lower : L) (upper : U) :
    ∃ s, stack.StackLUConvert.new LG UT UG LT lower upper = ok s ∧
      s.lower.machine = lower ∧ s.upper.machine = upper :=
  ⟨_, rfl, rfl, rfl⟩

theorem lower_spec (s : stack.Stack L U Ad) : stack.Stack.impl.lower s = ok s.lower.machine :=
  rfl

theorem upper_spec (s : stack.Stack L U Ad) : stack.Stack.impl.upper s = ok s.upper.machine :=
  rfl

/-- From below, the two machines of a stack meet the pair's talk. -/
theorem talk_up_refines (h₁ : Refines l Sp₁ R₁) (h₂ : Refines u Sp₂ R₂)
    (ha : AdapterRefines ad f g) :
    TalkRefines l.below l.above l.roomAbove l.wake
      (stack.Side.Insts.Fictionet_coreSourceUp ad l.up)
      (stack.Side.Insts.Fictionet_coreHoldsUp ad l.holdsUp)
      u.below u.roomBelow u.wake
      (stack.Side.Insts.Fictionet_coreSourceDown ad u.down)
      (stack.Side.Insts.Fictionet_coreHoldsDown ad u.holdsDown)
      (Sp₁.talkUp Sp₂ f g) Sp₁.roomBelow Sp₁.Inv Sp₂.Inv R₁ R₂ where
  take := h₁.below
  back := h₁.above
  backRoom := h₁.roomAbove
  firstWake := h₁.wake
  give := side_up_refines h₁.up ha.up ha.up_ref
  gives := side_holds_up h₁.holdsUp
  hear := h₂.below
  hearRoom := h₂.roomBelow
  secondWake := h₂.wake
  reply := side_down_refines h₂.down ha.down ha.down_ref
  replies := side_holds_down h₂.holdsDown

/-- From above, the same with the upper machine first. -/
theorem talk_down_refines (h₁ : Refines l Sp₁ R₁) (h₂ : Refines u Sp₂ R₂)
    (ha : AdapterRefines ad f g) :
    TalkRefines u.above u.below u.roomBelow u.wake
      (stack.Side.Insts.Fictionet_coreSourceDown ad u.down)
      (stack.Side.Insts.Fictionet_coreHoldsDown ad u.holdsDown)
      l.above l.roomAbove l.wake
      (stack.Side.Insts.Fictionet_coreSourceUp ad l.up)
      (stack.Side.Insts.Fictionet_coreHoldsUp ad l.holdsUp)
      (Sp₁.talkDown Sp₂ f g) Sp₂.roomAbove Sp₂.Inv Sp₁.Inv R₂ R₁ where
  take := h₂.above
  back := h₂.below
  backRoom := h₂.roomBelow
  firstWake := h₂.wake
  give := side_down_refines h₂.down ha.down ha.down_ref
  gives := side_holds_down h₂.holdsDown
  hear := h₁.above
  hearRoom := h₁.roomAbove
  secondWake := h₁.wake
  reply := side_up_refines h₁.up ha.up ha.up_ref
  replies := side_holds_up h₁.holdsUp

section Steps

variable (h₁ : Refines l Sp₁ R₁) (h₂ : Refines u Sp₂ R₂) (ha : AdapterRefines ad f g)
  (L₁ : Sp₁.Laws) (L₂ : Sp₂.Laws) (P₁ : Sp₁.Progress) (P₂ : Sp₂.Progress)

include h₁ h₂ ha L₁ L₂ P₁ P₂ in
/-- A step of the stack from below is a step of the pair's spec from below. -/
theorem step_below_spec (J : Joint Sp₁ Sp₂ f g) (Ev : Spec.Even Sp₁ Sp₂ f g) :
    StepRefines (l.stack u ad).below (Spec.stack J).takeBelow (Spec.stack J).roomBelow
      (Spec.stack J).wake (Spec.stack J).Inv (stackR R₁ R₂) := by
  intro SI Bs src O Rs hs now s a i b r inv hi
  obtain ⟨w, i', v₁', v₂', xs, b', af', ag', e, k, hi', tr, q₁, q₂, takes, wake⟩ :=
    settle_spec (Spec.soundUp L₁ L₂ P₁ P₂) (talk_up_refines h₁ h₂ ha) Ev.talkUp J.up hs now i b
      s.lower a.1 s.upper a.2 hi r.1 r.2 inv.1 inv.2.1
  refine ⟨w, { lower := v₁', upper := v₂' }, i', xs, (af', ag'), b', ?_, k, hi', tr, ⟨q₁, q₂⟩,
    takes, fun ne => ?_⟩
  · simp [Layer.stack, stack.Stack.Insts.Fictionet_coreSMUp.step, e]
  · obtain ⟨ew, hc, hr⟩ := wake ne
    rw [ew]
    exact (Spec.wake_rest_up hc hr).symm

include h₁ h₂ ha L₁ L₂ P₁ P₂ in
/-- A step of the stack from above is a step of the pair's spec from above. -/
theorem step_above_spec (J : Joint Sp₁ Sp₂ f g) (Ev : Spec.Even Sp₁ Sp₂ f g) :
    StepRefines (l.stack u ad).above (Spec.stack J).takeAbove (Spec.stack J).roomAbove
      (Spec.stack J).wake (Spec.stack J).Inv (stackR R₁ R₂) := by
  intro SI Bs src O Rs hs now s a i b r inv hi
  obtain ⟨w, i', v₂', v₁', xs, b', ag', af', e, k, hi', tr, q₂, q₁, takes, wake⟩ :=
    settle_spec (Spec.soundDown L₁ L₂ P₁ P₂) (talk_down_refines h₁ h₂ ha) Ev.talkDown J.down hs
      now i b s.upper a.2 s.lower a.1 hi r.2 r.1 inv.2.1 inv.1
  refine ⟨w, { lower := v₁', upper := v₂' }, i', xs, (af', ag'), b', ?_, k, hi', tr, ⟨q₁, q₂⟩,
    takes, fun ne => ?_⟩
  · simp [Layer.stack, stack.Stack.Insts.Fictionet_coreSMDown.step, e]
  · obtain ⟨ew, hc, hr⟩ := wake ne
    rw [ew]
    exact (Spec.wake_rest_down hc hr).symm

end Steps

theorem gives_stack_up (J : Joint Sp₁ Sp₂ f g) (c : A₁) {a₂ a₂' : A₂} {xs : List Uo}
    (h : Gives Sp₂.up.give a₂ xs a₂') : Gives (Spec.stack J).up.give (c, a₂) xs (c, a₂') := by
  induction h with
  | nil => exact Gives.nil _
  | @some d d' _ _ _ hg _ ih =>
    exact Gives.some (show (Spec.stack J).up.give (c, d) _ (c, d') from ⟨d', hg, rfl⟩) ih
  | @none d d' _ _ hg _ ih =>
    exact Gives.none (show (Spec.stack J).up.give (c, d) _ (c, d') from ⟨d', hg, rfl⟩) ih

theorem gives_stack_down (J : Joint Sp₁ Sp₂ f g) (c : A₂) {a₁ a₁' : A₁} {xs : List D}
    (h : Gives Sp₁.down.give a₁ xs a₁') :
    Gives (Spec.stack J).down.give (a₁, c) xs (a₁', c) := by
  induction h with
  | nil => exact Gives.nil _
  | @some d d' _ _ _ hg _ ih =>
    exact Gives.some (show (Spec.stack J).down.give (d, c) _ (d', c) from ⟨d', hg, rfl⟩) ih
  | @none d d' _ _ hg _ ih =>
    exact Gives.none (show (Spec.stack J).down.give (d, c) _ (d', c) from ⟨d', hg, rfl⟩) ih

/-- Pulls of the upper machine's upward outputs are pulls of the stack's. -/
theorem pulls_stack_up {m m' : U} {xs : List (stack.Up Uo)} (p : Pulls u.up m xs m')
    (s : stack.Stack L U Ad) (hm : s.upper.machine = m) :
    Pulls (l.stack u ad).up s xs { s with upper := { s.upper with machine := m' } } := by
  induction p generalizing s with
  | nil => subst hm; exact Pulls.nil _
  | @cons m m₁ m₂ x xs e _ ih =>
    subst hm
    exact Pulls.cons
      (by simp [Layer.stack, stack.Stack.Insts.Fictionet_coreSourceUp.next, e])
      (ih { s with upper := { s.upper with machine := m₁ } } rfl)

/-- Pulls of the lower machine's downward outputs are pulls of the stack's. -/
theorem pulls_stack_down {m m' : L} {xs : List (stack.Down D)} (p : Pulls l.down m xs m')
    (s : stack.Stack L U Ad) (hm : s.lower.machine = m) :
    Pulls (l.stack u ad).down s xs { s with lower := { s.lower with machine := m' } } := by
  induction p generalizing s with
  | nil => subst hm; exact Pulls.nil _
  | @cons m m₁ m₂ x xs e _ ih =>
    subst hm
    exact Pulls.cons
      (by simp [Layer.stack, stack.Stack.Insts.Fictionet_coreSourceDown.next, e])
      (ih { s with lower := { s.lower with machine := m₁ } } rfl)

/-- The stack's upward outputs are the pair's: the upper machine's. -/
theorem up_refines (h₂ : SourceRefines u.up Sp₂.up R₂) (J : Joint Sp₁ Sp₂ f g) :
    SourceRefines (l.stack u ad).up (Spec.stack J).up (stackR (Ad := Ad) R₁ R₂) := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  · rintro s ⟨a₁, a₂⟩ ⟨r₁, r₂⟩
    obtain ⟨o, m', ef, ed, en⟩ := h₂.front s.upper.machine a₂ r₂
    exact ⟨o, { s with upper := { s.upper with machine := m' } },
      by simp [Layer.stack, stack.Stack.Insts.Fictionet_coreSourceUp.front, ef],
      by simp [Layer.stack, stack.Stack.Insts.Fictionet_coreSourceUp.discard, ed],
      by simp [Layer.stack, stack.Stack.Insts.Fictionet_coreSourceUp.next, en]⟩
  · rintro s ⟨a₁, a₂⟩ ⟨r₁, r₂⟩
    obtain ⟨o, m', a₂', e, k, r₂'⟩ := h₂.next s.upper.machine a₂ r₂
    exact ⟨o, { s with upper := { s.upper with machine := m' } }, (a₁, a₂'),
      by simp [Layer.stack, stack.Stack.Insts.Fictionet_coreSourceUp.next, e], ⟨a₂', k, rfl⟩,
      r₁, r₂'⟩
  · rintro s ⟨a₁, a₂⟩ ⟨r₁, r₂⟩
    obtain ⟨sl, e, k⟩ := h₂.ready s.upper.machine a₂ r₂
    refine ⟨sl, e, fun n hn => ?_⟩
    obtain ⟨m', e', p⟩ := k n hn
    exact ⟨{ s with upper := { s.upper with machine := m' } },
      by simp [Layer.stack, stack.Stack.Insts.Fictionet_coreSourceUp.skip, e'],
      pulls_stack_up p s rfl⟩

/-- The stack's downward outputs are the pair's: the lower machine's. -/
theorem down_refines (h₁ : SourceRefines l.down Sp₁.down R₁) (J : Joint Sp₁ Sp₂ f g) :
    SourceRefines (l.stack u ad).down (Spec.stack J).down (stackR (Ad := Ad) R₁ R₂) := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  · rintro s ⟨a₁, a₂⟩ ⟨r₁, r₂⟩
    obtain ⟨o, m', ef, ed, en⟩ := h₁.front s.lower.machine a₁ r₁
    exact ⟨o, { s with lower := { s.lower with machine := m' } },
      by simp [Layer.stack, stack.Stack.Insts.Fictionet_coreSourceDown.front, ef],
      by simp [Layer.stack, stack.Stack.Insts.Fictionet_coreSourceDown.discard, ed],
      by simp [Layer.stack, stack.Stack.Insts.Fictionet_coreSourceDown.next, en]⟩
  · rintro s ⟨a₁, a₂⟩ ⟨r₁, r₂⟩
    obtain ⟨o, m', a₁', e, k, r₁'⟩ := h₁.next s.lower.machine a₁ r₁
    exact ⟨o, { s with lower := { s.lower with machine := m' } }, (a₁', a₂),
      by simp [Layer.stack, stack.Stack.Insts.Fictionet_coreSourceDown.next, e], ⟨a₁', k, rfl⟩,
      r₁', r₂⟩
  · rintro s ⟨a₁, a₂⟩ ⟨r₁, r₂⟩
    obtain ⟨sl, e, k⟩ := h₁.ready s.lower.machine a₁ r₁
    refine ⟨sl, e, fun n hn => ?_⟩
    obtain ⟨m', e', p⟩ := k n hn
    exact ⟨{ s with lower := { s.lower with machine := m' } },
      by simp [Layer.stack, stack.Stack.Insts.Fictionet_coreSourceDown.skip, e'],
      pulls_stack_down p s rfl⟩

/-- The stack's wake is the pair's: the first moment there is when an item
can cross between the two machines, else the earlier of their wakes. -/
theorem wake_refines (h₁ : Refines l Sp₁ R₁) (h₂ : Refines u Sp₂ R₂)
    (ha : AdapterRefines ad f g) (J : Joint Sp₁ Sp₂ f g) (Ev : Spec.Even Sp₁ Sp₂ f g) :
    WakeRefines (l.stack u ad).wake (Spec.stack J).wake (stackR R₁ R₂) := by
  rintro s a ⟨r₁, r₂⟩
  obtain ⟨b₁, e₁, k₁⟩ := offers_spec (side_up_refines h₁.up ha.up ha.up_ref)
    (side_holds_up (ad := ad) (f := f) h₁.holdsUp) h₂.roomBelow s.lower a.1 s.upper.machine
    a.2 r₁ r₂ (Ev.up a.1 a.2)
  obtain ⟨b₂, e₂, k₂⟩ := offers_spec (side_down_refines h₂.down ha.down ha.down_ref)
    (side_holds_down (ad := ad) (g := g) h₂.holdsDown) h₁.roomAbove s.upper a.2
    s.lower.machine a.1 r₂ r₁ (Ev.down a.1 a.2)
  have w₁ := h₁.wake _ _ r₁
  have w₂ := h₂.wake _ _ r₂
  show stack.Stack.Insts.Fictionet_coreWake.wake ad l.holdsUp l.up l.roomAbove l.wake
    u.roomBelow u.holdsDown u.down u.wake s = ok (Sp₁.stackWake Sp₂ f g a)
  unfold stack.Stack.Insts.Fictionet_coreWake.wake
  cases b₁ with
  | true =>
    have cross : Sp₁.crossing Sp₂ f g a := Or.inl (k₁.mp rfl)
    simp [e₁, Spec.stackWake, cross]
  | false =>
    have no₁ : ¬ (Sp₁.up.map f).fits a.1 (Sp₂.roomBelow a.2) := fun h => by cases k₁.mpr h
    cases b₂ with
    | true =>
      have cross : Sp₁.crossing Sp₂ f g a := Or.inr (k₂.mp rfl)
      simp [e₁, e₂, Spec.stackWake, cross]
    | false =>
      have no₂ : ¬ (Sp₂.down.map g).fits a.2 (Sp₁.roomAbove a.1) := fun h => by
        cases k₂.mpr h
      have still : ¬ Sp₁.crossing Sp₂ f g a := fun h => h.elim no₁ no₂
      simp [e₁, e₂, w₁, w₂, earliest_spec, Spec.stackWake, still]

/-- Composition. If each machine refines its spec and the adapter is `f` and
`g`, then for any joint rank of the two specs, and rooms that answer every
item a giver may give next alike (`Spec.Even`, which every pair of
machines that give one item at a time has), the `Stack` of the two machines
refines the pair's spec. Every step of the stack, from below or from above,
returns: that is the joint rank's work. Each step ends with both machines at
rest, having stepped a machine only for a reason: that is the two specs'
progress laws at work. The stack is a two-way machine like its parts, so
this theorem applies again with the stack as the lower or the upper machine. -/
theorem stack_refines (h₁ : Refines l Sp₁ R₁) (h₂ : Refines u Sp₂ R₂)
    (ha : AdapterRefines ad f g) (L₁ : Sp₁.Laws) (L₂ : Sp₂.Laws)
    (P₁ : Sp₁.Progress) (P₂ : Sp₂.Progress) (J : Joint Sp₁ Sp₂ f g)
    (Ev : Spec.Even Sp₁ Sp₂ f g) :
    Refines (l.stack u ad) (Spec.stack J) (stackR R₁ R₂) where
  below := step_below_spec h₁ h₂ ha L₁ L₂ P₁ P₂ J Ev
  above := step_above_spec h₁ h₂ ha L₁ L₂ P₁ P₂ J Ev
  up := up_refines h₂.up J
  down := down_refines h₁.down J
  roomBelow :=
    ⟨fun s a x r => h₁.roomBelow.room_for s.lower.machine a.1 x r.1,
      fun s a r => h₁.roomBelow.room s.lower.machine a.1 r.1⟩
  roomAbove :=
    ⟨fun s a w r => h₂.roomAbove.room_for s.upper.machine a.2 w r.2,
      fun s a r => h₂.roomAbove.room s.upper.machine a.2 r.2⟩
  holdsUp := fun s a r => h₂.holdsUp s.upper.machine a.2 r.2
  holdsDown := fun s a r => h₁.holdsDown s.lower.machine a.1 r.1
  wake := wake_refines h₁ h₂ ha J Ev

/-- Builds both machines and stacks them. Refuses when either is refused. -/
def stackNew {Cfg₁ Cfg₂ : Type} (new₁ : Cfg₁ → Result (Option L))
    (new₂ : Cfg₂ → Result (Option U)) (adapter : Ad) (cfg : Cfg₁ × Cfg₂) :
    Result (Option (stack.Stack L U Ad)) := do
  let lower ← new₁ cfg.1
  let upper ← new₂ cfg.2
  match lower, upper with
  | some lower, some upper => do
    let s ← stack.Stack.with_adapter lower upper adapter
    ok (some s)
  | _, _ => ok none

/-- Two machines that start in their specs start, stacked, in the pair's.
The stack is refused only when one of its machines is. -/
theorem stack_starts {Cfg₁ Cfg₂ : Type} {new₁ : Cfg₁ → Result (Option L)}
    {new₂ : Cfg₂ → Result (Option U)} {Sp₁ : Cfg₁ → Spec A₁ B X Y D}
    {Sp₂ : Cfg₂ → Spec A₂ X' Uo W Y'} {V₁ : Cfg₁ → Prop} {V₂ : Cfg₂ → Prop}
    (h₁ : Starts new₁ Sp₁ R₁ V₁) (h₂ : Starts new₂ Sp₂ R₂ V₂) (adapter : Ad)
    (J : ∀ cfg : Cfg₁ × Cfg₂, Joint (Sp₁ cfg.1) (Sp₂ cfg.2) f g) :
    Starts (stackNew new₁ new₂ adapter) (fun cfg => Spec.stack (J cfg))
      (stackR (Ad := Ad) R₁ R₂) (fun cfg => V₁ cfg.1 ∧ V₂ cfg.2) := by
  intro cfg
  obtain ⟨r₁, e₁, s₁⟩ := h₁ cfg.1
  obtain ⟨r₂, e₂, s₂⟩ := h₂ cfg.2
  cases r₁ with
  | none => exact ⟨none, by cases r₂ <;> simp [stackNew, e₁, e₂], fun v => s₁ v.1⟩
  | some lower =>
    cases r₂ with
    | none => exact ⟨none, by simp [stackNew, e₁, e₂], fun v => s₂ v.2⟩
    | some upper =>
      obtain ⟨a₁, i₁, q₁⟩ := s₁
      obtain ⟨a₂, i₂, q₂⟩ := s₂
      obtain ⟨s, es, hl, hu⟩ := with_adapter_spec lower upper adapter
      refine ⟨some s, by simp [stackNew, e₁, e₂, es], (a₁, a₂), ⟨i₁, i₂⟩, ?_⟩
      show R₁ s.lower.machine a₁ ∧ R₂ s.upper.machine a₂
      rw [hl, hu]
      exact ⟨q₁, q₂⟩

end Stack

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
