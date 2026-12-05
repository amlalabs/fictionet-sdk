module
public import FictionetCodec
public import Machine
@[expose] public section

/-! # A translated source meets an outlet

The byte machines of `base/codec/src/machine.rs` pull their inputs from a
`Source` and say whether they hold an output (`Holds`). `SourceRefines`
says that a translated source gives what an outlet of `Machine.lean`
allows, whether a taker pulls one item at a time, reads a batch with
`ready` and `skip`, or reads an item in place with `front` and `discard`.
`HoldsRefines` says that a translated `holds` answers as the outlet does.
`ready_default` and `octets_default` are the trait's defaults. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_codec.machine

namespace Machines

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

/-- No octets: the two empty pieces. -/
def noOctets : Slice U8 × Slice U8 :=
  (Array.to_slice (Std.Array.empty U8), Array.to_slice (Std.Array.empty U8))

/-- A source that keeps no octets shows none beside its items. -/
theorem octets_default {S : Type} (T : Type) (s : S) :
    Source.octets.default T s = ok noOctets := by
  simp [Source.octets.default, noOctets, lift]

/-- A default `ready` shows nothing, so it agrees with its own pulls. -/
theorem ready_default {S T : Type} {src : Source S T} {B : Type} {Rs : S → B → Prop}
    (hr : src.ready = Source.ready.default T) (hk : src.skip = Source.skip.default T)
    (s : S) (b : B) (_ : Rs s b) :
    ∃ sl, src.ready s = ok sl ∧
      ∀ n : Usize, n.val ≤ sl.val.length → ∃ s', src.skip s n = ok s' ∧
        Pulls src s (sl.val.take n.val) s' := by
  refine ⟨_, by rw [hr]; rfl, fun n hn => ⟨s, by rw [hk]; rfl, ?_⟩⟩
  simp [Array.to_slice] at hn
  simp [hn]
  exact Pulls.nil _

end Machines
