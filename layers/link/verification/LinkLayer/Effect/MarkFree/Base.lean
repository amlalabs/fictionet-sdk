import FictionetLayerLink
import Library

/-! # The deferral mark, read only by `prepare` and `wake`

`deferred` (the deferral mark) is written by `deferred` and `unblocked` and
read only by `prepare` and `wake`. `withMark d s` is the link `s` with the mark
`d`. A translated function is mark-free when its run on a link with mark `d`
is its run on the same link with the mark cleared, with `d` put back on what
it returns: `f (withMark d s) = fN (withMark .Never s) >>= (mark d)`, where
`fN` is `f` with the mark cleared on what it returns. The files under
`MarkFree/` prove this for every translated function that `advance`,
`timers` and `prune_owed` call with the link, stated on `Link.mk` so that
each lemma rewrites its calls in its callers. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkMarkFree

/-- The link `s` with the deferral mark `d`. -/
def withMark {M A N O N6 R6 D6 Ow OU : Type} (d : When) (s : Link M A N O N6 R6 D6 Ow OU) : Link M A N O N6 R6 D6 Ow OU :=
  { s with deferred := d }

/-- A pair whose second part is a link: the mark `d` on that link. -/
def markSnd {M A N O N6 R6 D6 Ow OU : Type} {α : Type} (d : When) (p : α × Link M A N O N6 R6 D6 Ow OU) : α × Link M A N O N6 R6 D6 Ow OU :=
  (p.1, withMark d p.2)

/-- The 28 fields of a link, as the translated loops return them. -/
abbrev Row (M A N O N6 R6 D6 Ow OU : Type) : Type :=
  (Medium) × (Usize) × (U32) × (Array U8 6#usize) × (A) × (Usize) × (A) × (Usize) × (Usize) × (N) × (Usize) × (NeighbourHint) × (U64) × (U64) × (nd.Nd M A N O N6 R6 D6 Ow OU) × (Ow) × (Usize) × (Usize) × (OU) × (Usize) × (Usize) × (Usize) × (U64) × (U64) × (U64) × (When) × (When) × (When)

/-- The mark `d` in a row. -/
def markRow {M A N O N6 R6 D6 Ow OU : Type} (d : When) (t : Row M A N O N6 R6 D6 Ow OU) : Row M A N O N6 R6 D6 Ow OU :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, d, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

/-- The 51 fields of a link with its ND state's fields inline, as
`timers`'s first loop returns them. -/
abbrev Row49 (_M A N O N6 R6 D6 Ow OU : Type) : Type :=
  (Medium) × (Usize) × (U32) × (Array U8 6#usize) × (A) × (Usize) × (A) × (Usize) × (Usize) × (N) × (Usize) × (NeighbourHint) × (U64) × (U64) × (O) × (Usize) × (N6) × (R6) × (U64) × (U64) × (U64) × (U8) × (U32) × (U8) × (U8) × (U64) × (fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) × (fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) × (U64) × (U128) × (Usize) × (D6) × (nd.Enabled) × (U64) × (U64) × (When) × (When) × (Usize) × (Ow) × (Usize) × (Usize) × (OU) × (Usize) × (Usize) × (Usize) × (U64) × (U64) × (U64) × (When) × (When) × (When)

/-- The mark `d` in a 51-field row. -/
def markRow49 {M A N O N6 R6 D6 Ow OU : Type} (d : When) (t : Row49 M A N O N6 R6 D6 Ow OU) : Row49 M A N O N6 R6 D6 Ow OU :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, d, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

theorem ite_bind {α β : Type} (c : Prop) [Decidable c] (x y : Result α) (f : α → Result β) :
    Std.bind (if c then x else y) f = if c then Std.bind x f else Std.bind y f := by
  split <;> rfl

theorem ite_congr' {α : Type} {c : Prop} [Decidable c] {a b a' b' : Result α}
    (h1 : c → a = a') (h2 : ¬ c → b = b') : (if c then a else b) = if c then a' else b' := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc]; exact h1 hc
  · rw [ite_eq_right hc, ite_eq_right hc]; exact h2 hc

theorem ite_bind_congr {α β : Type} {c : Prop} [Decidable c] {a b : Result β} {a' b' : Result α}
    {k : α → Result β} (h1 : c → a = Std.bind a' k) (h2 : ¬ c → b = Std.bind b' k) :
    (if c then a else b) = Std.bind (if c then a' else b') k := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc]; exact h1 hc
  · rw [ite_eq_right hc, ite_eq_right hc]; exact h2 hc

theorem uncurry_eta {α β γ : Type _} (f : α → β → γ) (x : α × β) :
    Std.uncurry f x = f x.1 x.2 := by
  cases x; rfl

theorem bind_congr' {α β : Type} {m : Result α} {k k' : α → Result β} (h : ∀ x, k x = k' x) :
    Std.bind m k = Std.bind m k' := by
  rw [funext h]

/-- Close `f (Link.mk … d …) … = fN (Link.mk … .Never …) … >>= …` after unfolding
`f` and `fN`, with the callees' mark-free lemmas `ls`: both sides are put in
the same form, then compared bind by bind and branch by branch. -/
macro "mark_free" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [$ls,*, withMark, markSnd, markRow, markRow49, uncurry_eta, bind_tc_eq, Std.bind_assoc,
    Std.bind_ok, ite_bind, ↓reduceIte]
  repeat' (first
    | rfl
    | (refine bind_congr' (fun _ => ?_)
       try simp only [$ls,*, withMark, markSnd, markRow, markRow49, uncurry_eta, bind_tc_eq, Std.bind_assoc,
         Std.bind_ok, ite_bind, ↓reduceIte])
    | (refine ite_congr' (fun _ => ?_) (fun _ => ?_) <;>
       try simp only [$ls,*, withMark, markSnd, markRow, markRow49, uncurry_eta, bind_tc_eq, Std.bind_assoc,
         Std.bind_ok, ite_bind, ↓reduceIte])
    | (split <;> try simp only [$ls,*, withMark, markSnd, markRow, markRow49, uncurry_eta, bind_tc_eq,
         Std.bind_assoc, Std.bind_ok, ite_bind, ↓reduceIte, *]))))

/-- `mark_free` for a large body: no `if` is pushed into the binds after it
(which would copy what follows into both branches); an `if` that ends a
body is compared branch by branch. -/
macro "mark_free_lite" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [$ls,*, withMark, markSnd, markRow, markRow49, uncurry_eta, bind_tc_eq, Std.bind_assoc,
         Std.bind_ok, ↓reduceIte]
  repeat' (first
    | rfl
    | (refine bind_congr' (fun _ => ?_)
       try simp only [$ls,*, withMark, markSnd, markRow, markRow49, uncurry_eta, bind_tc_eq, Std.bind_assoc,
         Std.bind_ok, ↓reduceIte])
    | (refine ite_congr' (fun _ => ?_) (fun _ => ?_) <;>
       try simp only [$ls,*, withMark, markSnd, markRow, markRow49, uncurry_eta, bind_tc_eq, Std.bind_assoc,
         Std.bind_ok, ↓reduceIte])
    | (refine ite_bind_congr (fun _ => ?_) (fun _ => ?_) <;>
       try simp only [$ls,*, withMark, markSnd, markRow, markRow49, uncurry_eta, bind_tc_eq, Std.bind_assoc,
         Std.bind_ok, ↓reduceIte])
    | (split <;> try simp only [$ls,*, withMark, markSnd, markRow, markRow49, uncurry_eta, bind_tc_eq,
         Std.bind_assoc, Std.bind_ok, ↓reduceIte, *]))))

end LinkMarkFree
