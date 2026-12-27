import FictionetLayerLink
import LinkLayer.Effect.MarkFree.Base
import Library

/-! # The deferral mark, kept by every call but `deferred` and `unblocked`

`deferred` (the deferral mark) says at what time the layer below last deferred a frame of the link's. The files
under `MarkKept/` prove for each translated function that those calls run that its link has the mark it came
with. A function whose effect is stated elsewhere is read from there; another one's own body is read here, by
`mark_walk`: where a step of the body gives a link, that link keeps the mark first, and the rest goes on from it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkMarkKept

variable {M A N O N6 R6 D6 Ow OU α β : Type}

/-- A type whose values hold one link, or a tuple with such a value: its mark. -/
class Marked (α : Type) where
  mark : α → When

export Marked (mark)

instance : Marked (Link M A N O N6 R6 D6 Ow OU) := ⟨(·.deferred)⟩
instance [Marked β] : Marked (α × β) := ⟨(mark ·.2)⟩
instance (priority := low) [Marked α] : Marked (α × β) := ⟨(mark ·.1)⟩

/-- A step that gives no link. -/
theorem of_bind {m : Result α} {k : α → Result β} {r : β} {P : Prop} (then_ : ∀ a, k a = ok r → P) :
    Std.bind m k = ok r → P := by
  intro run
  obtain ⟨a, -, run⟩ := Library.bind_ok_inv run
  exact then_ a run

/-- A step that gives a link: its mark is `d`, and the rest goes on from there. -/
theorem bind_marked [Marked α] {m : Result α} {k : α → Result β} {r : β} {d : When} {P : Prop}
    (step : ∀ a, m = ok a → mark a = d) (then_ : ∀ a, mark a = d → k a = ok r → P) :
    Std.bind m k = ok r → P := by
  intro run
  obtain ⟨a, ran, run⟩ := Library.bind_ok_inv run
  exact then_ a (step a ran) run

theorem of_ite {c : Prop} [Decidable c] {a b : Result β} {r : β} {P : Prop} (yes : a = ok r → P)
    (no : b = ok r → P) : (if c then a else b) = ok r → P := by
  split
  · exact yes
  · exact no

/-- A function that is mark-free (`LinkMarkFree`) keeps the mark. -/
theorem of_free {m n : Result (Link M A N O N6 R6 D6 Ow OU)} {d : When} {r}
    (free : m = n >>= fun r => ok (LinkMarkFree.withMark d r)) (run : m = ok r) : r.deferred = d := by
  obtain ⟨_, -, is⟩ := Library.bind_ok_inv (free.symm.trans run)
  cases Library.ok_inj is
  rfl

macro "mark_here" : tactic => `(tactic| first | assumption | rfl | (dsimp only; first | assumption | rfl))

macro "mark_plain" : tactic => `(tactic| try simp only [mark, bind_tc_eq, LinkMarkFree.uncurry_eta, lift, Std.bind_ok])

/-- Walks a body: `d` is the mark the link came with, and the terms are the facts of the functions it calls. -/
syntax "mark_walk" term:max "[" term,* "]" : tactic

macro_rules
  | `(tactic| mark_walk $d [$ls,*]) => do
    let ls := ls.getElems
    `(tactic| (
      mark_plain
      repeat' (first
        | (with_reducible refine bind_marked (d := $d) (fun _ => ?_) (fun _ _ => ?_) <;> mark_plain)
        | (with_reducible refine of_bind (fun _ => ?_) <;> mark_plain)
        | (with_reducible refine of_ite ?_ ?_)
        | (with_reducible split <;> mark_plain))
      all_goals intro run
      all_goals first
        | (cases Library.ok_inj run; mark_here)
        $[| (refine Eq.trans ($ls run) ?_; mark_here)]*))

end LinkMarkKept
