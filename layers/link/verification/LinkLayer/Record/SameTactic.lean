import LinkLayer.Record.Keeps
import LinkLayer.Record.Spec

/-! # `frame_same`: the parts a step keeps

`frame_same [e₁, …]` closes a frame lemma's `same` or `specSame` premise,
`∀ p, p ∉ changed → p.Same s s'` for native `Part`s or RFC-state
`SpecPart`s: a part in `changed` is dismissed by `decide`, and every other
part is closed by `rfl` or by rewriting with the step's equations `e₁, …`.
`frame_same using k [e₁, …]` first closes each part `k : Keeps cs s s'`
keeps (`p ∉ cs`). -/

set_option autoImplicit false

namespace LinkRecord

/-- Close `∀ p, p ∉ changed → p.Same s s'` part by part. `[e₁, …]` are the
step's equations: a kept part not closed by `rfl` is rewritten with each
equation that applies, in order, and then closed. -/
syntax (name := frameSame) "frame_same" (" using " term)? (" [" term,* "]")? : tactic

open Lean in
/-- `(try rw [e₁]); …; (try rw [eₙ])`. -/
def rewriteEach (eqs : Array Term) : MacroM (TSyntax `tactic) := do
  let mut tac ← `(tactic| skip)
  for e in eqs do
    tac ← `(tactic| ($tac; try rw [$e:term]))
  return tac

macro_rules
  | `(tactic| frame_same) =>
    `(tactic| (intro p hp; cases p <;> first
        | (exfalso; revert hp; decide)
        | rfl))
  | `(tactic| frame_same [$eqs,*]) => do
    let rws ← rewriteEach eqs.getElems
    `(tactic| (intro p hp; cases p <;> first
        | (exfalso; revert hp; decide)
        | rfl
        | (simp only [LinkRecord.Part.Same, LinkRecord.SpecPart.Same]; $rws:tactic; done)))
  | `(tactic| frame_same using $k) =>
    `(tactic| (intro p hp; have hk := $k p; cases p <;> first
        | (exfalso; revert hp; decide)
        | exact hk (by decide)
        | rfl))
  | `(tactic| frame_same using $k [$eqs,*]) => do
    let rws ← rewriteEach eqs.getElems
    `(tactic| (intro p hp; have hk := $k p; cases p <;> first
        | (exfalso; revert hp; decide)
        | exact hk (by decide)
        | rfl
        | (simp only [LinkRecord.Part.Same, LinkRecord.SpecPart.Same]; $rws:tactic; done)))

end LinkRecord
