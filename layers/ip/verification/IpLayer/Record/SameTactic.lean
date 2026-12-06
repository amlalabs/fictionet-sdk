import PartFrame
import IpLayer.Record.Ip
import IpLayer.Record.Spec

/-! # `ip_frame_same`: the parts a step keeps

`ip_frame_same [e₁, …]` closes a frame lemma's `same` or `specSame` premise,
`∀ p, p ∉ changed → p.Same s s'` for native `Part`s or RFC-state
`SpecPart`s: a part in `changed` is dismissed by `decide`, and every other
part is closed by `rfl`, by one of the step's equations `e₁, …` (either way
round), or by rewriting with them. -/

set_option autoImplicit false

namespace IpRecord

/-- Close `∀ p, p ∉ changed → p.Same s s'` part by part. `[e₁, …]` are the
step's equations: a kept part not closed by `rfl` is closed by one of them,
or rewritten with each that applies, in order, and then closed. -/
syntax (name := ipFrameSame) "ip_frame_same" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| ip_frame_same) =>
    `(tactic| (intro p hp; cases p <;> first
        | (exfalso; revert hp; decide)
        | rfl))
  | `(tactic| ip_frame_same [$eqs,*]) => do
    let exacts ← PartFrame.exactEach eqs.getElems
    let rws ← PartFrame.rewriteEach eqs.getElems
    `(tactic| (intro p hp; cases p <;> first
        | (exfalso; revert hp; decide)
        | rfl
        | $exacts:tactic
        | (simp only [IpRecord.Part.Same, IpRecord.SpecPart.Same]; $rws:tactic; done)))

end IpRecord
