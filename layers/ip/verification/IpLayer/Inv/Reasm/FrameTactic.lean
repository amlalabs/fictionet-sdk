import PartFrame
import IpLayer.Inv.Reasm.SlotWf
import IpLayer.Inv.Reasm.Inv
import IpLayer.Inv.Reasm.SlotMatches
import IpLayer.Inv.Reasm.SlotGathering

/-! # Tactics for the reassembly frames

`reasm_same [e₁, …]` closes a frame's `same` premise,
`∀ p, p ∉ changed → p.Same …`, for any of the reassembly frames: a part in
`changed` is dismissed by `decide`, and every other part is closed by `rfl`,
by one of the step's equations `e₁, …` (either way round), or by rewriting
with them.

`reasm_rest` opens a frame's `rest` premise field by field: a field that reads
nothing the step changed is dismissed by `decide`, and each touched field is
left as a goal tagged with its field name (`case slotWf => …`), stated as in
the invariant. -/

set_option autoImplicit false

namespace IpLayerReassemble

/-- Close `∀ p, p ∉ changed → p.Same …` part by part. `[e₁, …]` are the step's
equations: a kept part not closed by `rfl` is closed by one of them, or
rewritten with each that applies, in order (forwards, else backwards), and
then closed. -/
syntax (name := reasmSame) "reasm_same" (" [" term,* "]")? : tactic

/-- Split a read into its parts: `cases p`, then the `Part`, `SlotPart` or `EntryPart` inside. -/
macro "reasm_cases_read" p:ident : tactic =>
  `(tactic| (cases $p:ident <;> (try cases ‹ReasmRecord.Part›) <;>
      (try cases ‹ReasmRecord.SlotPart›) <;> (try cases ‹IpRecord.EntryPart›)))

macro_rules
  | `(tactic| reasm_same) =>
    `(tactic| (intro p hp; reasm_cases_read p <;> first
        | (exfalso; revert hp; decide)
        | rfl
        | (intro _ _; rfl)))
  | `(tactic| reasm_same [$eqs,*]) => do
    let exacts ← PartFrame.exactEach eqs.getElems
    let rws ← PartFrame.rewriteEach eqs.getElems false
    let rwsRev ← PartFrame.rewriteEach eqs.getElems true
    `(tactic| (intro p hp; reasm_cases_read p <;> first
        | (exfalso; revert hp; decide)
        | rfl
        | (intro _ _; rfl)
        | $exacts:tactic
        | (simp only [ReasmRecord.Part.Same, ReasmRecord.SlotPart.Same, IpRecord.EntryPart.Same,
            SlotWfFrame.SlotRead.Same, SlicesFrame.SlicesRead.Same, InvFrame.InvRead.Same,
            SlotMatchesFrame.MatchRead.Same, SlotGatheringFrame.GatherRead.Same];
           first
            | done
            | rfl
            | $exacts:tactic
            | ($rws:tactic; first | done | rfl)
            | ($rwsRev:tactic; first | done | rfl))))

/-- Leave one goal per touched field of a reassembly invariant. -/
macro "reasm_rest" : tactic =>
  `(tactic| (intro f hf; cases f; (try (case' nt g => cases g)); all_goals first
      | (exfalso; revert hf; decide)
      | (try dsimp (config := { proj := false, zeta := false }) only
          [SlotWfFrame.Fld.holds, SlotWfFrame.NtFld.holds, SlicesFrame.Fld.holds,
            SlicesFrame.Fld.holdsExc, WfFrame.Fld.holds, WfFrame.Fld.holdsExc,
            InvFrame.Fld.holds, SlotMatchesFrame.Fld.holds, SlotGatheringFrame.Fld.holds])))

end IpLayerReassemble
