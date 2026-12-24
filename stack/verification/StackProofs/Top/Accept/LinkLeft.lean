import StackProofs.Acceptance.ControlOwed
import StackProofs.Top.Glue.PollNetTraceStartReached
import StackProofs.Top.Glue.PollNetTraceSteps

/-! # Every frame Link leaves alone is a control frame left while its rules are not finished

At every state reached by public calls, the model's Link log and boundary events satisfy
`StackAccept.LeftOnly` under Link's form (`linkConfigRfc m.base.linkCfg`), with `busy` stating that
the Link rules are not finished (`PublicReached.link_left`, `link_left_from`, `link_left_run`).

NOT PROVED HERE:
- The IP and TCP `LeftOnly` clauses (`RecordsHold.ipLeft`, `RecordsHold.tcpLeft`) wait for the
  IP and TCP top-layer lemmas; no premise is put in their place.
- Lifting Link's `LeftOnly` from the model's `linkConfigRfc m.base.linkCfg` and `m.linkLog` to
  `RecordsHold.linkLeft` over `linkRules s` and `r.linkLog = (m.linkLog.drop n).map linkEventOf`
  waits for the Link form and start-tick bridge.
- Stating the run theorem over `ProgramTrace` waits for `ProgramTrace` to land on this base. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- At every reached state, every frame Link left alone is a control frame left while Link's rules
were not finished. -/
theorem PublicReached.link_left {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) :
    LeftOnly (linkConfigRfc m.base.linkCfg) _root_.Link.Calls.linkReading
      (fun log _ => ¬ (linkConfigRfc m.base.linkCfg).Finished log) m.linkLog m.linkEvents := by
  have left := reached.linkLeft
  rw [m.base.linkRfc] at left
  exact left

/-- At `state`, Link's `LeftOnly` clause holds of every model that reaches `state`. -/
def LinkLeftAt (p : PublicProfile) (state : p.State) : Prop :=
  (∃ m, PublicReached p state m) ∧
    ∀ m : PublicModel p, PublicReached p state m →
      LeftOnly (linkConfigRfc m.base.linkCfg) _root_.Link.Calls.linkReading
        (fun log _ => ¬ (linkConfigRfc m.base.linkCfg).Finished log) m.linkLog m.linkEvents

/-- Link's `LeftOnly` clause at every state of a trace of public calls. -/
def LinkLeftFrom : {before after : p.State} → PublicTrace p before after → Prop
  | state, _, .nil _ => LinkLeftAt p state
  | before, _, .cons _ rest => LinkLeftAt p before ∧ LinkLeftFrom rest

/-- From any reached state, every state along any trace of public calls satisfies `LinkLeftAt`. -/
theorem link_left_from {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p}, PublicReached p before m → LinkLeftFrom calls := by
  induction calls with
  | nil state =>
    intro m reached
    exact ⟨⟨m, reached⟩, fun _ r => r.link_left⟩
  | cons call rest ih =>
    intro m reached
    obtain ⟨next, _, _, there⟩ := public_call_steps call reached
    exact ⟨⟨⟨m, reached⟩, fun _ r => r.link_left⟩, ih there⟩

/-- From a network made by the public constructor, every state of every trace satisfies Link's
`LeftOnly` clause. -/
theorem link_left_run {initial final : p.State} (start : PublicNetStart p initial)
    (calls : PublicTrace p initial final) : LinkLeftFrom calls := by
  obtain ⟨_, _, reached⟩ := public_net_constructed_reached start
  exact link_left_from calls reached

#print axioms PublicReached.link_left
#print axioms link_left_from
#print axioms link_left_run

end StackAccept
