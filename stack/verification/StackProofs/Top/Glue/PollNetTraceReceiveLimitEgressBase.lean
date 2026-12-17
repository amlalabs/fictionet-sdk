import StackProofs.Top.Glue.PollNetTraceReceiveLimitTimersBase
import Library

/-! # Calls that answer beside the link, the same under any receive limit

See `PollNetTraceReceiveLimitTimersBase.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree

set_option autoImplicit false

namespace StackGlue.Poll.ReceiveLimit

/-- A link with what it wrote: the receive limit `d` on that link. -/
def limitFst {M A N O N6 R6 D6 Ow OU : Type} {β : Type} (d : Usize) (p : Link M A N O N6 R6 D6 Ow OU × β) : Link M A N O N6 R6 D6 Ow OU × β :=
  (withLimit d p.1, p.2)

/-- An answer, a link and what it wrote: the receive limit `d` on that link. -/
def limitMid {M A N O N6 R6 D6 Ow OU : Type} {α β : Type} (d : Usize) (p : α × Link M A N O N6 R6 D6 Ow OU × β) : α × Link M A N O N6 R6 D6 Ow OU × β :=
  (p.1, withLimit d p.2.1, p.2.2)

/-- `call` gives the same answer with any receive limit, and its link has the
limit it came with. `put d answer` is `answer` with the limit `d` on its link. -/
def KeptBy {M A N O N6 R6 D6 Ow OU : Type} {β : Type} (put : Usize → β → β) (call : Link M A N O N6 R6 D6 Ow OU → Result β) : Prop :=
  ∀ {before : Link M A N O N6 R6 D6 Ow OU} {answer : β}, call before = ok answer →
    (∀ limit : Usize, call (withLimit limit before) = ok (put limit answer)) ∧
      put before.receive_limit answer = answer

/-- A call that gives its own receive limit back to a run that does not read it. -/
theorem keptBy_of_free {M A N O N6 R6 D6 Ow OU : Type} {β : Type} {put : Usize → β → β}
    {call callN : Link M A N O N6 R6 D6 Ow OU → Result β} (over : ∀ d e answer, put d (put e answer) = put d answer)
    (own : ∀ s : Link M A N O N6 R6 D6 Ow OU, withLimit s.receive_limit s = s)
    (free : ∀ (s : Link M A N O N6 R6 D6 Ow OU) (limit : Usize),
      call (withLimit limit s) = (callN (withLimit 0#usize s) >>= fun r => ok (put limit r))) :
    KeptBy put call := by
  intro before answer run
  have same := free before before.receive_limit
  rw [own, run] at same
  obtain ⟨plain, ran, rfl⟩ : ∃ plain, callN (withLimit 0#usize before) = ok plain ∧
      put before.receive_limit plain = answer := by
    obtain ⟨plain, ran, same⟩ := Library.bind_ok_inv same.symm
    exact ⟨plain, ran, Library.ok_inj same⟩
  refine ⟨fun limit => ?_, over _ _ _⟩
  rw [free before limit, ran, over, bind_tc_eq, Std.bind_ok]

end StackGlue.Poll.ReceiveLimit
