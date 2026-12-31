import StackProofs.Top.Accept.TellsOne
import StackProofs.Top.Accept.LimitHeld
import StackProofs.Top.Accept.SettingsTold
import StackProofs.Top.Accept.LimitAfterCall

/-! # The receive limit the program knows stays the one the stack holds

What a call tells keeps the limit of the ledger (`TellsOne.limit`), and `Program.after` writes the limit a
`set_receive_limit` asked. So the program's limit is Link's after a call when Link's is the limit asked
after `set_receive_limit` and the one before after every other call.

Link's limit after a call is `PublicCall.limit_after` (`LimitAfterCall.lean`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- **The receive limit the program knows is the one the stack holds after a call.** -/
theorem LimitHeld.step {before after : p.State} {m : PublicModel p} {call : PublicCall p before after}
    (reached : PublicReached p before m)
    {o : Offsets} {s : Settings} {r r' more : Records} {g told : Program} {step : Step} {tcpNow : Nat}
    (held : LimitHeld before g) (shown : StepOf call step) (tells : TellsOne o s r more g told step) :
    LimitHeld after (told.after o s step r' more tcpNow) := by
  have native := PublicCall.limit_after call reached
  have text := tells.limit
  obtain ⟨c, now, read, wrote, refused, addressing⟩ := step
  have said : c = shownBy call := shown.said
  rw [← said] at native
  unfold LimitHeld at held ⊢
  cases c with
  | receiveLimit limit => exact (Library.ok_inj native).symm
  | _ => exact text.trans (held.trans (Library.ok_inj native).symm)

end StackAccept
