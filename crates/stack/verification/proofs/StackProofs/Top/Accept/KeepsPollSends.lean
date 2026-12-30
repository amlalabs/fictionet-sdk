import StackProofs.Top.Accept.FinishedPoll
import StackProofs.Top.Accept.SettledPoll
import StackProofs.Top.Accept.TurnsLeft

/-! # `poll` and `poll_egress` keep the ledger -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State}

theorem keepsProgram_poll_sends {s : Settings} (call : PublicCall p before after)
    (sending : sends (shownBy call) = true) : KeepsProgram codeOffsets s call :=
  fun stands saw ⟨_, _, ordered⟩ reached ofRun read tells _ clock =>
    have sending := ofRun.shown.said ▸ sending
    stands.program_finished (by cases call <;> trivial) saw ordered reached ofRun read tells clock
      (settledOf_after_sending_poll stands.tcpDue stands.reached reached ofRun sending
        fun took room => ofRun.turns_left ordered.valid stands.reached sending took room)

end StackAccept
