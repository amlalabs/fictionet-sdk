import StackProofs.Top.Accept.FinishedPoll
import StackProofs.Top.Accept.SettledPoll

/-! # `poll` and `poll_egress` keep the ledger -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State}

theorem keepsProgram_poll_sends {s : Settings} (call : PublicCall p before after)
    (sending : sends (shownBy call) = true) : KeepsProgram codeOffsets s call :=
  fun stands saw valid reached ofRun read tells _ clock =>
    stands.program_finished (by cases call <;> first | trivial | cases sending) saw valid reached ofRun read tells clock
      (settledOf_after_sending_poll stands.tcpDue stands.reached reached ofRun (ofRun.shown.said ▸ sending))

end StackAccept
