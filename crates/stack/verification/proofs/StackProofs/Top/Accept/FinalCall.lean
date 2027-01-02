import StackProofs.Top.Accept.FinalOne
import StackProofs.Top.Accept.ListenerWalks
import StackProofs.Top.Accept.Replays

/-! # The last join: the law of one call

`callReplays` is `CallReplays` for the code's offsets, the steps of the run (`RunStepOf`) and what
stands between two calls (`Stands`): from a state that stands, a call has its step, what came on record in
it, what the program was told and TCP's time, with every clause `Replay.next` asks, and the state
stands again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- **The law of one call.** -/
theorem callReplays (s : Settings) (n : Nat) :
    CallReplays (p := p) codeOffsets s (fun _ _ _ => RunStepOf) (Stands codeOffsets s n) := by
  intro i i' sockets sockets' D driver device left call g r stands
  cases one : call.onListener with
  | false =>
    obtain ⟨_, _, seen, _, _, items, step, told, c, tells, placed⟩ := stands.call_ran call one
    obtain ⟨hold, shows, does⟩ := c.replays one tells placed
    exact ⟨step, recordsSeen seen items, told, _, c.ran, hold, shows, c.told one tells placed, does,
      c.stands one tells placed stands.choose⟩
  | true =>
    obtain ⟨rfl, step, told, more, ran, at_, on, device_, kept, walk⟩ := stands.listener_ran call one
    exact ⟨step, more, told, g.tcpNow, ran, walk.along.hold, walk.shows stands at_ on device_ kept, walk.tells on,
      by simp [(quiet_of_listener on).1], walk.stands on device_⟩

end StackAccept
