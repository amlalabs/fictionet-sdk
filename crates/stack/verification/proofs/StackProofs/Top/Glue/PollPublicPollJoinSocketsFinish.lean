import StackProofs.Effect.Sockets.FinishPoll
import StackProofs.Top.Glue.PollPublicPollJoinSocketsFull

/-! # The law of the end of `poll_ingress_single` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- What TCP holds back waits from here, and then the sweep. -/
theorem public_finish_poll_law (p : PublicProfile) : PublicFinishPollLaw p := by
  rintro before _ swept next run rfl
  obtain ⟨_, waits, sweep⟩ := StackEffect.socketSet_finish_poll_iff.mp run
  exact .then .trans (public_text_waits_law p waits) (public_clocked_sweep_ran (before := before.withTcp _) sweep)

#print axioms public_finish_poll_law

end StackGlue.Poll
