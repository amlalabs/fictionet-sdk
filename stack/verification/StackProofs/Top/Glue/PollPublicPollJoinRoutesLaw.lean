import StackProofs.Top.Glue.PollPublicPollJoinIpOwed
import StackProofs.Top.Glue.PollPublicPollJoinRoutesCall
import StackProofs.Top.Glue.PollPublicPollJoinSteps

/-! # The configuration a poll owes -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- A poll that finds the addressing changed configures the stack with it. Accepted or
refused, the model goes on by the events of Link and IP, and no device call is made. -/
theorem public_routes_law (p : PublicProfile) : PublicRoutesLaw p := by
  intro before next _ ran m reached
  obtain ⟨_, run⟩ := native_interface_routes_due_of_run ran
  obtain ⟨target, link, ip, owed, -, after⟩ := PublicReached.configured reached run
  obtain ⟨device, read, over, frames⟩ := configurationSeen_quiet (p := p) link ip
  refine ⟨_, configurationSeen link ip, m.configured_follows _ target link ip (owed := owed), ⟨device, rfl⟩, frames,
    (fun _ here => by simp [configurationSeen] at here), (fun _ here => by rw [read] at here; cases here),
    (fun _ here => by rw [over] at here; cases here),
    (stack_configure_unbounded run.native).2, after, ?_⟩
  have none_ := ipOwed_quiet (es := ip) (more := []) reached.lower.lower.ip (by rw [List.append_nil]; exact after.lower.lower.ip) rfl
  refine ⟨?_, rfl⟩
  change ipOwedOutputs (m.ipLog ++ ip) = _
  rw [ipOwedOutputs_append, none_, List.append_nil]

#print axioms public_routes_law

end StackGlue.Poll
