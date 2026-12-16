import StackProofs.Top.Glue.PollNativeIpAdmissionCompletedReached
import StackProofs.Top.Glue.PollPublicPollJoinIpCalls
import StackProofs.Top.Glue.PollPublicPollJoinIpSpec

/-! IP's law for a public poll, with no premise. -/

set_option autoImplicit false

namespace StackGlue.Poll

/-- **IP's law for a public poll**: IP does what its RFCs ask, and each message it owes was
allowed when it was made and at each check since, and leaves at most once. -/
theorem public_ip_law (p : PublicProfile) : PublicIpSpec p :=
  public_ip_spec p (ipCallsKeep p.R p.MB) fun _ _ _ _ live => live.reasmNamed6

#print axioms public_ip_law

end StackGlue.Poll
