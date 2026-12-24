import StackProofs.Top.Glue.PollPublicPollJoinSince
import StackProofs.Top.Glue.PollNativeUnifiedIpAdmitted

/-! IP's law for a public poll, with no premise. -/

set_option autoImplicit false

namespace StackGlue.Poll

/-- **IP's law for a public poll**: IP does what its RFCs ask. -/
theorem public_ip_law (p : PublicProfile) : PublicIpSpec p := fun m =>
  ipNativeUnifiedRel_quiet_admittedClockSpec (R := p.R) (MB := p.MB) m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
    m.base.mtu m.base.ipMtu m.ipLog

#print axioms public_ip_law

end StackGlue.Poll
