import Mptcp.Facts.Reactions
import Mptcp.Witnesses.Fixtures

section

set_option autoImplicit false
namespace MptcpSpec.Reactions
open MptcpSpec
#print axioms initiatorAck_total
#print axioms responderJoinReply_total
#print axioms mustAnswerFail_total

end MptcpSpec.Reactions

end
