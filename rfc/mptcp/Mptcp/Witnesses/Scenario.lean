import Mptcp.Facts.Scenario
import Mptcp.Witnesses.Fixtures
import TcpProtoSpec

section

namespace MptcpSpec
namespace Examples
example (keyA keyB : UInt64) (nonceA nonceB : UInt32) :
    ResponderJoinFinal ⟨keyA, keyB⟩ nonceA nonceB
      [.joinAck (joinAckHmac keyA keyB nonceA nonceB)]
      (.segment ⟨false, true, false⟩ []) false := by
  constructor
  · intro _; exact ⟨rfl, rfl, rfl⟩
  · intro h
    exact False.elim (h ⟨.joinAck (joinAckHmac keyA keyB nonceA nonceB), by simp,
      rfl⟩)

-- A missing MP_JOIN on the third packet: a RST with the "MPTCP-specific
-- error" reason. A RST without the reason, or an ACK, does not meet the rule.
end Examples
end MptcpSpec

end

section

set_option autoImplicit false
namespace MptcpSpec.Scenario
open MptcpSpec MptcpSpec.Reactions
set_option maxRecDepth 100000
#print axioms handshake
#print axioms dataTransfer
#print axioms join
#print axioms address
#print axioms close
#print axioms mptcp_satisfiable

#print axioms moreRules

#print axioms fallback

end MptcpSpec.Scenario

end
