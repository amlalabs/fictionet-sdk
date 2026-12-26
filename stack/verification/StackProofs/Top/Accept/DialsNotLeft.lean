import StackProofs.Acceptance.Tells
import StackProofs.Top.Accept.RecordOf
import TcpLayer.Top.Calls.UnheardOver

/-! # The user has not left a dial

`DialsNotLeft g r`: no CLOSE, RELEASE, ABORT or limit R2 of the user is on the record of a dial. -/

open TcpProtoSpec.HostCalls (tcpNameId)

set_option autoImplicit false

namespace StackAccept

def DialsNotLeft (g : Program) (r : Records) : Prop :=
  ∀ d ∈ g.dials, ∀ x ∈ recordOf r (tcpNameId d.nm), ¬ TcpTop.UserLeft x.ev

end StackAccept
