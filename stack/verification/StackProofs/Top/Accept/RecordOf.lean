import StackProofs.Acceptance.WholeStack

/-! # What TCP's record has of one connection -/

open TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

/-- What TCP's record has of the connection `nm`. -/
def recordOf (r : Records) (nm : Nat) : List (Tagged fictionet_interface_datagrams.IcmpMessage) :=
  subLog nm (toHostLog (TcpLayerTopJoin.project r.tcpLog))

theorem recordOf_and (r more : Records) (nm : Nat) : recordOf (r.and more) nm = recordOf r nm ++ recordOf more nm := by
  simp only [recordOf, Records.and, TcpLayerTopJoin.project_append, TcpLayerTopJoin.subLog_hostLog_append]

end StackAccept
