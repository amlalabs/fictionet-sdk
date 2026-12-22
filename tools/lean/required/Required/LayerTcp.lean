import RestsOnFoundations
import TcpLayer.Top.Calls.MeetsRfc
import TcpProtoSpec.RetryAckOwedWitnesses

/-! The release theorems of the library `layerTcp`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  TcpTop.tcp_meets_rfc
  TcpTop.startTcp_some_iff
  TcpProtoSpec.RetryAckOwedWitnesses.no_ack_owed_without_credit
