import RestsOnFoundations
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import TcpProtoSpec.RetryAckOwedWitnesses

/-! The release theorems of the library `layerTcp`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged
  TcpProtoSpec.RetryAckOwedWitnesses.no_ack_owed_without_credit
