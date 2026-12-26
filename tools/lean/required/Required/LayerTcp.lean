import RestsOnFoundations
import RfcFormTcpCalls.UnsentKept
import TcpLayer.Top.Calls.MeetsRfc
import TcpLayer.Top.Join.TimersRun
import TcpProtoSpec.RetryAckOwedWitnesses

/-! The release theorems of the library `layerTcp`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  TcpTop.tcp_meets_rfc
  TcpTop.startTcp_some_iff
  TcpLayerTopJoin.run_timers_keeps_settle
  TcpProtoSpec.RetryAckOwedWitnesses.no_ack_owed_without_credit
  TcpProtoSpec.HostCalls.UnsentKept.kept_is_not_sent
  TcpProtoSpec.HostCalls.UnsentKept.no_timer_refuted
  TcpProtoSpec.HostCalls.UnsentKept.too_large_refuted
  TcpProtoSpec.HostCalls.UnsentKept.no_answer_refuted
