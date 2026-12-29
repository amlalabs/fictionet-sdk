import LayerTcpAcceptance.SentOnce
import RestsOnFoundations
import RfcFormTcpCalls.UnsentKept
import StatementPin
import TcpLayer.Top.Calls.MeetsRfc
import TcpLayer.Top.Join.TimersRun
import TcpLayer.Top.Wake.NoneToStart
import TcpProtoSpec.RetryAckOwedWitnesses

/-! The release theorems of the library `layerTcp`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  TcpTop.tcp_meets_rfc
  TcpTop.startTcp_some_iff
  TcpLayerTopJoin.run_timers_keeps_settle
  TcpTop.TcpRel.run_timers_leaves_none_to_start
  TcpProtoSpec.RetryAckOwedWitnesses.no_ack_owed_without_credit
  TcpProtoSpec.HostCalls.UnsentKept.kept_is_not_sent
  TcpProtoSpec.HostCalls.UnsentKept.no_timer_refuted
  TcpProtoSpec.HostCalls.UnsentKept.too_large_refuted
  TcpProtoSpec.HostCalls.UnsentKept.no_answer_refuted
  TcpLayerFlight.sent_once_rfc
  TcpLayerFlight.sent_once_history_rfc
  TcpLayerAcceptance.sample_taken_wit
  TcpLayerAcceptance.sent_time_from_log
  TcpLayerAcceptance.never_measured_refuted
  TcpLayerAcceptance.sent_twice_refuted

/-! The pins of what the packet table answers. The two statements rest on definitions of the layer (`SentOnceFrom`,
`FlightSentOnce`), so `#rfc_acceptance` does not take them. Both hold of the translated `Flight::sent_once`. -/

example : TcpLayerFlight.AnswersSentOnce (@fictionet_layer_tcp.flight.Flight.sent_once) :=
  TcpLayerFlight.sent_once_rfc

example : TcpLayerFlight.SendTimesFromLog (@fictionet_layer_tcp.flight.Flight.sent_once) :=
  TcpLayerFlight.sent_once_history_rfc

/--
info: Pool 3158299175251792861
TcpLayer.Effect.Flight.Slot 3381202172949440991
TcpLayer.Inv.TopInv.RowDefs.FlightWf 16216525005374924233
TcpLayer.Lemmas.Flight.Packet 14506352079475443868
TcpLayer.Lemmas.Flight.SentOnce 4587965440719342220
TcpLayer.Lemmas.Flight.Table 15537926517827018477
-/
#guard_msgs in
#statement_pin TcpLayerFlight.AnswersSentOnce

/--
info: AddressesRoutes 14327904440102294338
Pool 3158299175251792861
SerialArithmetic 8923958445104064056
StackBoundary 13961373198396725694
TcpLayer.Effect.Flight.Slot 3381202172949440991
TcpLayer.Inv.PathRetry.Once 219430518460870059
TcpLayer.Inv.TopInv.OfFrame 12584580495528707370
TcpLayer.Inv.TopInv.RowDefs.FlightWf 16216525005374924233
TcpLayer.Inv.TopInv.RowDefs.PlanningFlightWf 14051119820646879914
TcpLayer.Lemmas.Flight.Packet 14506352079475443868
TcpLayer.Lemmas.Flight.SentOnce 1995066656791836273
TcpLayer.Lemmas.Flight.SentOnceHistory 3763708794845417136
TcpLayer.Lemmas.Flight.Table 15537926517827018477
TcpLayer.Lemmas.Scoreboard.LostEdge 12736085494852857500
TcpProtoSpec.Core.Config 10266053449291246673
TcpProtoSpec.Core.Log 13754867362886161754
TcpProtoSpec.Core.Options 12630338649126372108
TcpProtoSpec.Core.Segment 1531689228786854203
TcpProtoSpec.Core.SendState 7775141857907496990
TcpProtoSpec.Endpoint.Log 14181446097567720074
TcpProtoSpec.Endpoint.RttSampling 12585332301775201397
TcpProtoSpec.Endpoint.SendSequence 9646986690127990903
TcpWireSpec 1476806533150989362
-/
#guard_msgs in
#statement_pin TcpLayerFlight.SendTimesFromLog
