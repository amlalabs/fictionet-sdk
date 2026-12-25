import RestsOnFoundations
import UdpLayer.Top.BindAnswers
import UdpLayer.Top.CallForm
import UdpLayer.Top.SentSource
import UdpLayer.Top.SentUnit
import UdpLayer.Top.New
import UdpLayer.Top.ReceiveOldest
import UdpLayer.Top.ReceiveStays

/-! The release theorems of the library `layerUdp`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  UdpLayerTop.udp_meets_rfc
  UdpLayerTop.sent_units_as_asked
  UdpLayerTop.sent_units_tos_zero
  UdpLayerTop.udp_prepare_receiver_limit_none
  UdpLayerTop.sent_units_source_held
  UdpLayerSim.udp_new_answers
  UdpLayerSim.udp_new_tells_config
  UdpLayerTop.udp_bind_answers
  UdpLayerTop.waiting_after
  UdpLayerTop.port_queues_of_sim
  UdpLayerTop.receive_gives_oldest
  UdpLayerTop.receive_takes_oldest
  UdpLayerTop.receive_stays
