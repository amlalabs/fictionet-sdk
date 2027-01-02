import RestsOnFoundations
import RfcFormUdp.OneSize
import RfcFormUdp.SendQueuesWrong
import UdpLayer.Top.BindAnswers
import UdpLayer.Top.CallForm
import UdpLayer.Top.Refits
import UdpLayer.Top.SentSource
import UdpLayer.Top.SentUnit
import UdpLayer.Top.New
import UdpLayer.Top.Sized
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
  UdpLayerTop.udp_meets_rfc_refits
  UdpLayerTop.udp_refit_refuses
  UdpLayerTop.sizes_in_force
  UdpLayerTop.octets_of_run
  UdpLayerTop.udp_bind_answers
  UdpLayerTop.waiting_after
  UdpLayerTop.port_queues_of_sim
  UdpLayerTop.receive_gives_oldest
  UdpLayerTop.receive_takes_oldest
  UdpLayerTop.receive_stays
  Udp.Host.OneSize.start
  Udp.Host.OneSize.step
  Udp.Host.OneSize.arrival_iff
  Udp.Host.OneSize.acquired_iff
  Udp.Host.OneSize.places
  Udp.Host.OneSize.send_iff
  Udp.Host.SendQueuesWrong.always_refuses_refuted
