import RestsOnFoundations
import UdpLayer.Top.CallForm
import UdpLayer.Top.SentSource
import UdpLayer.Top.SentUnit

/-! The release theorems of the library `layerUdp`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  UdpLayerTop.udp_meets_rfc
  UdpLayerTop.sent_units_as_asked
  UdpLayerTop.sent_units_tos_zero
  UdpLayerTop.udp_prepare_receiver_limit_none
  UdpLayerTop.sent_units_source_held
