import FictionetLayerIp.Groups.Refused
import RfcFormIpHost.State

/-! # Why a transport hands a datagram back, in the words of the rules -/

set_option autoImplicit false

namespace IpLayerTop

/-- What the transport lacks. -/
def handBackOf : fictionet_layer_ip.Refused → FictionetSpec.Ip.Host.Whole.HandBack
  | .Protocol => .noTransport
  | .Port => .noPort

end IpLayerTop
