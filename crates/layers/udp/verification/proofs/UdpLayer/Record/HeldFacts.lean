import Udp.Spec.Host.Send

/-! # The facts a waiting send is judged under -/

set_option autoImplicit false

namespace UdpLayerSim

/-- The send facts a held send is judged under: its own while the permission
it was made under holds (`ended = false`), the permission off once it ended. -/
def heldFacts (f : Udp.Host.SendFacts) : Bool → Udp.Host.SendFacts
  | true => { f with bootstrap := false }
  | false => f

end UdpLayerSim
