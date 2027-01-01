import FictionetInterfaceDatagrams

/-! # What IP's refusal says of the datagram, once the options in front of it are taken off -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace UdpLayerSim

/-- IP's refusal of a datagram behind `options` octets of IP options, said of the datagram alone. -/
def behindOptions (options : Usize) : SendRefusal → SendRefusal
  | .TooLarge most => .TooLarge (core.num.U32.saturating_sub most (UScalar.cast .U32 options))
  | why => why

end UdpLayerSim
