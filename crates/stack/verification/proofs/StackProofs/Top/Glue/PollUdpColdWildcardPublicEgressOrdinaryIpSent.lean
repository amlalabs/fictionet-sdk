import StackProofs.Top.Glue.PollUdpRetainedSourceHead
import StackProofs.Top.Glue.PollDeviceGrantLengths
import LayerJoin.ChainIngress

/-! # A public bare-IP UDP step that sent

The native calls, the slices each layer got, the whole buffer given back to the
device, and the returned interface and sockets. Nothing is asked of the socket
table, the packet or the buffer beyond the run itself. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {D UM U P Rows Addr : Type}

/-- The values one sent bare-IP UDP step computed. -/
structure IpUdpValues (D UM U P Rows Addr : Type) where
  /-- The SEND that UDP `prepare` answered, and the UDP state it left. -/
  unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
  prepared : fictionet_layer_udp.Udp UM U P Rows Addr
  /-- The IP header chosen for it. -/
  header : layer.Header (fictionet_interface_packets.Frame U32)
  total : Usize
  /-- The buffer the device lent, and the device once it is written back. -/
  buf : Slice U8
  back : Option (Slice U8) → D
  /-- What UDP was given, and what it left there. -/
  body : Slice U8
  wire : Slice U8
  /-- What IP was given, and what it left there. -/
  packet : Slice U8
  ipWire : Slice U8
  /-- The buffer given back. -/
  frame : Slice U8

end StackGlue.Poll
