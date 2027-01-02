import FictionetStack
import RfcFormIpCalls.Memory
import RfcFormLinkCalls.Memory

/-! # The stack over the memory of its link and of its IP

Each is written out as the translated type, so a statement that uses it names nothing but the translation. -/

open Aeneas Aeneas.Std
open _root_.Link.Calls (LinkMemory)
open _root_.Ip.Calls (IpMemory MessageMemory)

set_option autoImplicit false

/-- The stack whose link is on the memory `m`, and IP on `im`. -/
macro "stackOn!" m:term:max im:term:max : term =>
  `(fictionet_stack.Stack (LinkMemory.M $m) (IpMemory.M $im) (Std.Array U32 4#usize) (LinkMemory.Neighbours $m) (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (LinkMemory.Neighbours6 $m) (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize) (LinkMemory.Notices $m)
    (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (IpMemory.Reassembly $im) (IpMemory.Messages $im)
    (MessageMemory.MessageBytes (IpMemory.toMessageMemory $im)) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))

/-- The interface whose link is on the memory `m`, and IP on `im`. -/
macro "ifaceOn!" m:term:max im:term:max : term =>
  `(fictionet_stack.iface.InterfaceOf (LinkMemory.M $m) (IpMemory.M $im) (Std.Array U32 4#usize) (LinkMemory.Neighbours $m) (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (LinkMemory.Neighbours6 $m) (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize) (LinkMemory.Notices $m)
    (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (IpMemory.Reassembly $im) (IpMemory.Messages $im)
    (MessageMemory.MessageBytes (IpMemory.toMessageMemory $im)) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
