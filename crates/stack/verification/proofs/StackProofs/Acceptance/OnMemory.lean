import FictionetStack
import RfcFormLinkCalls.Memory

/-! # The stack over the memory of its link

Each is written out as the translated type, so a statement that uses it names nothing but the translation. -/

open Aeneas Aeneas.Std
open _root_.Link.Calls (LinkMemory)

set_option autoImplicit false

/-- The stack whose link is on the memory `m`. -/
macro "stackOn!" m:term:max R:term:max MB:term:max : term =>
  `(fictionet_stack.Stack (LinkMemory.M $m) (Std.Array U32 4#usize) (LinkMemory.Neighbours $m) (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (LinkMemory.Neighbours6 $m) (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize) (LinkMemory.Notices $m) $R $MB)

/-- The interface whose link is on the memory `m`. -/
macro "ifaceOn!" m:term:max R:term:max MB:term:max : term =>
  `(fictionet_stack.iface.InterfaceOf (LinkMemory.M $m) (Std.Array U32 4#usize) (LinkMemory.Neighbours $m) (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (LinkMemory.Neighbours6 $m) (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize) (LinkMemory.Notices $m) $R $MB)
