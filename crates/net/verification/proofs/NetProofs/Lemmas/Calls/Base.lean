import FictionetNet
import CoreProofs.Lemmas.Counted
import StackProofs.Top.Glue.PollNetTraceReplay

/-! # Net's state as the stack's

`Net` holds the interface and the sockets; the caller holds the device. The
three together are the state the stack's public calls run on.

A network here is any value of the type `Net`. That `Builder::build` and
`Builder::build_in` make one the stack's theorems start from is in
`NetProofs/Top/Calls/Build.lean`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- The network of a profile. -/
abbrev NetOf (p : PublicProfile) : Type :=
  fictionet_net.net.Net p.TM p.UM p.link.M p.ip.M p.TE p.B p.G p.C p.O p.UE p.U p.P p.Rows p.Addr
    (Std.Array U32 4#usize) p.link.Neighbours (Std.Array fictionet_layer_link.nd.Own 4#usize) p.link.Neighbours6
    (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize) p.link.Notices
    (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) p.ip.Reassembly p.ip.Messages p.ip.MessageBytes
    (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize)

/-- `n` with the device `dev` its caller holds, as the stack's state. -/
def stateOf {p : PublicProfile} (n : NetOf p) (dev : p.D) : p.State :=
  { ifaceState := n.iface.core, dev := dev, sockets := n.sockets }

/-- The stack's state shows the whole network. -/
theorem stateOf_inj {p : PublicProfile} {n left : NetOf p} {dev : p.D} (same : stateOf left dev = stateOf n dev) : left = n := by
  obtain ⟨⟨_⟩, _⟩ := n; obtain ⟨⟨_⟩, _⟩ := left; cases same; rfl

/-- One public call is a trace. -/
abbrev one {p : PublicProfile} {before after : p.State} (call : PublicCall p before after) :
    PublicTrace p before after :=
  .cons call (.nil after)

/-- The trace `t` of stack calls leaves the state `after`. -/
def Leaves {p : PublicProfile} {before last : p.State} (_ : PublicTrace p before last) (after : p.State) : Prop :=
  last = after

end NetCalls
