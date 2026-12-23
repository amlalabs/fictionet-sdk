import FictionetNet
import CoreProofs.Lemmas.Counted
import StackProofs.Top.Glue.PollNetTraceReplay

/-! # Net's state as the stack's

`Net` holds the interface and the sockets; the caller holds the device. The
three together are the state the stack's public calls run on.

A network here is any value of the type `Net`. That `Builder::build` makes one
the stack's theorems start from is in `NetProofs/Top/Calls/Build.lean`. That
`Builder::build_in` does is not proved: it is not translated. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- The network of a profile. -/
abbrev NetOf (p : PublicProfile) : Type :=
  fictionet_net.net.Net p.TM p.UM p.TE p.B p.G p.C p.O p.UE p.U p.P p.Rows p.Addr p.R p.MB

/-- `n` with the device `dev` its caller holds, as the stack's state. -/
def stateOf {p : PublicProfile} (n : NetOf p) (dev : p.D) : p.State :=
  { ifaceState := n.iface.core, dev := dev, sockets := n.sockets }

/-- One public call is a trace. -/
abbrev one {p : PublicProfile} {before after : p.State} (call : PublicCall p before after) :
    PublicTrace p before after :=
  .cons call (.nil after)

/-- The trace `t` of stack calls leaves the state `after`. -/
def Leaves {p : PublicProfile} {before last : p.State} (_ : PublicTrace p before last) (after : p.State) : Prop :=
  last = after

/-- Converting a full socket table error yields `Error.Full`. -/
theorem error_from_full_eq (f : fictionet_stack.sockets.Full) :
    fictionet_net.net.error.Error.Insts.CoreConvertFromFull.from f =
      ok fictionet_net.net.error.Error.Full := rfl

end NetCalls
