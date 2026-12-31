import FictionetStack.Groups.iface_InterfaceOf_routes_due
import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Iface.Asked

/-! # What an interface does with the routes that wait -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- `routes_due` configures the stack with what the interface was asked for, and nothing waits after it. -/
theorem routes_due_eq {lm : _root_.Link.Calls.LinkMemory} {im : _root_.Ip.Calls.IpMemory} (s : ifaceOn! lm im) :
    iface.InterfaceOf.routes_due lm.mem im.mem s = (do
      let (_, stack) ← Stack.configure lm.mem im.mem s.stack s.cx.asked.v4 s.cx.asked.n4 s.cx.asked.v6 s.cx.asked.n6
        s.cx.asked.routing
      ok { s with changed := false, stack }) := by
  unfold iface.InterfaceOf.routes_due iface.context.Context.addressing
  rw [addressing_of_eq, Std.bind_ok]

end StackEffect
