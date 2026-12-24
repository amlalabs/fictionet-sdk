import FictionetStack.Groups.iface_context_Context_draw_port
import Library

/-! # `Context::draw_port` -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- A drawn port changes only the ephemeral port stream of the context. -/
theorem draw_port_frame {cx next : iface.context.Context} {port : U16}
    (ran : iface.context.Context.draw_port cx = ok (port, next)) : next = { cx with ports := next.ports } := by
  unfold iface.context.Context.draw_port at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
  rfl

end StackEffect
