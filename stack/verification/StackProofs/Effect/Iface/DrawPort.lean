import FictionetStack.Groups.iface_context_Context_draw_port
import Library

/-! # `Context::draw_port` -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- `Context::draw_port` updates only the ephemeral port stream, keeping `device_ip_mtu`. -/
theorem draw_port_keeps_device_mtu {cx next : iface.context.Context} {port : U16}
    (ran : iface.context.Context.draw_port cx = ok (port, next)) :
    next.device_ip_mtu = cx.device_ip_mtu := by
  unfold iface.context.Context.draw_port at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
  rfl

#print axioms draw_port_keeps_device_mtu

end StackEffect
