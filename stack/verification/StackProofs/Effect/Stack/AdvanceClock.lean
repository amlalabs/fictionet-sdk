module

public import FictionetStack.Groups.Stack_clamped_now

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem advance_clock_eq
  (self : Stack R MB) (raw_now_ms : Std.U64) :
    Stack.advance_clock self raw_now_ms = (
  do
    let now ← Stack.clamped_now self raw_now_ms
    let h ←
      fictionet_layer_ip.Host.path_mtu_clock
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        self.ip.host now
    ok (now, { self with last_now := now, ip := { self.ip with host := h } })) := by
  rfl

end StackEffect
