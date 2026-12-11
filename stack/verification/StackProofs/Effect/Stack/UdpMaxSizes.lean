import FictionetStack.Groups.Stack_udp_max_sizes

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem udp_max_sizes_eq
  (self : Stack R MB) («local» : fictionet_core.addresses.Address)
  (remote : fictionet_core.addresses.Address) (tos : Std.U8) :
    Stack.udp_max_sizes self «local» remote tos = (do
  match remote with
  | fictionet_core.addresses.Address.V4 bytes =>
    let source ←
      match «local» with
      | fictionet_core.addresses.Address.V4 bytes1 =>
        ok (core.num.U32.from_be_bytes bytes1)
      | fictionet_core.addresses.Address.V6 _ => ok 0#u32
    let i ← lift (core.num.U32.from_be_bytes bytes)
    let (receive, send) ←
      fictionet_layer_ip.Ip.max_sizes4
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        self.ip self.last_now (source, i, tos)
    let i1 ← lift (UScalar.cast .Usize receive)
    let i2 ← lift (UScalar.cast .Usize send)
    ok (i1, i2)
  | fictionet_core.addresses.Address.V6 bytes =>
    let i ← lift (core.num.U128.from_be_bytes bytes)
    let (receive, send) ←
      fictionet_layer_ip.Ip.max_sizes6
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        self.ip i
    let i1 ← lift (UScalar.cast .Usize receive)
    let i2 ← lift (UScalar.cast .Usize send)
    ok (i1, i2)
  ) := by
  rfl

end StackEffect
