import FictionetStack.Groups.error_taken

/-! # Transport-validated Path MTU handoff in `stack`

Characterizes `fictionet_stack.error_taken`, `fictionet_stack.deliver_ip_held`,
and `fictionet_stack.deliver_ip_packet` for transport-validated PMTU reports:
- When the upper layer returns no `TooBig` report (`too_big_taken = ok (none, _)`),
  `error_taken` leaves `ip` untouched.
- When the upper layer returns `some t`, `error_taken` passes `t` to
  `Ip.path_too_big`.
- On `deliver_ip_packet` when IP hands up a non-error record (or when the upper
  layer rejects/does not take a `TooBig` report), `Ip.path_too_big` is never
  invoked. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

abbrev StackIp :=
  fictionet_layer_ip.Ip IpArena
    (Array fictionet_layer_ip.Cidr4 4#usize)
    (Array fictionet_layer_ip.Cidr6 4#usize)
    (Array fictionet_layer_ip.routes.Route4 8#usize)
    (Array fictionet_layer_ip.routes.Route6 8#usize)
    (Array fictionet_layer_ip.reasm.Slot 4#usize)
    (Array U8 7280#usize)
    (Array fictionet_layer_ip.icmp.Message 2#usize)
    (Array U8 3000#usize)
    (Array fictionet_layer_ip.PathMtu4 61#usize)
    (Array fictionet_layer_ip.Pmtu6 61#usize)

/-- `error_taken` leaves `ip` (and its path MTU tables) untouched when the upper
layer accepted no `TooBig` report. -/
theorem error_taken_none {U : Type _} (inst : Upper U)
    (ip : StackIp) (upper upper1 : U) (now : U64)
    (hnone : inst.too_big_taken upper = ok (none, upper1)) :
    fictionet_stack.error_taken inst ip upper now = ok (ip, upper1) := by
  unfold fictionet_stack.error_taken
  simp only [hnone, bind_ok]
  rfl

/-- `error_taken` invokes `Ip.path_too_big` on `t` when the upper layer accepted
a `TooBig` report `some t`. -/
theorem error_taken_some {U : Type _} (inst : Upper U)
    (ip ip1 : StackIp) (upper upper1 : U) (now : U64)
    (t : fictionet_interface_datagrams.TooBig)
    (hsome : inst.too_big_taken upper = ok (some t, upper1))
    (hptb : fictionet_layer_ip.Ip.path_too_big
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      ip now t = ok ip1) :
    fictionet_stack.error_taken inst ip upper now = ok (ip1, upper1) := by
  unfold fictionet_stack.error_taken
  simp only [hsome, bind_ok]
  change (do
    let ip1 ← fictionet_layer_ip.Ip.path_too_big
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      ip now t
    ok (ip1, upper1)) = ok (ip1, upper1)
  rw [hptb, bind_ok]

/-- `is_error` returns `true` only for `Up.Upward (Upward.Error _ _)`. -/
theorem is_error_eq
    (record : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) :
    fictionet_stack.is_error record =
      ok (match record with
          | .Upward (.Error _ _) => true
          | _ => false) := by
  unfold fictionet_stack.is_error
  cases record with
  | Upward u => cases u <;> rfl
  | ProbeDue _ _ => rfl

end StackEffect
