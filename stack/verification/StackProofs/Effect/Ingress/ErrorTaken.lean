import FictionetStack.Groups.error_taken
import StackProofs.Lemmas.StackMemory

/-! # Accepted upper error effect -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open fictionet_layer_ip

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

/-- `error_taken` leaves `ip` (and its path MTU tables) untouched when the upper
layer accepted no `TooBig` report. -/
theorem error_taken_none {U : Type _} (inst : Upper U)
    (ip : StackIp R MB) (upper upper1 : U) (now : U64)
    (hnone : inst.too_big_taken upper = ok (none, upper1)) :
    fictionet_stack.error_taken inst ip upper now = ok (ip, upper1) := by
  unfold fictionet_stack.error_taken
  simp only [hnone, bind_ok]
  rfl

/-- `error_taken` invokes `Ip.path_too_big` on `t` when the upper layer accepted
a `TooBig` report `some t`. -/
theorem error_taken_some {U : Type _} (inst : Upper U)
    (ip ip1 : StackIp R MB) (upper upper1 : U) (now : U64)
    (t : fictionet_interface_datagrams.TooBig)
    (hsome : inst.too_big_taken upper = ok (some t, upper1))
    (hptb : fictionet_layer_ip.Ip.path_too_big (stackMem R MB) ip now t = ok ip1) :
    fictionet_stack.error_taken inst ip upper now = ok (ip1, upper1) := by
  unfold fictionet_stack.error_taken
  simp only [hsome, bind_ok]
  change (do
    let ip1 ← fictionet_layer_ip.Ip.path_too_big (stackMem R MB) ip now t
    ok (ip1, upper1)) = ok (ip1, upper1)
  rw [hptb, bind_ok]

end StackEffect
