import FictionetLayerTcp.Groups.Tcp_refit

/-! # `Tcp::refit` does not read the device's MTU -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow}
  {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {at_ : Usize} {replacement : fictionet_layer_tcp.memory.RowMemory Bf Rn}

/-- `Tcp::refit` runs the same on a host with another device MTU, where `Tcp::settle` does: the same answer, and the host
after it differs in that MTU alone. -/
theorem refit_any_mtu {mtu : U32}
    (settle : ∀ s, fictionet_layer_tcp.Tcp.settle mem { s with device_mtu := mtu } at_ =
      (do let (did, next) ← fictionet_layer_tcp.Tcp.settle mem s at_; ok (did, { next with device_mtu := mtu }))) :
    fictionet_layer_tcp.Tcp.refit mem { s with device_mtu := mtu } at_ replacement =
      (do let (did, next) ← fictionet_layer_tcp.Tcp.refit mem s at_ replacement
          ok (did, { next with device_mtu := mtu })) := by
  unfold fictionet_layer_tcp.Tcp.refit
  simp only [settle, Std.bind_assoc]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun fits => ?_)))
  cases fits with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
  | true =>
    simp only [↓reduceIte, Std.bind_assoc]
    refine congrArg _ (funext fun rests => ?_)
    cases rests with
    | true =>
      simp only [↓reduceIte, Std.bind_assoc]
      refine congrArg _ (funext fun (found, _) => ?_)
      cases found <;> simp only [Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
      refine congrArg _ (funext fun (did, _) => ?_)
      cases did with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
      | true =>
        simp only [↓reduceIte, Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
        refine congrArg _ (funext fun (found, _) => ?_)
        cases found <;> simp only [Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]

end TcpTop
