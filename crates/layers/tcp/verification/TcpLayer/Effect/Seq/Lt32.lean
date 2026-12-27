module

public import FictionetLayerTcp
import all FictionetLayerTcp.Groups.seq_lt32

/-! # `seq::lt32`, the one place proofs read it

`lt32 s t` answers whether `s` comes before `t` in sequence space: `t - s`,
wrapping, is above zero and below half the space. `lt32_eq` is the only
proof that unfolds `seq.lt32`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

@[expose] public section

namespace TcpEffect

/-- The effect lemma of `seq::lt32`. -/
theorem lt32_eq (s t : U32) :
    seq.lt32 s t = ok ((0#u32 < core.num.U32.wrapping_sub t s) &&
      (core.num.U32.wrapping_sub t s < 2147483648#u32)) := by
  simp only [seq.lt32, lift, bind_ok]

end TcpEffect

end
