module

public import FictionetLayerTcp
import all FictionetLayerTcp.Groups.seq_le32

/-! # `seq::le32`, the one place proofs read it

`le32 s t` answers whether `s` is at or before `t` in sequence space:
`t - s`, wrapping, is below half the space. `le32_eq` is the only proof that
unfolds `seq.le32`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

@[expose] public section

namespace TcpEffect

/-- The effect lemma of `seq::le32`. -/
theorem le32_eq (s t : U32) :
    seq.le32 s t = ok (decide (core.num.U32.wrapping_sub t s < 2147483648#u32)) := by
  simp only [seq.le32, lift, bind_ok]

end TcpEffect

end
