module

public import FictionetLayerTcp
import all FictionetLayerTcp.Groups.seq_in_window

/-! # `seq::in_window`, the one place proofs read it

`in_window next window position` answers whether `position` is at or past
`next` and before `next + window` (the sum wrapping). `in_window_eq` is the
only proof that unfolds `seq.in_window`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

@[expose] public section

namespace TcpEffect

/-- The effect lemma of `seq::in_window`. -/
theorem in_window_eq (next window position : U64) :
    seq.in_window next window position =
      ok ((next <= position) && (position < core.num.U64.wrapping_add next window)) := by
  simp only [seq.in_window, lift, bind_ok]

end TcpEffect

end
