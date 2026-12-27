import FictionetLayerTcp.Groups.be32

/-! # `be32`, the one place proofs read it

Big-endian 32 bits at `at` in `bytes`.

`be32_eq` states the call as the translation writes it. It is the only proof
that unfolds `fictionet_layer_tcp.be32`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `be32` as the translation writes it. -/
theorem be32_eq
    (bytes : Slice Std.U8) («at» : Std.Usize) :
    fictionet_layer_tcp.be32 bytes «at» =
      ((do
      let i ← Slice.index_usize bytes «at»
      let i1 ← «at» + 1#usize
      let i2 ← Slice.index_usize bytes i1
      let i3 ← «at» + 2#usize
      let i4 ← Slice.index_usize bytes i3
      let i5 ← «at» + 3#usize
      let i6 ← Slice.index_usize bytes i5
      ok (core.num.U32.from_be_bytes (Array.make 4#usize [ i, i2, i4, i6 ]))
      ) : Result Std.U32) := rfl

end TcpEffect
