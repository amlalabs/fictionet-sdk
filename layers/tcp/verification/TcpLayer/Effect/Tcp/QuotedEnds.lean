import FictionetLayerTcp.Groups.quoted_ends_loop

/-! # `quoted_ends`, the one place proofs read it

The source and destination of a quoted packet, read from its IP header
`original` (RFC 792: the "Internet Header" quoted; RFC 4443 2.4 (c): the
invoking packet); `None` when it is too short.

`quoted_ends_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.quoted_ends`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `quoted_ends` as the translation writes it. -/
theorem quoted_ends_eq
    (original : Slice Std.U8) :
    fictionet_layer_tcp.quoted_ends original =
      ((do
      let b ← core.slice.Slice.is_empty original
      if b
      then ok none
      else
        let i ← Slice.index_usize original 0#usize
        let i1 ← i >>> 4#i32
        if i1 = 6#u8
        then
          let i2 := Slice.len original
          if i2 < 40#usize
          then ok none
          else
            let s := Array.repeat 16#usize 0#u8
            let d := Array.repeat 16#usize 0#u8
            let (s1, d1) ← quoted_ends_loop original s d 0#usize
            ok (some (fictionet_core.addresses.Address.V6 s1,
              fictionet_core.addresses.Address.V6 d1))
        else
          let i2 := Slice.len original
          if i2 < 20#usize
          then ok none
          else
            let i3 ← Slice.index_usize original 12#usize
            let i4 ← Slice.index_usize original 13#usize
            let i5 ← Slice.index_usize original 14#usize
            let i6 ← Slice.index_usize original 15#usize
            let i7 ← Slice.index_usize original 16#usize
            let i8 ← Slice.index_usize original 17#usize
            let i9 ← Slice.index_usize original 18#usize
            let i10 ← Slice.index_usize original 19#usize
            ok (some (fictionet_core.addresses.Address.V4
              (Array.make 4#usize [ i3, i4, i5, i6 ]),
              fictionet_core.addresses.Address.V4
              (Array.make 4#usize [ i7, i8, i9, i10 ])))
      ) : Result (Option (fictionet_core.addresses.Address × fictionet_core.addresses.Address))) := rfl

end TcpEffect
