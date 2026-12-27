module

public import FictionetLayerTcp.Groups.conn_Conn_window_offered_near_limit
import all FictionetLayerTcp.Groups.conn_Conn_window_offered_near_limit

/-! # `Conn::window_offered_near_limit`, the one place proofs read it

Cold check near the lifted sequence ceiling (`seq::LIMIT`) so opening the
receive window keeps the right edge below `LIMIT - 1`: the room, or else the
largest window that stays below, `LIMIT - 2 - RCV.NXT` (less than the room
there, and at least the kept window since the right edge is below `LIMIT -
1`). The window offered grows with the room, so a window update a read owes
is still one after a later read.

`window_offered_near_limit_eq` states what the translation computes,
exactly. It is the only proof that unfolds
`conn.Conn.window_offered_near_limit`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::window_offered_near_limit`. -/
theorem conn.Conn.window_offered_near_limit_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (room : Std.U64) :
  conn.Conn.window_offered_near_limit coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self room = (do
  let i ← 65535#u64 <<< self.incarnation.agreed.receive_shift
  let i1 ← seq.min64 room i
  let i2 ← lift (core.num.U64.saturating_add self.incarnation.recv.next i1)
  let i3 ← seq.LIMIT - 1#u64
  if i2 < i3
  then ok room
  else let i4 ← seq.LIMIT - 2#u64
       i4 - self.incarnation.recv.next) := by
  unfold conn.Conn.window_offered_near_limit; rfl

end fictionet_layer_tcp

end
