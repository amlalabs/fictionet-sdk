module

public import FictionetLayerTcp.Groups.ring_Ring_capacity
public import FictionetLayerTcp.Groups.conn_Conn_update_step
public import FictionetLayerTcp.Groups.conn_Conn_window_offered
import all FictionetLayerTcp.Groups.conn_Conn_window_offered

/-! # `Conn::window_offered`, the one place proofs read it

RCV.WND as the next segment offers it, before scaling (RFC 9293 section
3.8.6.2.2, the receiver's SWS avoidance): the window that keeps RCV.NXT +
RCV.WND where it was, "until the reduction satisfies: RCV.BUFF - RCV.USER -
RCV.WND >= min( Fr * RCV.BUFF, Eff.snd.MSS )"; then RCV.BUFF - RCV.USER, the
free room.

`window_offered_eq` states what the translation computes, exactly. It is the
only proof that unfolds `conn.Conn.window_offered`; every other proof
rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::window_offered`. -/
theorem conn.Conn.window_offered_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.window_offered coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  let kept ←
    conn.Conn.receive_window coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst self
  let room ←
    conn.Conn.room coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self
  if room = kept
  then ok kept
  else
    let i ←
      conn.Conn.update_step coreconvertAsRefBSliceU8Inst
        coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
        coreconvertAsMutESliceRunInst self
    let i1 ← kept + i
    if room >= i1
    then
      let i2 ← 1#u64 <<< 31#i32
      let i3 ← seq.LIMIT - i2
      if self.incarnation.recv.next >= i3
      then
        conn.Conn.window_offered_near_limit coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst self room
      else ok room
    else ok kept) := by
  unfold conn.Conn.window_offered; rfl

end fictionet_layer_tcp

end
