module

public import FictionetLayerTcp.Groups.conn_Conn_time_wait_due
import all FictionetLayerTcp.Groups.conn_Conn_time_wait_due

/-! # `Conn::time_wait_due`, the one place proofs read it

Whether a `TIME-WAIT` row has reached its 2 MSL expiry at `now`, including
the exact `twAnchor + 2 * MSL_MS == FAR` (`u64::MAX`) corner.

`time_wait_due_eq` states what the translation computes, exactly. It is the
only proof that unfolds `conn.Conn.time_wait_due`; every other proof
rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::time_wait_due`. -/
theorem conn.Conn.time_wait_due_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (now : Std.U64) :
  conn.Conn.time_wait_due coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self now = (do
  let b ←
    match self.incarnation.state with
    | conn.State.Closed => ok false
    | conn.State.Listen => ok false
    | conn.State.SynSent => ok false
    | conn.State.SynReceived => ok false
    | conn.State.Established => ok false
    | conn.State.FinWait1 => ok false
    | conn.State.FinWait2 => ok false
    | conn.State.CloseWait => ok false
    | conn.State.Closing => ok false
    | conn.State.LastAck => ok false
    | conn.State.TimeWait => ok true
  if b
  then
    let b1 ← seq.reached self.incarnation.timers.time_wait now
    if b1
    then ok true
    else ok ((now = seq.FAR) && self.incarnation.tw_at_far)
  else ok false) := by
  unfold conn.Conn.time_wait_due; rfl

end fictionet_layer_tcp

end
