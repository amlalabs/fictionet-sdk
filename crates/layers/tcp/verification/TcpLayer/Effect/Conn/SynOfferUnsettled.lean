module

public import FictionetLayerTcp.Groups.conn_Conn_syn_offer_unsettled
import all FictionetLayerTcp.Groups.conn_Conn_syn_offer_unsettled

/-! # `Conn::syn_offer_unsettled`, the one place proofs read it

Whether this end's SYN has gone and the options it offered are not settled
yet: SYN-SENT after the SYN went, and the SYN-RECEIVED of a simultaneous
open until the crossed SYN,ACK is taken.

`syn_offer_unsettled_eq` states what the translation computes, exactly. It
is the only proof that unfolds `conn.Conn.syn_offer_unsettled`; every other
proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::syn_offer_unsettled`. -/
theorem conn.Conn.syn_offer_unsettled_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.syn_offer_unsettled coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  match self.incarnation.state with
  | conn.State.Closed => ok false
  | conn.State.Listen => ok false
  | conn.State.SynSent =>
    ok (self.incarnation.send.iss < self.incarnation.send.max)
  | conn.State.SynReceived =>
    let b ←
      match self.incarnation.send_cold.crossing with
      | conn.Crossing.Settled => ok true
      | conn.Crossing.Awaited => ok false
      | conn.Crossing.Arrived => ok false
    ok (¬ b)
  | conn.State.Established => ok false
  | conn.State.FinWait1 => ok false
  | conn.State.FinWait2 => ok false
  | conn.State.CloseWait => ok false
  | conn.State.Closing => ok false
  | conn.State.LastAck => ok false
  | conn.State.TimeWait => ok false) := by
  unfold conn.Conn.syn_offer_unsettled; rfl

end fictionet_layer_tcp

end
