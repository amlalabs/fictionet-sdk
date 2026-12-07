module

public import FictionetLayerTcp.Groups.conn_Conn_syn_timestamp_offer

/-! # `Conn::syn_timestamp_offer`, the one place proofs read it

The offer bound to the current handshake, if its initial SYN was sent.

`syn_timestamp_offer_eq` states what the translation computes, exactly. It
is the only proof that unfolds `conn.Conn.syn_timestamp_offer`; every other
proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::syn_timestamp_offer`. -/
theorem conn.Conn.syn_timestamp_offer_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.syn_timestamp_offer coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  match self.incarnation.send_cold.active_ts_offer with
  | conn.SynTimestampOffer.Current => ok self.settings.offer_timestamps
  | conn.SynTimestampOffer.Off => ok false
  | conn.SynTimestampOffer.On => ok true) := by
  unfold conn.Conn.syn_timestamp_offer; rfl

end fictionet_layer_tcp

end
