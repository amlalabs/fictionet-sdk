module

public import FictionetLayerTcp.Groups.conn_Conn_set_challenge_ack_interval
import all FictionetLayerTcp.Groups.conn_Conn_set_challenge_ack_interval

/-! # `Conn::set_challenge_ack_interval`, the one place proofs read it

Sets the RFC 5961 section 7 challenge-ACK rate-limit window interval in
milliseconds (minimum 1 ms).

`set_challenge_ack_interval_eq` states what the translation computes,
exactly. It is the only proof that unfolds
`conn.Conn.set_challenge_ack_interval`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::set_challenge_ack_interval`. -/
theorem conn.Conn.set_challenge_ack_interval_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (interval_ms : Std.U64) :
  conn.Conn.set_challenge_ack_interval coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self interval_ms = (do
  if interval_ms = 0#u64
  then
    ok
      {
        self
          with
          settings := { self.settings with challenge_interval_ms := 1#u64 }
      }
  else
    ok
      {
        self
          with
          settings :=
            { self.settings with challenge_interval_ms := interval_ms }
      }) := by
  unfold conn.Conn.set_challenge_ack_interval; rfl

end fictionet_layer_tcp

end
