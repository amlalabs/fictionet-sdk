module

public import FictionetLayerTcp.Groups.conn_Conn_set_challenge_ack_limit
import all FictionetLayerTcp.Groups.conn_Conn_set_challenge_ack_limit

/-! # `Conn::set_challenge_ack_limit`, the one place proofs read it

Sets the RFC 5961 section 7 challenge-ACK rate limit per window.

`set_challenge_ack_limit_eq` states what the translation computes, exactly.
It is the only proof that unfolds `conn.Conn.set_challenge_ack_limit`; every
other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::set_challenge_ack_limit`. -/
theorem conn.Conn.set_challenge_ack_limit_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (limit : Std.U32) :
  conn.Conn.set_challenge_ack_limit coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self limit = (do
  if self.incarnation.challenge.count > limit
  then
    ok
      {
        self
          with
          incarnation :=
            {
              self.incarnation
                with
                challenge := { self.incarnation.challenge with count := limit }
            },
          settings := { self.settings with challenge_limit := limit }
      }
  else
    ok
      { self with settings := { self.settings with challenge_limit := limit } }) := by
  unfold conn.Conn.set_challenge_ack_limit; rfl

end fictionet_layer_tcp

end
