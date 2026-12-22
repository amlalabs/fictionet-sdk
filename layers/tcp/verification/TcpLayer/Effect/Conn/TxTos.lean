module

public import FictionetLayerTcp.Groups.conn_Conn_tx_tos
import all FictionetLayerTcp.Groups.conn_Conn_tx_tos

/-! # `Conn::tx_tos`, the one place proofs read it

The IP TOS octet for an outgoing segment: the connection's Diffserv bits,
plus ECT(0) (`0x02`) on non-retransmitted data segments when ECN was agreed
(RFC 3168 section 6.1.4).

`tx_tos_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.Conn.tx_tos`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::tx_tos`. -/
theorem conn.Conn.tx_tos_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (seq : Std.U64) (text : Std.U64)
  (flags : Std.U8) :
  conn.Conn.tx_tos coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seq text flags = (do
  let b ←
    match self.incarnation.agreed.ecn with
    | conn.Ecn.Off => ok false
    | conn.Ecn.On => ok true
  if b
  then
    let i ← lift (arrive.SYN ||| arrive.RST)
    let i1 ← lift (flags &&& i)
    if (((text > 0#u64) && (¬ (i1 != 0#u8))) && (seq >=
      self.incarnation.send.max)) && (self.incarnation.send.window > 0#u64)
    then let i2 ← lift (self.settings.tos &&& 252#u8)
         ok (i2 ||| 2#u8)
    else ok (self.settings.tos &&& 252#u8)
  else ok (self.settings.tos &&& 252#u8)) := by
  unfold conn.Conn.tx_tos; rfl

end fictionet_layer_tcp

end
