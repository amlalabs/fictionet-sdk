module

public import FictionetLayerTcp.Groups.seq_wire
public import TcpLayer.Effect.Seq.Wire
import all FictionetLayerTcp.Groups.conn_Conn_tx_tsval

/-! # `Conn::tx_tsval`, the one place proofs read it

The sender's current 32-bit timestamp clock value (RFC 7323 §§4.1, 7.1):
host clock in ms plus the per-connection offset, modulo 2^32.

`tx_tsval_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.Conn.tx_tsval`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::tx_tsval`. -/
theorem conn.Conn.tx_tsval_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.tx_tsval coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  let i ← seq.wire self.now
  ok (core.num.U32.wrapping_add i self.incarnation.send_cold.ts_offset)) := by
  unfold conn.Conn.tx_tsval; rfl

end fictionet_layer_tcp

namespace TcpLayerTopCloseSpec

open fictionet_layer_tcp

/-- A truncated clock plus an offset is addition in the timestamp sequence space. -/
theorem timestamp_word_eq {clock : U64} {word : U32} (offset : U32)
    (wire : seq.wire clock = ok word) :
    UInt32.ofNat (core.num.U32.wrapping_add word offset).val =
      UInt32.ofNat clock.val + UInt32.ofNat offset.val := by
  rw [core.num.U32.wrapping_add_val_eq, UScalar.size_UScalarTyU32, U32.size_eq,
    UInt32.ofNat_mod_size, UInt32.ofNat_add, TcpEffect.wire_val wire, UInt32.ofNat_mod_size]

/-- The connection clock reduced to the wire width, with its per-connection offset. -/
theorem tx_tsval_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ tv : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv ∧
      UInt32.ofNat tv.val = UInt32.ofNat c.now.val + UInt32.ofNat c.incarnation.send_cold.ts_offset.val := by
  obtain ⟨word, wire, _⟩ := TcpEffect.wire_exists c.now
  rw [conn.Conn.tx_tsval_eq, wire, bind_ok]
  exact ⟨_, rfl, timestamp_word_eq c.incarnation.send_cold.ts_offset wire⟩

end TcpLayerTopCloseSpec

end
