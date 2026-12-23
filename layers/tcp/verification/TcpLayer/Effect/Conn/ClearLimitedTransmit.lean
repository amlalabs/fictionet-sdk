module

public import FictionetLayerTcp.Groups.conn_Conn_clear_limited_transmit
import all FictionetLayerTcp.Groups.conn_Conn_clear_limited_transmit
public import Library

/-! # `Conn::clear_limited_transmit`, the one place proofs read it

`clear_limited_transmit_eq`: the call always answers, with `clearLimitedTransmit` of the row.
No other proof unfolds `conn.Conn.clear_limited_transmit`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace TcpLayerTopTimersTickRto
open fictionet_layer_tcp

/-- The row with the Limited Transmit mark taken off its cold mask and the two
counters behind the mark zero, if the mark is on; the row itself otherwise. -/
abbrev clearLimitedTransmit {B E : Type _} (row : conn.Conn B E) : conn.Conn B E :=
  let limited := (row.incarnation.cold_mask &&& conn.COLD_LIMITED) != 0#u8
  { row with
    incarnation.cold_mask := if limited then row.incarnation.cold_mask &&& ~~~ conn.COLD_LIMITED else row.incarnation.cold_mask
    incarnation.send_cold := { row.incarnation.send_cold with
      limited_sent := if limited then 0#u64 else row.incarnation.send_cold.limited_sent
      limited_credit := if limited then 0#u8 else row.incarnation.send_cold.limited_credit } }

end TcpLayerTopTimersTickRto

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::clear_limited_transmit`. -/
theorem conn.Conn.clear_limited_transmit_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.clear_limited_transmit coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self =
    ok (TcpLayerTopTimersTickRto.clearLimitedTransmit self) := by
  unfold conn.Conn.clear_limited_transmit; simp only [lift, bind_ok, TcpLayerTopTimersTickRto.clearLimitedTransmit]
  split <;> simp_all

end fictionet_layer_tcp

end
