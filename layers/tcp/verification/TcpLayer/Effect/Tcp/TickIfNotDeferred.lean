import FictionetLayerTcp.Groups.tick_if_not_deferred
import FictionetLayerTcp.Groups.Tcp_offer

/-! # `tick_if_not_deferred`, the one place proofs read it

Ticks `row` at `now` unless it is marked [`COLD_DEFERRED`], returning
`(reports_pending, negative_advice_owed)`. Out of line so steady-state
`offer` stays compact.

`tick_if_not_deferred_eq` states the call as the translation writes it. It
is the only proof that unfolds `fictionet_layer_tcp.tick_if_not_deferred`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `tick_if_not_deferred` as the translation writes it. -/
theorem tick_if_not_deferred_eq
    {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E) (now : Std.U64) :
    fictionet_layer_tcp.tick_if_not_deferred coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row now =
      ((do
      let i ← lift (row.incarnation.cold_mask &&& conn.COLD_DEFERRED)
      if i != 0#u8
      then ok ((false, false), row)
      else
        let row1 ←
          output.Conn.tick coreconvertAsRefBSliceU8Inst
            coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
            coreconvertAsMutESliceRunInst row now
        ok ((row1.reports.pending, row1.incarnation.retrans.negative_advice_owed),
          row1)
      ) : Result ((Bool × Bool) × (conn.Conn B E))) := rfl

end TcpEffect
