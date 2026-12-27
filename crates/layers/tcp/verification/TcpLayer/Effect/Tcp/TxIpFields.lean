import FictionetLayerTcp.Groups.tx_ip_fields

/-! # `tx_ip_fields`, the one place proofs read it

Computes per-connection IP TOS and Hop Limit for a row with `COLD_TX` set,
outlined off the steady-state TX path and returning scalars in registers.

`tx_ip_fields_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.tx_ip_fields`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `tx_ip_fields` as the translation writes it. -/
theorem tx_ip_fields_eq
    {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E) (plan : output.Plan) :
    fictionet_layer_tcp.tx_ip_fields coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row plan =
      ((do
      let i ←
        conn.Conn.tx_tos coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
          coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row
          plan.seq plan.text plan.flags
      ok (i, row.settings.hop_limit)
      ) : Result (Std.U8 × (Option Std.U8))) := rfl

end TcpEffect
