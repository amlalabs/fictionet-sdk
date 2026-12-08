import FictionetLayerTcp.Groups.user_Conn_seat_iss

/-! # `seat_syn_iss`, the one place proofs read it

Seats the initial sequence number on the first SYN (RFC 9293 §3.4.1 and RFC
6191 TIME-WAIT reuse), outlined off the steady-state `plan_row` path. The
timestamp offset (`send_cold.ts_offset`) is already seated when the row
acquires its four-tuple (`open_active`, `listen`, or TIME-WAIT reopen).

`seat_syn_iss_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.seat_syn_iss`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `seat_syn_iss` as the translation writes it. -/
theorem seat_syn_iss_eq
    {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E) (key : Array Std.U8 32#usize) (now : Std.U64) :
    fictionet_layer_tcp.seat_syn_iss coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row key now =
      ((do
      let iss ← isn key row.incarnation.ends now
      let iss1 ←
        if row.reopen.from_tw
        then
          do
          let i ← seq.sub0 row.reopen.prev_max 1#u64
          let prev_last ← seq.wire i
          let b ← seq.lt32 prev_last iss
          if b
          then ok iss
          else
            let i1 ← seq.wire row.reopen.prev_max
            ok (core.num.U32.wrapping_add i1 1#u32)
        else ok iss
      let row1 ←
        user.Conn.seat_iss coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst row iss1
      ok
        { row1 with incarnation := { row1.incarnation with isn_chosen_at := now } }
      ) : Result (conn.Conn B E)) := rfl

end TcpEffect
