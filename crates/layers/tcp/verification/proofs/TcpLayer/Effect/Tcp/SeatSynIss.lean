import FictionetLayerTcp.Groups.seat_syn_iss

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

/-- The microsecond of a choice at `now` milliseconds, by a clock that shows `micros`. -/
def isnTime (now micros : Std.U64) : Std.U64 :=
  core.num.U64.wrapping_add (core.num.U64.wrapping_mul now 1000#u64) ⟨micros.bv % 1000#64⟩

/-- The choice is in the millisecond `now`, or before it when the product wraps. -/
theorem isnTime_ms (now micros : Std.U64) : (isnTime now micros).val / 1000 ≤ now.val := by
  simp only [isnTime, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq]
  have part : (⟨micros.bv % 1000#64⟩ : Std.U64).val < 1000 := Nat.mod_lt _ (by decide)
  have product := Nat.mod_le (now.val * 1000) (UScalar.size .U64)
  have sum := Nat.mod_le (now.val * 1000 % UScalar.size .U64 + (⟨micros.bv % 1000#64⟩ : Std.U64).val)
    (UScalar.size .U64)
  change (now.val * 1000 % UScalar.size .U64 + _) % UScalar.size .U64 / 1000 ≤ now.val
  omega

/-- A microsecond of the millisecond `now` that the time of the choice keeps in 64 bits. -/
theorem isnTime_shows (now micros : Std.U64) :
    ∃ chosen, chosen / 1000 = now.val ∧ chosen % 2 ^ 64 = (isnTime now micros).val := by
  have part : (⟨micros.bv % 1000#64⟩ : Std.U64).val < 1000 := Nat.mod_lt _ (by decide)
  refine ⟨now.val * 1000 + (⟨micros.bv % 1000#64⟩ : Std.U64).val, by omega, ?_⟩
  simp [isnTime, U64.size, U64.numBits]

/-- `seat_syn_iss` as the translation writes it, but for the time, that `isnTime` names. -/
theorem seat_syn_iss_eq
    {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E) (key : Array Std.U8 32#usize) {micros : Std.U64} (now : Std.U64) :
    fictionet_layer_tcp.seat_syn_iss coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row key micros now =
      ((do
      let iss ← isn key row.incarnation.ends (isnTime now micros)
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
        { row1 with incarnation := { row1.incarnation with isn_chosen_at := isnTime now micros } }
      ) : Result (conn.Conn B E)) := by
  have part : micros % 1000#u64 = ok (⟨micros.bv % 1000#64⟩ : Std.U64) := by simp [HMod.hMod, UScalar.rem]
  simp only [fictionet_layer_tcp.seat_syn_iss, isnTime, lift, bind_ok, part]

end TcpEffect
