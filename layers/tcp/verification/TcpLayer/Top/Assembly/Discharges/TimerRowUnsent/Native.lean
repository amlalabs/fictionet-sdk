import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Scoreboard

/-! # The native run of `unsent_chosen` on a chosen row

`Tcp::unsent_chosen` with `Prepared::Row at_` and the clock already at the
call's time: the chosen row is read, `Conn::sent` and the refusal after it
are run on it, it is written back, the turn moves past it (back to 0 past the
last row) and nothing stays chosen. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopAssemblyDischarges

variable {M Bf Rn Rw Ow : Type}

/-- `unsent_chosen` on a chosen row `x` whose `Conn::sent` answers `after`. -/
theorem unsent_chosen_row (mem : memory.Memory M Bf Rn Rw Ow) {s : Tcp M Bf Rn Rw Ow}
    {now : U64} {at_ : Usize} {x after : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {cnt next : Usize}
    (selected : s.prepared = .Row at_)
    (clockAt : Machines.callTime now ≤ s.clock.val)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (some x, back))
    (rowNow : x.now = s.clock)
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst x s.built s.clock = ok after)
    (hcount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      (back (some (TcpLayerTopTimersBurst.unsentAfterSent
        (TcpLayerTopTimersBurst.planOccupies s.built.plan) after))) = ok cnt)
    (hnext : at_ + 1#usize = ok next) :
    Tcp.unsent_chosen mem s now = ok { s with
      rows := back (some (TcpLayerTopTimersBurst.unsentAfterSent
        (TcpLayerTopTimersBurst.planOccupies s.built.plan) after)),
      turn := if next < cnt then next else 0#usize, prepared := .Nothing } := by
  simp only [TcpEffect.Tcp.unsent_chosen_eq]
  rw [TcpLayerStepClock.step_clock_of_le mem s now clockAt, bind_ok]
  simp only [uncurry_apply_pair]
  change (match s.prepared with | _ => _) = _
  rw [selected]
  simp only [hmut, bind_ok, uncurry_apply_pair,
    TcpLayerTopTimersBurst.rowAtClock_result_same rowNow, hsent]
  simp only [TcpLayerTopTimersBurst.refused_after_sent_eq, hnext, bind_ok]
  rw [hcount, bind_ok]
  split <;> rfl

end TcpLayerTopAssemblyDischarges
