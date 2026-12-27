import TcpLayer.Lemmas.Timers.Burst.ClearDeferredBurstLt

/-! # A written send on the selected row lowers the retry burst

`Tcp.write_chosen` writes the selected row back as the row `sent` leaves. A send
either advances the ordinary timer order or commits a path repair
(`RowRetryProgress`), so the timer loop's `retryBurst` falls: through `burst` for an
ordinary send, through the repair work left for a path repair. A later clock lowers
`burst` outright. `write_chosen_row_burst_lt` is the same step read for `burst` alone. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerTopInv

open TcpLayerStepClock (effNow effNow_val)

set_option autoImplicit false

namespace TcpLayerTopTimersBurst

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem write_chosen_row_retry_burst_lt
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s'' : Tcp M Bf Rn Rw Ow) (now : U64) (out out' : Slice U8) (at_ n : Usize) (c : conn.Conn Bf Rn)
    (hp : s.prepared = Prepared.Row at_)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some c))
    (hwrite_ok : ∀ b out2, output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c s.built out = ok (b, out2) → b = true)
    (hsent : ∀ c1, output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock (effNow s now) c) s.built (effNow s now) = ok c1 →
      RowRetryProgress (effNow s now) c c1)
    (h : Tcp.write_chosen mem s now out = ok (s'', out')) :
    retryBurst mem s'' < retryBurst mem s := by
  obtain ⟨back0, c1, hmut0, _, hc1, hs''_fields⟩ :=
    write_chosen_row_spec mem hRows s s'' now out out' at_ c hp hrow hwrite_ok h
  by_cases hgt : s.clock.val < Machines.callTime now
  · exact retryBurst_lt_of_burst mem
      (burst_lt_of_clock_gt mem (by rw [hs''_fields.1, effNow_val]; omega))
  · have heff : effNow s now = s.clock := by
      unfold effNow
      have hng : ¬ (TcpLayerStepClock.clockAt now > s.clock) := fun hc => hgt (by
        have hv : s.clock.val < (TcpLayerStepClock.clockAt now).val := hc
        rwa [TcpLayerStepClock.clockAt_val] at hv)
      simp [hng]
    have hclk_eq : s''.clock = s.clock := hs''_fields.1.trans heff
    obtain ⟨hcnt1, hread1⟩ := hRows.2.1 s.rows at_ c back0 hmut0 c1
    have hprog := hsent c1 hc1
    rw [heff] at hprog
    exact retryBurst_lt_of_row_update mem hclk_eq
      (by unfold L5; rw [hs''_fields.2.2.2.1, hs''_fields.2.2.2.2, hclk_eq])
      (by rw [hs''_fields.2.2.1]) hcnt (by rw [hs''_fields.2.1]; exact hcnt1.trans hcnt)
      hat hrow (by rw [hs''_fields.2.1, hread1 at_]; simp)
      (fun j hj => by rw [hs''_fields.2.1, hread1 j]; simp [hj]) hprog

end TcpLayerTopTimersBurst
