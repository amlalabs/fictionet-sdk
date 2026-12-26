import TcpLayer.Lemmas.Timers.Burst.ClearDeferredBurstLt

/-! # A refused send on the selected row lowers the retry burst

`Tcp.unsent_chosen` writes the selected row back as `unsentAfterSent` of the row `sent`
leaves. A send either advances the ordinary timer order or commits a path repair
(`RowRetryProgress`), so the timer loop's `retryBurst` falls: through `burst` for an
ordinary send, through the repair work left for a path repair. A later clock lowers
`burst` outright. `unsent_chosen_row_burst_lt` is the same step read for `burst` alone. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerTopInv

open TcpLayerStepClock (effNow effNow_val)

set_option autoImplicit false

namespace TcpLayerTopTimersBurst

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem unsent_chosen_row_retry_burst_lt
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s'' : Tcp M Bf Rn Rw Ow) (now : U64) (at_ n : Usize) (c : conn.Conn Bf Rn)
    (hp : s.prepared = Prepared.Row at_)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some c))
    (hsent : ∀ c1, output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (rowAtClock (effNow s now) { c with incarnation := { c.incarnation with wait_v6 := 0#u128 } })
        s.built (effNow s now) = ok c1 →
      RowRetryProgress (effNow s now) c c1 ∧ c1.send.next.val ≤ c1.send.max.val)
    (h : Tcp.unsent_chosen mem s now = ok s'') :
    retryBurst mem s'' < retryBurst mem s := by
  obtain ⟨back0, c1, hmut0, hc1, hs''_fields⟩ :=
    unsent_chosen_row_spec mem hRows s s'' now at_ c hp hrow h
  let restored := unsentAfterSent (planOccupies s.built.plan) c1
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
    obtain ⟨hcnt1, hread1⟩ := hRows.2.1 s.rows at_ c back0 hmut0 restored
    have hprog : RowRetryProgress (effNow s now) c restored :=
      rowRetryProgress_unsentAfterSent (hsent c1 hc1).2 (hsent c1 hc1).1
    rw [heff] at hprog
    exact retryBurst_lt_of_row_update mem hclk_eq
      (by unfold L5; rw [hs''_fields.2.2.2.1, hs''_fields.2.2.2.2, hclk_eq])
      (by rw [hs''_fields.2.2.1]) hcnt (by rw [hs''_fields.2.1]; exact hcnt1.trans hcnt)
      hat hrow (by rw [hs''_fields.2.1, hread1 at_]; simp)
      (fun j hj => by rw [hs''_fields.2.1, hread1 j]; simp [hj]) hprog

end TcpLayerTopTimersBurst
