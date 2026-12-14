import StorageLaws
import TcpLayer.Effect.Icmp.LimitSegmentFrame
import TcpLayer.Lemmas.Timers.Burst.SteppedRetryBurstLe

/-! # A size refusal that lowers the send MSS lowers the retry burst

`Tcp::too_large_chosen` (lib.rs): when the carrier's segment budget lowers
the selected row's send MSS (`limit_segment`), the prepared segment is
dropped and the clock stepped. `limit_segment` writes only the row's send
MSS, path MSS, `owes` and congestion state, none of which `burst` reads, so
`burst` is kept, or lowered by a later clock; the row's send MSS, which
`mssBudget` counts for a live row, falls. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock (stepped)

set_option autoImplicit false

namespace TcpLayerTopTimersBurstHost

variable {M Bf Rn Rw Ow : Type}

theorem too_large_lowered_retry_burst_lt {mem : memory.Memory M Bf Rn Rw Ow}
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s after : Tcp M Bf Rn Rw Ow} {i : Usize} {row checked : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {now : U64} {cap : U32}
    (present : SlotSome mem s i row)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i =
      ok (some row, back))
    (limited : icmp.Conn.limit_segment mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (.Segment cap) 0#u16 0#u16 = ok checked)
    (live : HasFourTuple row.incarnation.state)
    (lower : checked.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss)
    (run : stepped { s with rows := back (some checked), prepared := .Nothing } now = after) :
    retryBurst mem after < retryBurst mem s := by
  obtain ⟨n, counted, bound, entry⟩ := present
  obtain ⟨newCount, newRead⟩ := storage.2.1 s.rows i row back read checked
  subst run
  let limitedHost : Tcp M Bf Rn Rw Ow := { s with rows := back (some checked), prepared := .Nothing }
  have count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count limitedHost.rows = ok n :=
    newCount.trans counted
  have written : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row limitedHost.rows i =
      ok (some checked) := by
    show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some checked)) i = _
    rw [newRead i]; simp
  have others : ∀ j, j ≠ i →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row limitedHost.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
    intro j other
    show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some checked)) j = _
    rw [newRead j]; simp [other]
  obtain ⟨owes, sendMss, pathMss, cong, frame⟩ := TcpEffect.limit_segment_frame limited
  have drop : rowMssBudget checked < rowMssBudget row :=
    rowMssBudget_live_lt (after := checked) live (by rw [frame]) lower
  subst frame
  have kept : burst mem limitedHost ≤ burst mem s :=
    burst_le_of_row_update mem (s' := limitedHost) rfl (le_refl _) (le_refl _) counted count
      bound entry written others (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, le_refl _⟩⟩⟩)
  have budget : mssBudget mem limitedHost < mssBudget mem s := by
    have sum := mssBudget_update mem (s' := limitedHost) counted count bound entry written others
    omega
  have limitedLt : retryBurst mem limitedHost < retryBurst mem s := by
    by_cases strict : burst mem limitedHost < burst mem s
    · exact retryBurst_lt_of_burst mem strict
    · exact retryBurst_lt_of_mss mem (le_antisymm kept (Nat.le_of_not_lt strict)) budget
  exact lt_of_le_of_lt (retryBurst_stepped_le mem limitedHost now) limitedLt

end TcpLayerTopTimersBurstHost
