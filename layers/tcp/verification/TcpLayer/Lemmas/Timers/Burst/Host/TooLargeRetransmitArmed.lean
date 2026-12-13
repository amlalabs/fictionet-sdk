import TcpLayer.Lemmas.Timers.Burst.Host.SegmentLimitFrame
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Effect.Tcp.TooLargeChosen

/-! # A size refusal on a selected row: lowered and re-chosen, or refused with the timer armed

`Layer::unsent` with `SendRefusal::TooLarge(limit)` runs `too_large_chosen`
(`Limit::Segment(limit)`). On the selected row the limit is written first
(`limit_segment`, `segment_limit_written`). When that lowers the row's send
MSS, nothing is sent: the row keeps its send state, RTT, timers and timer
resend end, and nothing is prepared. When it does not, the refusal is taken as
`unsent_chosen` takes it, on the row with the limit written, which reads as the
old row for everything `unsent_chosen_row_retransmit_armed` states.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerStepClock (stepped stepped_eq step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerTopTimersBurstHost

open TcpLayerTopTimersBurst TcpLayerTopTimersBurstSent

variable {M Bf Rn Rw Ow : Type}

theorem too_large_row_retransmit_armed (mem : memory.Memory M Bf Rn Rw Ow)
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s s'' : Tcp M Bf Rn Rw Ow} {old : conn.Conn Bf Rn} {i : Usize} {now : U64} {limit : U32}
    (present : SlotSome mem s i old) (prepared : s.prepared = .Row i)
    (rto_lower : 1000 ≤ old.rtt.rto.val)
    (occupied : 0 < s.built.plan.text.val ∨
      (s.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (run : Tcp.too_large_chosen mem s now (.Segment limit) = ok s'') :
    (∃ row, SlotSome mem s'' i row ∧ row.agreed.send_mss.val < old.agreed.send_mss.val ∧
        row.send = old.send ∧ row.rtt = old.rtt ∧ row.timers = old.timers ∧
        row.send_cold.timer_resent_end = old.send_cold.timer_resent_end ∧ s''.prepared = .Nothing) ∨
      (∃ row, SlotSome mem s'' i row ∧ row.rtt = old.rtt ∧
        old.send_cold.timer_resent_end.val ≤ row.send_cold.timer_resent_end.val ∧
        (row.timers.retransmit ≠ seq.FAR ∨
          seq.FAR.val ≤ s''.clock.val + max 1000 row.rtt.rto.val ∨
        (old.ecn.timer_hold = true ∧ old.timers.retransmit = seq.FAR))) := by
  obtain ⟨n, counted, bound, observed⟩ := present
  rw [TcpEffect.Tcp.too_large_chosen_eq, prepared] at run
  obtain ⟨o0, back0, read0, mut0⟩ := storage.1 s.rows i
  rw [observed] at read0
  obtain rfl := (ok_inj read0).symm
  obtain ⟨⟨entry, back⟩, hmut, run⟩ := bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hmut.symm.trans mut0))
  obtain ⟨limited, hlim, run⟩ := bind_ok_inv run
  obtain ⟨sm, cg, pm, ow, written, smLe, -, owesKept⟩ := segment_limit_written hlim
  subst written
  obtain ⟨newCount, newRead⟩ := storage.2.1 s.rows i old back mut0 (segmentWritten old sm cg pm ow)
  have newCount' := newCount.trans counted
  have readAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      (back (some (segmentWritten old sm cg pm ow))) i = ok (some (segmentWritten old sm cg pm ow)) := by
    rw [newRead i]; simp
  split at run
  · -- the send MSS fell: nothing is sent, the clock steps
    rename_i lowered
    left
    obtain ⟨⟨_, s2⟩, stepRun, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := (ok_inj run).symm
    rw [step_clock_eq] at stepRun
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj stepRun)
    let mid : Tcp M Bf Rn Rw Ow :=
      { s with rows := back (some (segmentWritten old sm cg pm ow)), prepared := .Nothing }
    have rowsEq : (stepped mid now).rows = mid.rows := by
      rw [stepped_eq]; split <;> rfl
    have prepEq : (stepped mid now).prepared = mid.prepared := by
      rw [stepped_eq]; split <;> rfl
    refine ⟨segmentWritten old sm cg pm ow, ⟨n, ?_, bound, ?_⟩, lowered, rfl, rfl, rfl, rfl, prepEq⟩
    · rw [rowsEq]; exact newCount'
    · rw [rowsEq]; exact readAt
  · -- the send MSS stayed: the refusal is taken on the written row
    right
    let s1 : Tcp M Bf Rn Rw Ow :=
      { s with rows := back (some (segmentWritten old sm cg pm ow)), prepared := .Row i }
    change Tcp.unsent_chosen mem s1 now = ok s'' at run
    obtain ⟨row, present', rtt, frontier, timer⟩ :=
      unsent_chosen_row_retransmit_armed mem storage (s := s1)
        (old := segmentWritten old sm cg pm ow) ⟨n, newCount', bound, readAt⟩ rfl rto_lower
        occupied run
    exact ⟨row, present', rtt, frontier, timer⟩

#print axioms too_large_row_retransmit_armed

end TcpLayerTopTimersBurstHost
