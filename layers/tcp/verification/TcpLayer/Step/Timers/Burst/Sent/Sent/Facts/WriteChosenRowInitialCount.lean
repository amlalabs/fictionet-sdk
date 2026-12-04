import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerStepClock
open TcpLayerTopTimersWake (far_val)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

/-- A prepared control write publishes the native retry fields on the selected slot. -/
theorem write_chosen_row_retry_fields {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s s' : Tcp M Bf Rn Rw Ow} {old : conn.Conn Bf Rn}
    {i : Usize} {now : U64} {out out' : Slice U8}
    (present : SlotSome mem s i old) (prepared : s.prepared = .Row i)
    (noText : s.built.plan.text = 0#u64)
    (writes : ∀ b result, output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built out = ok (b, result) → b = true)
    (run : Tcp.write_chosen mem s now out = ok (s', out')) :
    ∃ row, SlotSome mem s' i row ∧
      (old.incarnation.timers.retransmit = seq.FAR →
        old.incarnation.send.max = old.incarnation.send.una → old.retrans.first_handoff = .None →
        (s.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 →
        row.incarnation.retrans.retry_since = s'.clock ∧ row.incarnation.retrans.retransmissions = 0#u8) ∧
      (old.incarnation.timers.retransmit ≠ seq.FAR → old.incarnation.ecn.timer_hold = false →
        row.incarnation.retrans.retry_since = old.incarnation.retrans.retry_since ∧
          row.incarnation.retrans.retransmissions = old.incarnation.retrans.retransmissions) := by
  obtain ⟨count, counted, bound, observed⟩ := present
  obtain ⟨back, row, read, _, sent, clock, rows, _⟩ :=
    TcpLayerTopTimersBurst.write_chosen_row_spec mem storage
      s s' now out out' i old prepared observed writes run
  obtain ⟨sameCount, readBack⟩ := storage.2.1 s.rows i old back read row
  refine ⟨row, ⟨count, ?_, bound, ?_⟩, ?_, ?_⟩
  · rw [rows]
    exact sameCount.trans counted
  · rw [rows, readBack]
    simp
  · intro unarmed stopped fresh control
    rw [clock]
    exact sent_starts_wire_retry _ _ _ _ (effNow s now) (rowAtClock (effNow s now) old) row s.built noText control unarmed stopped fresh sent
  · intro armed unheld
    exact sent_keeps_armed_retry _ _ _ _ (effNow s now) (rowAtClock (effNow s now) old) row s.built noText armed unheld sent

/-- A successful write preserves the FIN marker of an ESTABLISHED row in its slot. -/
theorem write_chosen_established_fin_frame {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s s' : Tcp M Bf Rn Rw Ow} {old : conn.Conn Bf Rn}
    {i : Usize} {now : U64} {out out' : Slice U8}
    (present : SlotSome mem s i old) (prepared : s.prepared = .Row i)
    (rtoLower : 1000 ≤ old.rtt.rto.val)
    (writes : ∀ b result, output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built out = ok (b, result) → b = true)
    (run : Tcp.write_chosen mem s now out = ok (s', out')) :
    ∃ row, SlotSome mem s' i row ∧
      (row.incarnation.state = .Established → old.state = .Established ∧ row.incarnation.send.fin = old.send.fin) := by
  obtain ⟨count, counted, bound, observed⟩ := present
  obtain ⟨back, row, read, _, sent, _, rows, _⟩ :=
    TcpLayerTopTimersBurst.write_chosen_row_spec mem storage
      s s' now out out' i old prepared observed writes run
  obtain ⟨sameCount, readBack⟩ := storage.2.1 s.rows i old back read row
  refine ⟨row, ⟨count, ?_, bound, ?_⟩,
    sent_established_fin_frame _ _ _ _ (effNow s now) (rowAtClock (effNow s now) old) row s.built sent rtoLower⟩
  · rw [rows]
    exact sameCount.trans counted
  · rw [rows, readBack]
    simp

#print axioms write_chosen_established_fin_frame

/-- The successful prepared-row write publishes the exact native initial
count in the same selected storage slot. -/
theorem write_chosen_row_initial_count {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s s' : Tcp M Bf Rn Rw Ow} {old : conn.Conn Bf Rn}
    {i : Usize} {now : U64} {out out' : Slice U8}
    (present : SlotSome mem s i old) (prepared : s.prepared = .Row i)
    (rto_lower : 1000 ≤ old.rtt.rto.val)
    (writes : ∀ b result, output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built out = ok (b, result) → b = true)
    (run : Tcp.write_chosen mem s now out = ok (s', out')) :
    ∃ row endSeq, SlotSome mem s' i row ∧ SentCursor old s.built.plan row endSeq ∧
      row.incarnation.send_cold.iw_sent = if s.built.plan.text > 0#u64 then
        if (old.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW)) != 0#u8 then
          if (old.cold_mask &&& conn.COLD_IW) != 0#u8
          then (TcpLayerTopTimersEmitSent.scIW old s.built.plan old.send.max endSeq).iw_sent
          else old.send_cold.iw_sent
        else old.send_cold.iw_sent
      else old.send_cold.iw_sent := by
  obtain ⟨count, counted, bound, observed⟩ := present
  obtain ⟨back, row, read, _, sent, _, rows, _⟩ :=
    TcpLayerTopTimersBurst.write_chosen_row_spec mem storage
      s s' now out out' i old prepared observed writes run
  obtain ⟨endSeq, cursor, counter⟩ := sent_initial_count _ _ _ _
    (effNow s now) (rowAtClock (effNow s now) old) row s.built rto_lower sent
  obtain ⟨sameCount, readBack⟩ := storage.2.1 s.rows i old back read row
  refine ⟨row, endSeq, ⟨count, ?_, bound, ?_⟩, cursor.before_clock, counter⟩
  · rw [rows]
    exact sameCount.trans counted
  · rw [rows, readBack]
    simp

#print axioms write_chosen_row_initial_count

end TcpLayerTopTimersBurstSent
