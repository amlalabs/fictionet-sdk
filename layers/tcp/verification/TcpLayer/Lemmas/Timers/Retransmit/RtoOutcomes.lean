import FictionetLayerTcp
import Library
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Ring.Clear

/-! # What the outcomes of the retransmission timeout leave

`retransmit_timeout_effect` names the calls each outcome of
`Conn::retransmit_timeout` makes: `restore_time_wait_at` (`timeWait`),
`close_row` on the aborted row (`close`) and `backoff_waiting_first`
(`waitingFirst`). The readers of the timeout read what those calls leave
through the facts here, stated once: each call is walked once
(`restore_at_marks`, `aborted_marks`, `backoff_frame`), and
`restore_at_outcome` and `aborted_outcome` are read from the first two.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerRtoOutcomes

open TcpLayerRetransmitTimeout

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What `restore_time_wait_at` leaves on a row `x` with a saved incarnation. -/
structure RestoreAtOutcome (x r : conn.Conn B E) : Prop where
  /-- TIME-WAIT, or CLOSED with the normal close reported when TIME-WAIT has
  already run out. -/
  ends : r.incarnation.state = .TimeWait ∨
    (r.incarnation.state = .Closed ∧ r.reports.close = .Normal ∧ r.reports.pending = true)
  /-- The R1 mark is kept. -/
  r1_advised : r.incarnation.retrans.r1_advised = x.incarnation.retrans.r1_advised
  /-- The owed negative advice is kept. -/
  advice_owed : r.incarnation.retrans.negative_advice_owed = x.incarnation.retrans.negative_advice_owed
  /-- The R1 report is kept. -/
  r1_report : r.reports.r1 = x.reports.r1
  /-- A pending report stays pending. -/
  pending_kept : x.reports.pending = true → r.reports.pending = true

/-- `restore_time_wait_at` on a row with a saved incarnation: TIME-WAIT, or
CLOSED with the normal close reported when TIME-WAIT has already run out; the
R1 marks kept. -/
theorem restore_at_marks (x r : conn.Conn B E) (now : U64)
    (present : x.reopen.saved.isSome = true)
    (run : arrive.Conn.restore_time_wait_at iR iM eR eM x now = ok r) :
    RestoreAtOutcome x r := by
  unfold arrive.Conn.restore_time_wait_at at run
  obtain ⟨restored, restore, run⟩ := Library.bind_ok_inv run
  obtain ⟨state, advisedSame, owedSame, r1Same, pendingSame, _⟩ :=
    TcpLayerTier1.restore_time_wait_fields iR iM eR eM x restored restore present
  obtain ⟨due, -, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨closed, retrans, reports⟩ := TcpLayerTier1.close_row_fields iR iM eR eM _ r run
    exact { ends := Or.inr ⟨closed, by rw [reports], by rw [reports]⟩
            r1_advised := by rw [retrans]; exact advisedSame
            advice_owed := by rw [retrans]; exact owedSame
            r1_report := by rw [reports]; exact r1Same
            pending_kept := fun _ => by rw [reports] }
  · rw [← Library.ok_inj run]
    exact { ends := Or.inl state, r1_advised := advisedSame, advice_owed := owedSame,
            r1_report := r1Same, pending_kept := fun pending => pendingSame.trans pending }

/-- `restore_time_wait_at` on a row with a saved incarnation: TIME-WAIT, or
CLOSED with the normal close reported when TIME-WAIT has already run out. -/
theorem restore_at_outcome (x r : conn.Conn B E) (now : U64)
    (present : x.reopen.saved.isSome = true)
    (run : arrive.Conn.restore_time_wait_at iR iM eR eM x now = ok r) :
    r.incarnation.state = .TimeWait ∨
      (r.incarnation.state = .Closed ∧ r.reports.close = .Normal ∧ r.reports.pending = true) :=
  (restore_at_marks iR iM eR eM x r now present run).ends

/-- What `close_row` leaves on the row an R2 close builds from `x`. -/
structure AbortedOutcome (x r : conn.Conn B E) : Prop where
  /-- CLOSED. -/
  closed : r.incarnation.state = .Closed
  /-- `Aborted` reported. -/
  aborted : r.reports.close = .Aborted
  /-- The report is pending. -/
  pending : r.reports.pending = true
  /-- The send buffer is empty. -/
  send_empty : r.send_buffer.len = 0#usize
  /-- The receive buffer is empty. -/
  recv_empty : r.recv_buffer.len = 0#usize
  /-- The early segments are gone. -/
  early_empty : r.early.len = 0#usize
  /-- The SACKed ranges are gone. -/
  sacked_empty : r.sacked.len = 0#usize
  /-- The R1 mark is kept. -/
  r1_advised : r.incarnation.retrans.r1_advised = x.incarnation.retrans.r1_advised
  /-- The owed negative advice is kept. -/
  advice_owed : r.incarnation.retrans.negative_advice_owed = x.incarnation.retrans.negative_advice_owed
  /-- The R1 report is kept. -/
  r1_report : r.reports.r1 = x.reports.r1

/-- `close_row` on the row an R2 close builds: CLOSED, `Aborted` reported,
its buffers empty, the R1 marks kept. -/
theorem aborted_marks (x r : conn.Conn B E) {sb rb : ring.Ring B} {ea sa : assemble.Runs E}
    (sendClear : ring.Ring.clear iR iM x.send_buffer = ok sb)
    (recvClear : ring.Ring.clear iR iM x.recv_buffer = ok rb)
    (earlyClear : assemble.Runs.clear eR eM x.early = ok ea)
    (sackedClear : assemble.Runs.clear eR eM x.sacked = ok sa)
    (run : arrive.Conn.close_row iR iM eR eM (aborted x sb rb ea sa) = ok r) :
    AbortedOutcome x r := by
  rw [TcpEffect.ring_clear_eq] at sendClear recvClear
  rw [TcpEffect.runs_clear_eq] at earlyClear sackedClear
  rw [← Library.ok_inj sendClear, ← Library.ok_inj recvClear, ← Library.ok_inj earlyClear,
    ← Library.ok_inj sackedClear] at run
  unfold arrive.Conn.close_row at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj run]
  exact { closed := rfl, aborted := rfl, pending := rfl, send_empty := rfl, recv_empty := rfl,
          early_empty := rfl, sacked_empty := rfl, r1_advised := rfl, advice_owed := rfl,
          r1_report := rfl }

/-- `close_row` on the row an R2 close builds: CLOSED, `Aborted` reported,
its buffers empty. -/
theorem aborted_outcome (x r : conn.Conn B E) {sb rb : ring.Ring B} {ea sa : assemble.Runs E}
    (sendClear : ring.Ring.clear iR iM x.send_buffer = ok sb)
    (recvClear : ring.Ring.clear iR iM x.recv_buffer = ok rb)
    (earlyClear : assemble.Runs.clear eR eM x.early = ok ea)
    (sackedClear : assemble.Runs.clear eR eM x.sacked = ok sa)
    (run : arrive.Conn.close_row iR iM eR eM (aborted x sb rb ea sa) = ok r) :
    r.incarnation.state = .Closed ∧ r.reports.close = .Aborted ∧ r.reports.pending = true ∧
    r.send_buffer.len = 0#usize ∧ r.recv_buffer.len = 0#usize ∧
    r.early.len = 0#usize ∧ r.sacked.len = 0#usize :=
  let h := aborted_marks iR iM eR eM x r sendClear recvClear earlyClear sackedClear run
  ⟨h.closed, h.aborted, h.pending, h.send_empty, h.recv_empty, h.early_empty, h.sacked_empty⟩

/-- `backoff_waiting_first` changes only the RTT state, the timers, the idle
deadlines, the ECN reduction mark and `recover`: the state, the buffers,
Karn's sample, the resend mark, the send state, the retry fields and the
reports stay. -/
theorem backoff_frame (x r : conn.Conn B E) (now : U64) (syn : Bool)
    (run : output.Conn.backoff_waiting_first iR iM eR eM x now syn = ok r) :
    r.incarnation.state = x.incarnation.state ∧ r.sacked = x.sacked ∧
    r.send_buffer = x.send_buffer ∧ r.recv_buffer = x.recv_buffer ∧ r.early = x.early ∧
    r.incarnation.karn = x.incarnation.karn ∧
    r.incarnation.ecn = { x.incarnation.ecn with
      reduced_until := TcpLayerTier1.waitingFirstReducedUntil x.send syn } ∧
    r.incarnation.resend = x.incarnation.resend ∧ r.incarnation.send = x.incarnation.send ∧
    r.incarnation.congestion = { x.incarnation.congestion with recover := x.incarnation.send.una } ∧
    r.incarnation.retrans = x.incarnation.retrans ∧ r.reports = x.reports := by
  unfold output.Conn.backoff_waiting_first at run
  rw [TcpLayerTier1.waiting_first_ecn_read, bind_ok] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, armRun, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, _, armed⟩ := TcpLayerTier1.arm_idle_update iR iM eR eM _ _ armRun
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, dueRun, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, _, _, due⟩ := TcpLayerTier1.owe_keep_alive_update iR iM eR eM _ _ _ dueRun
      obtain ⟨_, _, _, rearmed⟩ := TcpLayerTier1.arm_idle_update iR iM eR eM _ _ run
      rw [rearmed, due, armed]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [← Library.ok_inj run, armed]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [← Library.ok_inj run]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end TcpLayerRtoOutcomes
