import FictionetLayerTcp
import Library
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Output.BackoffWaitingFirst
import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Ring.Clear

/-! # What the outcomes of the retransmission timeout leave

The abort and first-transmission backoff cases of `retransmit_timeout_effect`
read the existing close-row and backoff effects through these shared facts.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerRtoOutcomes

open TcpLayerRetransmitTimeout

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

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
  rw [TcpEffect.close_row_eq] at run
  rw [← Library.ok_inj run]
  exact { closed := rfl, aborted := rfl, pending := rfl, send_empty := rfl, recv_empty := rfl,
          early_empty := rfl, sacked_empty := rfl, r1_advised := rfl, advice_owed := rfl,
          r1_report := rfl }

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
  cases (TcpEffect.backoff_waiting_first_effect iR iM eR eM x now syn r).mp run with
  | idle_off =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | idle_quiet _ _ _ arm _ =>
    obtain ⟨_, _, _, armed⟩ := TcpLayerTier1.arm_idle_update iR iM eR eM _ _ arm
    rw [armed]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | idle_keep_alive _ _ _ arm _ owe armAgain =>
    obtain ⟨_, _, _, armed⟩ := TcpLayerTier1.arm_idle_update iR iM eR eM _ _ arm
    obtain ⟨_, _, _, _, due⟩ := TcpLayerTier1.owe_keep_alive_update iR iM eR eM _ _ _ owe
    obtain ⟨_, _, _, rearmed⟩ := TcpLayerTier1.arm_idle_update iR iM eR eM _ _ armAgain
    rw [rearmed, due, armed]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end TcpLayerRtoOutcomes
