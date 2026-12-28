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
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Effect.Output.PlanAsk
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Output.LimitedTransmitRoom

/-! # TcpLayerTopTimersBurstSent: PlanFacts, PlanKind and PlanCursor -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

/-! ## 1. `PlanFacts` classification of `output.Conn.plan` -/

/-- A repair occupies sequence space as buffered data or as the pending FIN. -/
inductive PathRetryOccupation (send : conn.Sending) (finPending : Bool) (pl : output.Plan) : Prop where
  | data (positive : 0 < pl.text.val)
  | fin (pending : finPending = true) (sent : send.fin = .Sent pl.seq)
      (empty : pl.text = 0#u64) (flags : pl.flags = arrive.ACK ||| arrive.FIN)
      (before_max : pl.seq.val < send.max.val)

abbrev PlanRetryOccupies {B E : Type} (row : conn.Conn B E) (pl : output.Plan) : Prop :=
  PathRetryOccupation row.incarnation.send row.flight.retry_fin pl

/-- An outstanding path-MTU retry advances the flight cursor instead of SND.NXT. -/
structure PathRetryProgress (send : conn.Sending) (resend : conn.Resend)
    (recovery : congestion.Recovery) (retryAt retryEnd : U64) (finPending : Bool)
    (pl : output.Plan) : Prop where
  noResend : resend = .No
  atMax : send.next = send.max
  windowOpen : send.window > 0#u64
  notFast : recovery ≠ .Fast
  retryActive : retryEnd ≠ 0#u64
  afterRetryCursor : retryAt.val ≤ pl.seq.val
  occupies : PathRetryOccupation send finPending pl
  withinMax : pl.seq.val + pl.text.val ≤ send.max.val

abbrev PlanPathRetryProgress {B E : Type} (row : conn.Conn B E) (pl : output.Plan) : Prop :=
  PathRetryProgress row.incarnation.send row.incarnation.resend row.incarnation.congestion.recovery
    row.flight.retry_at row.flight.retry_end row.flight.retry_fin pl

/-- A row that probes a closed window plans on the cold path. -/
def ProbeCold {B E : Type} (c : conn.Conn B E) : Prop :=
  TcpEffect.probing c = true → (c.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8

/-- Exact progress property of a planned segment `pl` on row `c`:
at least one strictly decreasing component in `output.Conn.sent` (`send.next`,
`resend`, the ask that is due, `ack_owed`, or the unprocessed path-MTU retry range). -/
structure PlanFacts {B E : Type} (c : conn.Conn B E) (pl : output.Plan) : Prop where
  seq_ge_iss_or_asks :
    c.incarnation.send.iss.val ≤ pl.seq.val ∨
    (pl.seq.val + 1 = c.incarnation.send.next.val ∧ pl.text = 0#u64 ∧
      (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 ∧
      TcpEffect.askDue c = true ∧ c.incarnation.send.max = c.incarnation.send.una)
  seq_le_max : pl.seq.val ≤ c.incarnation.send.max.val
  progress :
    let syn := if ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0
    let fin := if ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0
    let endPos := pl.seq.val + pl.text.val + syn + fin
    (c.incarnation.send.next.val < endPos ∧ pl.seq.val < endPos) ∨
    (c.incarnation.resend = conn.Resend.First) ∨
    (c.incarnation.resend = conn.Resend.Lost ∧ c.incarnation.send_cold.rxt.val < pl.seq.val + pl.text.val ∧
      pl.seq.val + pl.text.val ≤ c.incarnation.send.max.val) ∨
    (TcpEffect.askDue c = true ∧ pl.seq.val < c.incarnation.send.next.val ∧
      pl.text = 0#u64 ∧ (pl.flags &&& arrive.FIN) = 0#u8 ∧
      (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 ∧ c.incarnation.send.max = c.incarnation.send.una ∧
      c.incarnation.state ≠ .TimeWait) ∨
    (c.incarnation.ack_owed = true ∧ (pl.flags &&& arrive.ACK) ≠ 0#u8 ∧ pl.text = 0#u64) ∨
    PlanPathRetryProgress c pl
  /-- A segment below SND.UNA with no text and no FIN asks the peer for an answer, at SND.NXT - 1:
  a keep-alive (RFC 9293 section 3.8.4) or a closed window's probe (section 3.8.6.1). Every other
  plan carries text or the FIN, or starts at SND.NXT or at `empty_seq`. -/
  asks : pl.seq.val < c.incarnation.send.next.val →
    pl.seq.val < c.incarnation.send.una.val → pl.text = 0#u64 →
    (pl.flags &&& arrive.FIN) = 0#u8 →
    TcpEffect.askDue c = true ∧ c.incarnation.state ≠ .TimeWait

theorem PlanFacts.at_clock {B E : Type} {row : conn.Conn B E} {plan : output.Plan}
    (facts : PlanFacts row plan) (clock : U64) : PlanFacts (rowAtClock clock row) plan := by
  have due (asks : TcpEffect.askDue row = true) : TcpEffect.askDue (rowAtClock clock row) = true :=
    TcpEffect.askDue_later (rowAtClock_mono clock row) asks
  refine ⟨facts.seq_ge_iss_or_asks.imp_right fun ⟨seq, text, flags, asks, idle⟩ => ⟨seq, text, flags, due asks, idle⟩,
    facts.seq_le_max, ?_, fun next una text fin => (facts.asks next una text fin).imp_left due⟩
  rcases facts.progress with advances | first | lost | ⟨asks, rest⟩ | ack | retry
  · exact Or.inl advances
  · exact Or.inr (Or.inl first)
  · exact Or.inr (Or.inr (Or.inl lost))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨due asks, rest⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ack))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr retry))))

/-- The source kind of an occupying segment that `output.Conn.plan` gives
(`crates/layers/tcp/src/output.rs`): a SYN; new or rewound text taken by `sendable_unsent`,
which lies within the send window and cwnd from SND.UNA; a FIN alone (`fin_goes` has no
window check); text that the persist timer lets go (`reached(persist, now)`, `plan_no_resend` and
`plan_new_cold`) within that bound; or Limited Transmit with room in the pipe. -/
def PlanKind {B E : Type}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true ∨
  (0 < pl.text.val ∧
    c.incarnation.send.next.val + pl.text.val ≤ c.incarnation.send.una.val + min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val) ∨
  (pl.text = 0#u64 ∧ (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true ∧
    (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false) ∨
  (seq.reached c.incarnation.timers.persist c.now = ok true ∧
    c.incarnation.send.max = c.incarnation.send.una ∧
    c.incarnation.send.next.val + pl.text.val ≤
      c.incarnation.send.una.val + min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val) ∨
  (TcpLayerSegmentOut.LimitedTransmitPlan c pl ∧ TcpEffect.LimitedTransmitRoomRun eR eM c true ∧
    (c.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) ≠ 0#u8)

/-- A path-MTU retry segment planned with `SND.NXT = SND.MAX` and no resend owed. -/
structure PathRetryBounds (send : conn.Sending) (recovery : congestion.Recovery)
    (timerResentEnd : U64) (finPending : Bool) (pl : output.Plan) : Prop where
  atMax : send.next = send.max
  aboveUna : send.una.val ≤ pl.seq.val
  occupies : PathRetryOccupation send finPending pl
  withinMax : pl.seq.val + pl.text.val ≤ send.max.val
  windowOpen : 0 < send.window.val
  afterTimeout : recovery = .Timeout →
    pl.seq.val + pl.text.val ≤ max send.una.val timerResentEnd.val

abbrev PlanPathRetry {B E : Type} (row : conn.Conn B E) (pl : output.Plan) : Prop :=
  PathRetryBounds row.incarnation.send row.incarnation.congestion.recovery
    row.incarnation.send_cold.timer_resent.end row.flight.retry_fin pl

/-- The planner side of a send: with no resend owed, a planned segment that uses
sequence space starts at SND.NXT and has one of the `PlanKind` sources, or is a
path-MTU retry (`PlanPathRetry`). -/
def PlanCursor {B E : Type}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  c.incarnation.resend = .No → (0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
    (pl.seq = c.incarnation.send.next ∧ PlanKind eR eM c pl) ∨ PlanPathRetry c pl

/-- A planned segment that uses sequence space starts at SND.NXT and has one of the `PlanKind`
sources, whatever resend is owed (the plans of `plan_no_resend`, `plan_syn`, `plan_ack`). -/
def PlanNew {B E : Type}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  (0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
    pl.seq = c.incarnation.send.next ∧ PlanKind eR eM c pl

/-- `PlanNew` for a plan with no resend owed, or with text at SND.MAX: a resend owed plans a
segment again below SND.MAX (`plan_first`, `plan_lost`) or falls back to `plan_no_resend`, and a
path-MTU retry plans below SND.MAX with `SND.NXT = SND.MAX`. -/
def PlanAtMax {B E : Type}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  (0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
    (c.incarnation.resend = .No ∨ (0 < pl.text.val ∧ pl.seq = c.incarnation.send.max)) →
    (pl.seq = c.incarnation.send.next ∧ PlanKind eR eM c pl) ∨ PlanPathRetry c pl

theorem planAtMax_of_new {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c : conn.Conn B E} {pl : output.Plan}
    (h : PlanFacts c pl ∧ PlanNew eR eM c pl) : PlanFacts c pl ∧ PlanAtMax eR eM c pl :=
  ⟨h.1, fun occ _ => Or.inl (h.2 occ)⟩

theorem quiet_new {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (c : conn.Conn B E) (pl : output.Plan)
    (ht : pl.text = 0#u64) (hf : (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8) :
    PlanNew eR eM c pl := by
  intro hocc
  rw [ht, hf] at hocc
  have z : (0#u64 : U64).val = 0 := rfl
  rcases hocc with h | h
  · rw [z] at h; exact absurd h (Nat.lt_irrefl 0)
  · exact absurd rfl h

/-- The start of an occupying plan with no resend owed, without the congestion window: it starts
at SND.NXT and is a SYN, text within the send window from SND.UNA, a FIN alone, a persist probe
(SND.MAX = SND.UNA) or Limited Transmit (SND.NXT = SND.MAX), or is a path-MTU retry. -/
def PlanStart {B E : Type} (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  c.incarnation.resend = .No → (0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
    (pl.seq = c.incarnation.send.next ∧
      ((((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true ∨
        (0 < pl.text.val ∧
          c.incarnation.send.next.val + pl.text.val ≤ c.incarnation.send.una.val + TcpEffect.openWindow c.incarnation.send) ∨
        (pl.text = 0#u64 ∧ (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true) ∨
        c.incarnation.send.max = c.incarnation.send.una ∨
        c.incarnation.send.next = c.incarnation.send.max)) ∨
    PlanPathRetry c pl

theorem planStart_of_cursor {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c : conn.Conn B E} {pl : output.Plan}
    (cursor : PlanCursor eR eM c pl) : PlanStart c pl := by
  intro noResend occupied
  rcases cursor noResend occupied with ⟨start, kind⟩ | retry
  · refine Or.inl ⟨start, ?_⟩
    rcases kind with syn | ⟨pos, bound⟩ | fin | ⟨_, atUna, _⟩ | limited
    · exact Or.inl syn
    · exact Or.inr (Or.inl ⟨pos, Nat.le_trans bound (Nat.add_le_add_left (Nat.min_le_left _ _) _)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨fin.1, fin.2.1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl atUna)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr limited.1.1)))
  · exact Or.inr retry

theorem planStart_of_quiet {B E : Type} {c : conn.Conn B E} {pl : output.Plan}
    (ht : pl.text = 0#u64) (hf : (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8) :
    PlanStart c pl := by
  intro _ hocc
  rw [ht, hf] at hocc
  have z : (0#u64 : U64).val = 0 := rfl
  rcases hocc with h | h
  · rw [z] at h; exact absurd h (Nat.lt_irrefl 0)
  · exact absurd rfl h

theorem quiet_cursor {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (c : conn.Conn B E) (pl : output.Plan)
    (ht : pl.text = 0#u64) (hf : (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8) :
    PlanCursor eR eM c pl := by
  intro _ hocc
  rw [ht, hf] at hocc
  have z : (0#u64 : U64).val = 0 := rfl
  rcases hocc with h | h
  · rw [z] at h; exact absurd h (Nat.lt_irrefl 0)
  · exact absurd rfl h

end TcpLayerTopTimersBurstSent
