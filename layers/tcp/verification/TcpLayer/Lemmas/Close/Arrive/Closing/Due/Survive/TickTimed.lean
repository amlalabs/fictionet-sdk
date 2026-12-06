import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.Host.GoTailTimeWait
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Effect.Tcp.TickRowForTake

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingHost
open TcpLayerTopCloseArriveClosingGo
open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed step_now)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickRow

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingDueSurvive

section SecondTick

variable {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! # Phase 3 (close): CLOSING and LAST-ACK arrivals whose due tick keeps the row

Discharges `closingDueSurvive` and `lastAckDueSurvive` in
`TcpLayerTopAssemblyDischarges.closeInputs_live`:
1. `rowTick_after_tick`: when the first tick (`Tcp.tick_row_for_take` /
   `output.Conn.tick`) keeps a `CLOSING` or `LAST-ACK` row in its state at the
   arrival clock, the row is `Settled`, and the second tick inside
   `arrive_row_with` (`TcpLayerTopDataGeneralRowWith.rowTick`) is a no-op.
2. `take_general_closing_after_tick`, `close_arrival_due`, `lastAck_fin_acked_due`,
   and `close_arrival_due_full`: after a state-keeping due tick, `take_general`
   runs `arrive_row_with` on the ticked row and writes the resulting row back,
   discharging all arrival arms (`reset`, `nonProc`, `Go`, and `LAST-ACK` ACK of
   our FIN).
3. `closingDue_tickOut` & `closingDue_kept`: discharge `tickOut` and `kept` from
   `timerTickRecordInputs`, `timerTickDeferredReceipt`, and
   `¬ ClosingTickCloses row (effNow s now)`.
4. `closingDueSurvive_live` & `lastAckDueSurvive_live`: direct plug-in
   discharges for `closingDueSurvive` and `lastAckDueSurvive` in
   `TcpLayerTopAssemblyDischarges`.
-/

/-! ## 1. The second tick of a state-keeping CLOSING or LAST-ACK arrival -/

/-- The row `Conn::tick` hands `idle_due` when its wake is reached: the clock
at `now` and `owes` set. -/
abbrev owed (row : conn.Conn B E) (now : U64) : conn.Conn B E :=
  { ({ row with now := now } : conn.Conn B E) with owes := true }

/-- The row facts `TcpLayerTopTimersTickRto.output_tick_spec` reads, as
`TcpLayerTopTimersTickCloseRow.tick_premises` gives them from the slot
invariant. -/
def TickPremises (row : conn.Conn B E) : Prop :=
  (HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val) ∧
  row.send.una.val ≤ row.send.max.val ∧
  row.send.max.val - row.send.una.val ≤ 1073741826 ∧
  row.congestion.mss.val ≤ 65535 ∧
  row.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                     minimum := 1000#u64, maximum := some 60000#u64 } ∧
  (RttProofs.config row.rtt_config).Valid ∧
  (RttProofs.tcp row.rtt).Bounded ∧
  1000 ≤ row.rtt.rto.val ∧ row.rtt.rto.val ≤ 60000 ∧
  (row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
    (row.idle = conn.Idle.Off →
      row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
    (row.idle = conn.Idle.On →
      row.keep_alive_at.val = keepAliveDeadline row ∧
      row.user_timeout_at.val = userTimeoutDeadline row))

/-- What the tick of a CLOSING or LAST-ACK row at `now` leaves when it keeps
the row's state. -/
def Settled (r : conn.Conn B E) (now : U64) : Prop :=
  r.owes = true ∧
  ¬ (r.user_timeout_at.val ≤ now.val ∧ r.user_timeout_at.val < seq.FAR.val) ∧
  ¬ idleUtAtFar r now ∧
  ¬ (r.timers.retransmit.val ≤ now.val ∧ r.timers.retransmit.val < seq.FAR.val) ∧
  ¬ (r.timers.ack.val ≤ now.val ∧ r.timers.ack.val < seq.FAR.val) ∧
  ((r.timers.persist.val ≤ now.val ∧ r.timers.persist.val < seq.FAR.val) →
    ¬ (r.send_buffer.len.val - (r.send.next.val - r.send.una.val) = 0 ∨
       r.send.max ≠ r.send.una ∨ r.state = .SynSent ∨ r.state = .SynReceived)) ∧
  r.timers.wake.val = min r.timers.retransmit.val
    (min r.timers.ack.val (min r.timers.time_wait.val
      (min r.timers.persist.val r.timers.idle.val)))

theorem keepAliveDeadline_close {row : conn.Conn B E}
    (h : row.state = .Closing ∨ row.state = .LastAck) :
    keepAliveDeadline row = seq.FAR.val := by
  unfold keepAliveDeadline
  rcases h with h | h <;> simp [h]

/-- Outside the keep-alive states the keep-alive deadline is `FAR`. -/
theorem keep_alive_far_close {row : conn.Conn B E} (prem : TickPremises row)
    (h : row.state = .Closing ∨ row.state = .LastAck) : row.keep_alive_at = seq.FAR := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, off, on⟩ := prem
  cases hi : row.idle with
  | Off => exact (off hi).1
  | On => exact UScalar.eq_of_val_eq ((on hi).1.trans (keepAliveDeadline_close h))

private theorem ite_pos' {α : Type _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_neg' {α : Type _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

private theorem ite_cases {α : Type _} {c : Prop} {_ : Decidable c} {a b : α} (P : α → Prop)
    (h : P (if c then a else b)) : P a ∨ P b := by
  by_cases hc : c
  · exact Or.inl (ite_pos' (a := a) (b := b) hc ▸ h)
  · exact Or.inr (ite_neg' (a := a) (b := b) hc ▸ h)

private theorem not_reached_of_far {x now : U64} (h : x = seq.FAR) :
    ¬ (x.val ≤ now.val ∧ x.val < seq.FAR.val) := by
  rw [h]; exact fun hh => Nat.lt_irrefl _ hh.2

/-- A retransmission deadline `now + RTO` capped at `FAR`, with RTO at least
one second, is not reached at `now`. -/
private theorem not_reached_backoff {d now : U64} {rto : Nat} (hlo : 1000 ≤ rto)
    (hd : d.val = min (now.val + rto) seq.FAR.val) :
    ¬ (d.val ≤ now.val ∧ d.val < seq.FAR.val) := by
  rintro ⟨h1, h2⟩
  have hf := u64_val_le_far now
  omega

/-- The user-timeout deadline only moves later when the RTO grows and the
fields it reads otherwise stay. -/
private theorem userTimeoutDeadline_mono {r r' : conn.Conn B E}
    (h1 : r'.user_timeout_ms = r.user_timeout_ms) (h2 : r'.state = r.state)
    (h3 : r'.send.una = r.send.una) (h4 : r'.send.iss = r.send.iss)
    (h5 : r'.probe_answered = r.probe_answered) (h6 : r'.send.window = r.send.window)
    (h7 : r'.send.max = r.send.max) (h8 : r'.outstanding_since = r.outstanding_since)
    (h9 : r'.keep_alive_ms = r.keep_alive_ms) (h10 : r'.probes_unanswered = r.probes_unanswered)
    (h11 : r'.last_heard = r.last_heard) (h12 : r'.keep_alive_from = r.keep_alive_from)
    (h13 : r.rtt.rto.val ≤ r'.rtt.rto.val) :
    userTimeoutDeadline r ≤ userTimeoutDeadline r' := by
  unfold userTimeoutDeadline
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  dsimp only
  split_ifs <;> omega

/-- **A settled CLOSING or LAST-ACK row at its own clock is a fixed point of
`Conn::tick`.** -/
theorem tick_settled (row : conn.Conn B E) (now : U64) (prem : TickPremises row)
    (state : row.state = .Closing ∨ row.state = .LastAck) (hnow : row.now = now)
    (settled : Settled row now) :
    output.Conn.tick bR bM eR eM row now = ok row := by
  have hka := keep_alive_far_close prem state
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := prem
  obtain ⟨sOwes, sUt, sFar, sRet, sAck, sPer, sWake⟩ := settled
  have spec := TcpLayerTopTimersTickRto.output_tick_spec bR bM eR eM row now p1 p2 p3 p4 p5 p6 p7
    p8 p9 p10
  dsimp only at spec
  have hn' : (if row.now.val < now.val then now else row.now) = row.now := by
    subst hnow; simp
  rw [hn'] at spec
  obtain ⟨row', htick, hearly, -, hdue⟩ := spec
  rw [htick]
  have hnotw : ¬ (row.incarnation.state = conn.State.TimeWait ∧
      ((row.incarnation.timers.time_wait.val ≤ now.val ∧
        row.incarnation.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true))) := by
    rintro ⟨h, -⟩
    rcases state with s | s <;> (change row.incarnation.state = _ at s; rw [s] at h; cases h)
  by_cases hw : row.incarnation.timers.wake.val ≤ now.val ∧
      row.incarnation.timers.wake.val < seq.FAR.val
  · obtain ⟨closed, rowI, hidle, hc, hnc⟩ := hdue ⟨hw, hnotw⟩
    have hX : owed row row.now = row := by
      obtain ⟨⟩ := row
      cases sOwes
      rfl
    have hidle2 : alive.Conn.idle_due bR bM eR eM row now = ok (closed, rowI) := by
      rw [← hX]; exact hidle
    obtain ⟨closed', rowI', hidle', hct, hcf⟩ := idle_due_spec bR bM eR eM row now p1 p10
    obtain ⟨e1, e2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hidle'.symm.trans hidle2))
    subst closed' rowI'
    cases closed with
    | true =>
      exfalso
      rcases (hct rfl).1 with ⟨-, hle, hlt, -⟩ | hfar
      · exact sUt ⟨hle, hlt⟩
      · exact sFar hfar
    | false =>
      obtain ⟨-, hshape⟩ := hcf rfl
      have hI : rowI = row := by
        rcases hshape with ⟨-, rfl⟩ | ⟨r1, ⟨ka, ut, it, wt⟩, rfl, rearmed⟩
        · rfl
        · have hr1' : r1 = row := by
            rcases rearmed.row_change with h | ⟨hle, hlt, -⟩
            · exact h
            · exact absurd ⟨hle, hlt⟩ (not_reached_of_far hka)
          subst hr1'
          have eka : ka = r1.incarnation.keep_alive_at :=
            UScalar.eq_of_val_eq (rearmed.keep_alive_val.trans (p10.2.2 rearmed.idle_on).1.symm)
          have eut : ut = r1.incarnation.user_timeout_at :=
            UScalar.eq_of_val_eq (rearmed.user_timeout_val.trans (p10.2.2 rearmed.idle_on).2.symm)
          subst eka eut
          have eit : it = r1.incarnation.timers.idle :=
            UScalar.eq_of_val_eq (rearmed.idle_val.trans p10.1.symm)
          subst eit
          have ewt : wt = r1.incarnation.timers.wake := UScalar.eq_of_val_eq (rearmed.wake_val.trans sWake.symm)
          subst ewt
          rfl
      rw [hI] at hnc
      obtain ⟨row2, hrow2, a', at', pt', wt', hack, hper, hwt, hrow'⟩ := hnc rfl
      rw [ite_neg' sRet] at hrow2
      subst row2
      rw [ite_neg' sAck] at hack
      obtain ⟨ha, hat⟩ := hack
      subst a' at'
      rw [ite_neg' (fun h => sPer h.1 h.2)] at hper
      subst pt'
      have ewt : wt' = row.incarnation.timers.wake := UScalar.eq_of_val_eq (hwt.trans sWake.symm)
      subst wt'
      rw [hrow']
  · exact congrArg ok (hearly ⟨hw, hnotw⟩)

#print axioms tick_settled

/-- The row `WaitingBackoff` re-arms: the retransmission deadline and the
backed-off estimator. -/
abbrev backed (marked : conn.Conn B E) (deadline : U64) (rtt : fictionet_core.rtt.Tcp) :
    conn.Conn B E :=
  { marked with incarnation.timers.retransmit := deadline, incarnation.rtt := rtt }

private theorem arm_idle_ut (r r2 : conn.Conn B E)
    (h : alive.Conn.arm_idle bR bM eR eM r = ok r2)
    (hiss : HasFourTuple r.incarnation.state → r.incarnation.send.iss.val ≤ r.incarnation.send.una.val) :
    r2.user_timeout_at.val = userTimeoutDeadline r := by
  obtain ⟨ka, ut, it, wt, h', -, hut, -⟩ := arm_idle_spec bR bM eR eM r hiss
  rw [h] at h'
  rw [TcpLayerArrive.ok_inj h']
  exact hut

/-- The backoff of a timeout with nothing in flight
(`TcpLayerTopTimersTickRto.WaitingBackoff`) on a row `marked` that agrees with
`X` on the fields read here. -/
private theorem waiting_settles (marked X row2 : conn.Conn B E) (now : U64)
    (hwait : TcpLayerTopTimersTickRto.WaitingBackoff bR bM eR eM marked row2 now)
    (e1 : marked.owes = X.owes) (e2 : marked.now = X.now)
    (e3 : marked.user_timeout_at = X.user_timeout_at) (e4 : marked.idle = X.idle)
    (e5 : marked.state = X.state) (e6 : marked.send = X.send) (e7 : marked.settings = X.settings)
    (e8 : marked.probe_answered = X.probe_answered)
    (e9 : marked.outstanding_since = X.outstanding_since)
    (e10 : marked.probes_unanswered = X.probes_unanswered)
    (e11 : marked.last_heard = X.last_heard) (e12 : marked.keep_alive_from = X.keep_alive_from)
    (e13 : marked.rtt.rto = X.rtt.rto)
    (p1 : HasFourTuple X.state → X.send.iss.val ≤ X.send.una.val)
    (p9 : X.rtt.rto.val ≤ 60000)
    (p10 : X.idle = conn.Idle.On → X.user_timeout_at.val = userTimeoutDeadline X) :
    row2.owes = X.owes ∧ row2.now = X.now ∧
    ¬ (row2.timers.retransmit.val ≤ now.val ∧ row2.timers.retransmit.val < seq.FAR.val) ∧
    (¬ (X.user_timeout_at.val ≤ now.val ∧ X.user_timeout_at.val < seq.FAR.val) →
      ¬ (row2.user_timeout_at.val ≤ now.val ∧ row2.user_timeout_at.val < seq.FAR.val)) ∧
    (idleUtAtFar row2 now → idleUtAtFar X now) := by
  obtain ⟨rtt, deadline, -, hrto, hlo, -, -, hdl, hidle⟩ := hwait
  have hfar : idleUtAtFar (backed marked deadline rtt) now → idleUtAtFar X now := by
    intro h
    unfold idleUtAtFar at h ⊢
    change now = seq.FAR ∧ marked.settings.user_timeout_ms.val < seq.FAR.val ∧
      HasFourTuple marked.incarnation.state ∧ marked.incarnation.state ≠ conn.State.TimeWait ∧
      ¬ (marked.incarnation.send.window = 0#u64 ∧ marked.incarnation.probe_answered = conn.Answered.Yes ∧
        marked.incarnation.send.iss.val < marked.incarnation.send.una.val) ∧
      marked.incarnation.send.una.val < marked.incarnation.send.max.val ∧
      marked.settings.user_timeout_ms.val ≤ now.val - marked.incarnation.outstanding_since.val at h
    have e5' : marked.incarnation.state = X.incarnation.state := e5
    have e6' : marked.incarnation.send = X.incarnation.send := e6
    have e8' : marked.incarnation.probe_answered = X.incarnation.probe_answered := e8
    have e9' : marked.incarnation.outstanding_since = X.incarnation.outstanding_since := e9
    rw [e5', e6', e7, e8', e9'] at h
    exact h
  rcases hidle with ⟨-, rfl⟩ | ⟨hon, ko, _, _, ka, ut, idl, wk, -, -, harm, hrow⟩
  · refine ⟨e1, e2, not_reached_backoff hlo hdl, ?_, hfar⟩
    intro h; rw [← e3] at h; exact h
  · have hiss : HasFourTuple (backed marked deadline rtt).incarnation.state →
        (backed marked deadline rtt).incarnation.send.iss.val ≤
        (backed marked deadline rtt).incarnation.send.una.val := by
      intro h
      have e5' : marked.incarnation.state = X.incarnation.state := e5
      have e6' : marked.incarnation.send = X.incarnation.send := e6
      change HasFourTuple marked.incarnation.state at h
      change marked.incarnation.send.iss.val ≤ marked.incarnation.send.una.val
      rw [e5'] at h; rw [e6']; exact p1 h
    have hutv := arm_idle_ut bR bM eR eM _ _ harm hiss
    have hmono : userTimeoutDeadline X ≤ userTimeoutDeadline
        (backed marked deadline rtt) := by
      apply userTimeoutDeadline_mono
      · exact congrArg (·.user_timeout_ms) e7
      · exact e5
      · exact congrArg (·.una) e6
      · exact congrArg (·.iss) e6
      · exact e8
      · exact congrArg (·.window) e6
      · exact congrArg (·.max) e6
      · exact e9
      · exact congrArg (·.keep_alive_ms) e7
      · exact e10
      · exact e11
      · exact e12
      · change X.rtt.rto.val ≤ rtt.rto.val
        rw [hrto, show marked.rtt.rto.val = X.rtt.rto.val from congrArg (·.val) e13]
        omega
    have hXon : X.idle = conn.Idle.On := e4 ▸ hon
    subst hrow
    refine ⟨e1, e2, not_reached_backoff hlo hdl, ?_, hfar⟩
    intro hX hh
    apply hX
    have hXv := p10 hXon
    have hutv' : ut.val = userTimeoutDeadline
        (backed marked deadline rtt) := hutv
    change ut.val ≤ now.val ∧ ut.val < seq.FAR.val at hh
    omega

/-- **A retransmission timeout that keeps a CLOSING or LAST-ACK row's state**
keeps `owes` and the clock, does not bring the user timeout due, and leaves the
retransmission timer past `now`. -/
theorem rto_settles (X row2 : conn.Conn B E) (now : U64) (prem : TickPremises X)
    (state : X.state = .Closing ∨ X.state = .LastAck)
    (hrun : output.Conn.retransmit_timeout bR bM eR eM X now = ok row2)
    (kept : row2.state = X.state) :
    row2.owes = X.owes ∧ row2.now = X.now ∧
    ¬ (row2.timers.retransmit.val ≤ now.val ∧ row2.timers.retransmit.val < seq.FAR.val) ∧
    (¬ (X.user_timeout_at.val ≤ now.val ∧ X.user_timeout_at.val < seq.FAR.val) →
      ¬ (row2.user_timeout_at.val ≤ now.val ∧ row2.user_timeout_at.val < seq.FAR.val)) ∧
    (idleUtAtFar row2 now → idleUtAtFar X now) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := prem
  have spec := TcpLayerTopTimersTickRto.retransmit_timeout_spec bR bM eR eM X now p2 p3 p4 p5 p6
    p7 p8 p9
  dsimp only at spec
  obtain ⟨row', hrun', hhit, hmiss⟩ := spec
  rw [hrun] at hrun'
  obtain rfl := TcpLayerArrive.ok_inj hrun'
  have hns : X.incarnation.state ≠ conn.State.SynReceived := by
    rcases state with s | s <;> (change X.incarnation.state = _ at s; rw [s]; intro h; cases h)
  have hcl : X.incarnation.state ≠ conn.State.Closed := by
    rcases state with s | s <;> (change X.incarnation.state = _ at s; rw [s]; intro h; cases h)
  rcases Or.imp hhit hmiss (Classical.em _) with hit | miss
  · exfalso
    obtain ⟨-, -, hclose⟩ := hit
    obtain ⟨rs, -, hrow⟩ := hclose (fun h => hns h.1)
    have k : row2.incarnation.state = X.incarnation.state := kept
    rw [hrow] at k
    exact hcl k.symm
  · have p10' : X.idle = conn.Idle.On → X.user_timeout_at.val = userTimeoutDeadline X :=
      fun h => (p10.2.2 h).2
    rcases miss with ⟨-, hwait⟩ | ⟨-, c', cb', rtt', mask, cwr, red, pls, ple, next', resend',
        retrans', -, -, -, -, hlo, -, -, -, hret, -, -, -, -, hrow, -⟩
    · rcases ite_cases (fun m => TcpLayerTopTimersTickRto.WaitingBackoff bR bM eR eM m row2 now) hwait
        with hw | hw <;>
        exact waiting_settles bR bM eR eM _ X row2 now hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl p1 p9 p10'
    · rcases ite_cases (fun R : conn.Conn B E => row2 = ({ R with
            incarnation.cold_mask := mask,
            incarnation.resend := resend',
            incarnation.timers := { R.timers with persist := seq.FAR, retransmit := retrans' },
            incarnation.send := { R.send with next := next' },
            incarnation.congestion := c',
            incarnation.rtt := rtt',
            incarnation.karn := { R.karn with active := false },
            incarnation.ecn := { R.ecn with cwr_owed := cwr, reduced_until := red, timer_hold := false },
            incarnation.send_cold := { R.send_cold with
              prev_loss_start := pls, prev_loss_end := ple,
              sack_resent := 0#u64, ep_seg_budget := 0#u64,
              ep_seg_sent := 0#u64 },
            sacked := { R.sacked with len := 0#usize, dropped := 0#u64 },
            incarnation.cc := { R.cc with cubic := cb' } } : conn.Conn B E)) hrow with hr | hr <;>
        (clear hrow; subst row2; exact ⟨rfl, rfl, not_reached_backoff hlo hret, fun h => h, fun h => h⟩)

#print axioms rto_settles

/-- **The due tick of a CLOSING or LAST-ACK row that keeps its state leaves it
settled at `now`.** -/
theorem tick_settles (row row1 : conn.Conn B E) (now : U64) (prem : TickPremises row)
    (state : row.state = .Closing ∨ row.state = .LastAck) (hle : row.now.val ≤ now.val)
    (hwake : row.timers.wake.val = min row.timers.retransmit.val
      (min row.timers.ack.val (min row.timers.time_wait.val
        (min row.timers.persist.val row.timers.idle.val))))
    (due : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (htick : output.Conn.tick bR bM eR eM row now = ok row1)
    (kept : row1.state = row.state) :
    row1.now = now ∧ Settled row1 now := by
  have hka := keep_alive_far_close prem state
  have premX := prem
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := prem
  have spec := TcpLayerTopTimersTickRto.output_tick_spec bR bM eR eM row now p1 p2 p3 p4 p5 p6 p7
    p8 p9 p10
  dsimp only at spec
  have hn' : (if row.now.val < now.val then now else row.now) = now := by
    split
    · rfl
    · rename_i hn; exact UScalar.eq_of_val_eq (by omega)
  rw [hn'] at spec
  obtain ⟨row', htick', -, -, hdue⟩ := spec
  obtain rfl := TcpLayerArrive.ok_inj (htick.symm.trans htick')
  have hnotw : ¬ (row.incarnation.state = conn.State.TimeWait ∧
      ((row.incarnation.timers.time_wait.val ≤ now.val ∧
        row.incarnation.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true))) := by
    rintro ⟨h, -⟩
    rcases state with s | s <;> (change row.incarnation.state = _ at s; rw [s] at h; cases h)
  have hcl : row.incarnation.state ≠ conn.State.Closed := by
    rcases state with s | s <;> (change row.incarnation.state = _ at s; rw [s]; intro h; cases h)
  obtain ⟨closed, rowI, hidle, hc, hnc⟩ := hdue ⟨due, hnotw⟩
  obtain ⟨closed', rowI', hidle', hct, hcf⟩ := idle_due_spec bR bM eR eM (owed row now) now p1 p10
  obtain ⟨e1, e2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hidle'.symm.trans hidle))
  subst closed' rowI'
  cases closed with
  | true =>
    exfalso
    obtain ⟨rs, -, hrow⟩ := (hct rfl).2
    have k : row1.incarnation.state = row.incarnation.state := kept
    rw [hc rfl, hrow] at k
    exact hcl k.symm
  | false =>
    obtain ⟨⟨hut0, hfar0⟩, hshape⟩ := hcf rfl
    have hI : rowI = owed row now := by
      rcases hshape with ⟨-, rfl⟩ | ⟨r1, ⟨ka, ut, it, wt⟩, rfl, rearmed⟩
      · rfl
      · have hr1' : r1 = owed row now := by
          rcases rearmed.row_change with h | ⟨hle', hlt, -⟩
          · exact h
          · exact absurd ⟨hle', hlt⟩ (not_reached_of_far hka)
        subst hr1'
        have eka : ka = row.incarnation.keep_alive_at :=
          UScalar.eq_of_val_eq (rearmed.keep_alive_val.trans (p10.2.2 rearmed.idle_on).1.symm)
        have eut : ut = row.incarnation.user_timeout_at :=
          UScalar.eq_of_val_eq (rearmed.user_timeout_val.trans (p10.2.2 rearmed.idle_on).2.symm)
        subst eka eut
        have eit : it = row.incarnation.timers.idle :=
          UScalar.eq_of_val_eq (rearmed.idle_val.trans p10.1.symm)
        subst eit
        have ewt : wt = row.incarnation.timers.wake := UScalar.eq_of_val_eq (rearmed.wake_val.trans hwake.symm)
        subst ewt
        rfl
    subst hI
    obtain ⟨row2, hrow2, a', at', pt', wt', hack, hper, hwt, hrow1⟩ := hnc rfl
    have kept2 : row2.incarnation.state = row.incarnation.state := by
      have k : row1.incarnation.state = row.incarnation.state := kept
      rw [hrow1] at k; exact k
    have h2 : row2.owes = true ∧ row2.now = now ∧
        ¬ (row2.timers.retransmit.val ≤ now.val ∧ row2.timers.retransmit.val < seq.FAR.val) ∧
        ¬ (row2.user_timeout_at.val ≤ now.val ∧ row2.user_timeout_at.val < seq.FAR.val) ∧
        ¬ idleUtAtFar row2 now := by
      split at hrow2
      · split at hrow2
        · cases hfh : row.incarnation.retrans.first_handoff with
          | None =>
            have h3 := (TcpLayerTopTimersTickRto.tickEcnRelease_no_handoff bR bM eR eM (owed row now)
              now hfh).symm.trans hrow2
            obtain ⟨mask, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM
              ({ owed row now with
                incarnation.timers.retransmit := seq.FAR,
                incarnation.ecn := TcpLayerTier1.releasedEcn (owed row now) } : conn.Conn B E)
            obtain rfl := TcpLayerArrive.ok_inj (hm.symm.trans h3)
            exact ⟨rfl, rfl, not_reached_of_far rfl, hut0, hfar0⟩
          | Deferred =>
            obtain ⟨mask, deadline, -, hrun⟩ :=
              TcpLayerTopTimersTickRto.tickEcnRelease_deferred bR bM eR eM (owed row now) now hfh
            have h3 := hrun.symm.trans hrow2
            split at h3
            · obtain ⟨o, n, r, u, f⟩ := rto_settles bR bM eR eM
                ({ owed row now with
                  incarnation.ecn := TcpLayerTopTimersTickRto.deferredReleaseEcn (owed row now) deadline now,
                  incarnation.timers.retransmit := deadline,
                  incarnation.cold_mask := mask } : conn.Conn B E) row2 now premX state h3 kept2
              exact ⟨o, n, r, u hut0, fun h => hfar0 (f h)⟩
            · obtain rfl := TcpLayerArrive.ok_inj h3
              rename_i hnr
              exact ⟨rfl, rfl, hnr, hut0, hfar0⟩
        · obtain ⟨o, n, r, u, f⟩ := rto_settles bR bM eR eM (owed row now) row2 now premX state
            hrow2 kept2
          exact ⟨o, n, r, u hut0, fun h => hfar0 (f h)⟩
      · subst hrow2
        rename_i hnr
        exact ⟨rfl, rfl, hnr, hut0, hfar0⟩
    obtain ⟨o2, n2, r2, u2, f2⟩ := h2
    subst hrow1
    refine ⟨n2, o2, u2, f2, r2, ?_, ?_, hwt⟩
    · split at hack
      · obtain ⟨-, rfl⟩ := hack
        exact not_reached_of_far rfl
      · obtain ⟨-, rfl⟩ := hack
        rename_i hnr
        exact hnr
    · split at hper
      · subst hper
        intro h
        exact absurd h (not_reached_of_far rfl)
      · subst hper
        rename_i hnr
        intro hr hcond
        exact hnr ⟨hr, hcond⟩

#print axioms tick_settles

/-- **The tick `arrive_row_with` runs on a CLOSING or LAST-ACK row the take
has just ticked is a no-op.** The take's tick `row1` of `row` at `now`
(wake reached) keeps the state; then `rowTick row1 now` returns `row1`, and
`row1` is at `now`. `prem1` are the slot facts of `row1` after the tick. -/
theorem rowTick_after_tick (row row1 : conn.Conn B E) (now : U64) (prem : TickPremises row)
    (prem1 : TickPremises row1)
    (state : row.state = .Closing ∨ row.state = .LastAck) (hle : row.now.val ≤ now.val)
    (hwake : row.timers.wake.val = min row.timers.retransmit.val
      (min row.timers.ack.val (min row.timers.time_wait.val
        (min row.timers.persist.val row.timers.idle.val))))
    (due : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (htick : output.Conn.tick bR bM eR eM row now = ok row1)
    (kept : row1.state = row.state) :
    row1.now = now ∧ TcpLayerTopDataGeneralRowWith.rowTick bR bM eR eM row1 now = ok row1 := by
  obtain ⟨hn, hs⟩ := tick_settles bR bM eR eM row row1 now prem state hle hwake due htick kept
  refine ⟨hn, ?_⟩
  have state1 : row1.state = .Closing ∨ row1.state = .LastAck := kept ▸ state
  have hng : ¬ (now > row1.now) := by rw [hn]; exact Nat.lt_irrefl _
  unfold TcpLayerTopDataGeneralRowWith.rowTick
  simp only [hng, ↓reduceIte]
  split
  · exact tick_settled bR bM eR eM row1 now prem1 state1 hn hs
  · rfl

#print axioms rowTick_after_tick

end SecondTick

/-! ## 2. The arrival arms after a due tick that keeps the row -/

/-- The row tick is a function of the row and the clock. -/
theorem tickRun_det {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row r1 r2 : conn.Conn B E} {now : U64}
    (h1 : TickRun bR bM eR eM row now r1) (h2 : TickRun bR bM eR eM row now r2) : r1 = r2 := by
  unfold TickRun at h1 h2
  by_cases hc : (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ row.incarnation.tw_at_far = true)
  · simp only [hc, ↓reduceIte] at h1 h2
    exact TcpLayerArrive.ok_inj (h1.symm.trans h2)
  · simp only [hc, ↓reduceIte] at h1 h2
    exact h1.trans h2.symm

#print axioms tickRun_det

variable {M Bf Rn Rw Ow : Type}

private theorem slot_row_eq
    {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

private theorem matched_conn_ends_eq {B E : Type} {r1 r2 : conn.Conn B E}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (h1 : TcpLayerTopHandshakeSpecs.MatchesPeerConn r1 net sp dp)
    (h2 : TcpLayerTopHandshakeSpecs.MatchesPeerConn r2 net sp dp) :
    r1.ends = r2.ends := by
  have toEnds : ∀ r : conn.Conn B E,
      TcpLayerTopHandshakeSpecs.MatchesPeerConn r net sp dp →
      ends_of net sp dp = ok r.ends := by
    intro r hm
    obtain ⟨_, hlp, hrp, hnet⟩ := hm
    apply TcpLayerTopCloseArriveCommon.ends_of_eq_row_ends _ hrp.symm hlp.symm
    cases rn : r.ends.network <;> cases net <;> simp only [rn, NetMatches] at hnet ⊢
    all_goals exact ⟨hnet.2.symm, hnet.1.symm⟩
  exact Result.ok_injective ((toEnds r1 h1).symm.trans (toEnds r2 h2))

/-- If a tick leaves slot `slot` in a 4-tuple state with the same `ends`,
`find_for` on `after` still selects `slot`. -/
theorem find_for_after_same_ends
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)} {l' : List (CallsEv Msg)}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (rowsAfter : RowsInv mem laws config key after cs' l')
    (oldSlot : SlotSome mem s slot row) (oldFour : HasFourTuple row.state)
    (newSlot : SlotSome mem after slot current) (newFour : HasFourTuple current.state)
    (sameEnds : current.ends = row.ends)
    (before : Tcp.find_for mem s net sp dp = ok (some slot)) :
    Tcp.find_for mem after net sp dp = ok (some slot) := by
  have oldSlot' := oldSlot
  obtain ⟨count, countRead, _, _⟩ := oldSlot'
  obtain ⟨res0, hres0, hsome0, _⟩ :=
    TcpLayerTopHandshakeSpecs.find_for_spec laws.rows s count countRead net sp dp
  rw [before] at hres0
  obtain rfl := (Result.ok_injective hres0).symm
  obtain ⟨r0, hs0, hm0⟩ := hsome0 slot rfl
  obtain rfl := (slot_row_eq hs0 oldSlot).symm
  have hmc0 : TcpLayerTopHandshakeSpecs.MatchesPeerConn row net sp dp := by
    rcases hm0 with hc | hl
    · exact hc
    · rw [hl.1.1] at oldFour; exact False.elim oldFour
  have hmc1 : TcpLayerTopHandshakeSpecs.MatchesPeerConn current net sp dp :=
    ⟨newFour, by rw [sameEnds]; exact hmc0.2.1, by rw [sameEnds]; exact hmc0.2.2.1,
      by rw [sameEnds]; exact hmc0.2.2.2⟩
  have newSlot' := newSlot
  obtain ⟨count', countRead', _, _⟩ := newSlot'
  obtain ⟨res1, hres1, hsome1, hnone1⟩ :=
    TcpLayerTopHandshakeSpecs.find_for_spec laws.rows after count' countRead' net sp dp
  cases res1 with
  | none =>
    exact False.elim ((hnone1 rfl slot current newSlot).1 hmc1)
  | some j =>
    by_cases hji : j = slot
    · subst hji; exact hres1
    · exfalso
      obtain ⟨rj, hsj, hmj⟩ := hsome1 j rfl
      rcases hmj with hcj | hlj
      · exact rowsAfter.unique_tcb j slot rj current hji hsj newSlot hcj.1 newFour
          (matched_conn_ends_eq hcj hmc1)
      · exact hlj.2 slot current newSlot hmc1

#print axioms find_for_after_same_ends

/-- **The take writes the arrival's row back after any tick that keeps the
row.** -/
theorem take_general_closing_after_tick
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now now1 : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {s2 : Tcp M Bf Rn Rw Ow} {row0 final : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (htick : Tcp.tick_row_for_take mem { s with clock := now1 } i now1 = ok (false, s2))
    (hslot2 : SlotSome mem s2 i row0)
    (hst : row0.state = .Closing ∨ row0.state = .LastAck)
    (harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 s2.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce now1 =
        ok (arrive.Reply.None, final))
    (hfinal : final.state = .Closed ∨ (final.state ≠ .Closed ∧ final.state ≠ .Listen)) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s2 with
          rows := rows_final
          reports_owed := final.reports.pending || s2.reports_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some final) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j) := by
  obtain ⟨n2, -, -, hrow2⟩ := hslot2
  obtain ⟨o2, back2, erow2, emut2⟩ := laws.rows.1 s2.rows i
  rw [hrow2] at erow2
  obtain rfl := TcpLayerArrive.ok_inj erow2
  obtain ⟨ecount2, eread2⟩ := laws.rows.2.1 s2.rows i row0 back2 emut2 final
  have hreset := TcpLayerTopCloseArriveSpec.row_would_owe_reset_phase3_spec mem s2 i row0 sg
    hrow2 (Or.inl (close_state_closing hst))
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have hout : TcpLayerTopHandshakeTakeRow.TakeOut mem laws s net bytes sy ce now now1 decoded sg i
      s2 row0 back2 ends false present ecr := by
    rcases hst with hcl0 | hla0
    · exact take_general_closing_spec mem laws s net bytes sy ce now now1
        decoded sg i s2 row0 back2 ends false present ecr hclk hdec hseg hign hmarks hfind
        htick emut2 hcl0 hends (fun _ => hreset)
    · exact TcpLayerTopHandshakeTakeRow.take_general_lastAck_spec mem laws s net bytes sy ce now
        now1 decoded sg i s2 row0 back2 ends false present ecr hclk hdec hseg hign hmarks hfind
        htick emut2 hla0 hends (fun _ => hreset)
  have htake : Tcp.take_general mem s net bytes sy ce now =
      ok (.Row i, { s2 with rows := back2 (some final),
                            reports_owed := final.reports.pending || s2.reports_owed }) := by
    rcases hfinal with hcl | ⟨hncl, hnli⟩
    · have hmarksF : ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst final 0#u8 none :=
        ⟨fun _ => ⟨rfl, rfl⟩, fun hn => False.elim (hn.1 hcl)⟩
      exact (hout.2 (by rintro ⟨_, h⟩; cases h) .None final 0#u8 none harr hmarksF).1 rfl
    · obtain ⟨tos, htos⟩ := TcpLayerTopDataTake.conn_tx_tos_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        final 0#u64 0#u64 arrive.RST
      have hmarksF : ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst final tos final.hop_limit :=
        ⟨fun hc => (by rcases hc with hc | hc; exact absurd hc hncl; exact absurd hc hnli),
          fun _ => ⟨htos, rfl⟩⟩
      exact (hout.2 (by rintro ⟨_, h⟩; cases h) .None final tos final.hop_limit harr hmarksF).1 rfl
  refine ⟨back2 (some final), htake, ecount2, ?_, ?_⟩
  · rw [eread2]; simp
  · intro j hj
    rw [eread2]; simp only [hj, ↓reduceIte]

#print axioms take_general_closing_after_tick

/-- What the Phase 4 tick of a row gives the arrival that follows it: the
log grows by the tick's own events `es` at `now`, `TcpTopRel` holds of the
host after the tick, and the tick is on time (`OnTime`), which `TickRowOut`
does not say. -/
def TickTimed (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) (s' : Tcp M Bf Rn Rw Ow) : Prop :=
  ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
    (tcpHostForm config.receive_bytes key).At now.val es ∧
    (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
    OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val

end TcpLayerTopCloseArriveClosingDueSurvive
