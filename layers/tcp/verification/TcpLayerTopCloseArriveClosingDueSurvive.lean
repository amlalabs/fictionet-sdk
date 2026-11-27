import TcpLayerTopCloseArriveClosingArms
import TcpLayerTopCloseArriveClosingDue
import TcpLayerTopCloseArriveClosingGoStep
import TcpLayerTopTimersTickRto
import TcpLayerTopTimersTickCloseRow
import TcpLayerTopTimersTickCloseR2
import TcpLayerTopTimersTickRtoOk
import TcpLayerTopDataGeneralRowWith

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
open TcpLayerTopDataGeneralDefs
open TcpLayerTopCloseArriveClosingArms
open TcpLayerTopTimersTickTake TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRow

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingDueSurvive

/-! ## 1. The second tick of a state-keeping CLOSING or LAST-ACK arrival -/

section SecondTick

variable {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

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
       r.send.next ≠ r.send.una ∨ r.state = .SynSent ∨ r.state = .SynReceived)) ∧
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
        rcases hshape with ⟨-, rfl⟩ | ⟨hon, r1, ka, ut, it, wt, hr1, rfl, hkaV, hutV, hitV, hwtV⟩
        · rfl
        · have hr1' : r1 = row := by
            rcases hr1 with h | ⟨hle, hlt, -⟩
            · exact h
            · exact absurd ⟨hle, hlt⟩ (not_reached_of_far hka)
          subst hr1'
          have eka : ka = r1.incarnation.keep_alive_at :=
            UScalar.eq_of_val_eq (hkaV.trans (p10.2.2 hon).1.symm)
          have eut : ut = r1.incarnation.user_timeout_at :=
            UScalar.eq_of_val_eq (hutV.trans (p10.2.2 hon).2.symm)
          subst eka eut
          have eit : it = r1.incarnation.timers.idle :=
            UScalar.eq_of_val_eq (hitV.trans p10.1.symm)
          subst eit
          have ewt : wt = r1.incarnation.timers.wake := UScalar.eq_of_val_eq (hwtV.trans sWake.symm)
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
  rcases hidle with ⟨-, rfl⟩ | ⟨hon, ka, ut, idl, wk, harm, hrow⟩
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
    rcases miss with ⟨-, hwait⟩ | ⟨-, c', cb', rtt', mask, cwr, red, pls, ple, next', persist',
        retrans', -, -, -, hlo, -, -, -, hret, -, -, -, -, hrow, -⟩
    · rcases ite_cases (fun m => TcpLayerTopTimersTickRto.WaitingBackoff bR bM eR eM m row2 now) hwait
        with hw | hw <;>
        exact waiting_settles bR bM eR eM _ X row2 now hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl p1 p9 p10'
    · rcases ite_cases (fun R : conn.Conn B E => row2 = ({ R with
            incarnation.cold_mask := mask,
            incarnation.resend := conn.Resend.No,
            incarnation.timers := { R.timers with persist := persist', retransmit := retrans' },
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
      rcases hshape with ⟨-, rfl⟩ | ⟨hon, r1, ka, ut, it, wt, hr1, rfl, hkaV, hutV, hitV, hwtV⟩
      · rfl
      · have hr1' : r1 = owed row now := by
          rcases hr1 with h | ⟨hle', hlt, -⟩
          · exact h
          · exact absurd ⟨hle', hlt⟩ (not_reached_of_far hka)
        subst hr1'
        have eka : ka = row.incarnation.keep_alive_at :=
          UScalar.eq_of_val_eq (hkaV.trans (p10.2.2 hon).1.symm)
        have eut : ut = row.incarnation.user_timeout_at :=
          UScalar.eq_of_val_eq (hutV.trans (p10.2.2 hon).2.symm)
        subst eka eut
        have eit : it = row.incarnation.timers.idle :=
          UScalar.eq_of_val_eq (hitV.trans p10.1.symm)
        subst eit
        have ewt : wt = row.incarnation.timers.wake := UScalar.eq_of_val_eq (hwtV.trans hwake.symm)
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
                incarnation.ecn.timer_hold := false } : conn.Conn B E)
            obtain rfl := TcpLayerArrive.ok_inj (hm.symm.trans h3)
            exact ⟨rfl, rfl, not_reached_of_far rfl, hut0, hfar0⟩
          | Deferred =>
            obtain ⟨mask, deadline, -, hrun⟩ :=
              TcpLayerTopTimersTickRto.tickEcnRelease_deferred bR bM eR eM (owed row now) now hfh
            have h3 := hrun.symm.trans hrow2
            split at h3
            · obtain ⟨o, n, r, u, f⟩ := rto_settles bR bM eR eM
                ({ owed row now with
                  incarnation.ecn.timer_hold := false,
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

private theorem slot_row_eq {M Bf Rn Rw Ow : Type}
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
theorem find_for_after_same_ends {M Bf Rn Rw Ow : Type}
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
theorem take_general_closing_after_tick {M Bf Rn Rw Ow : Type}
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
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some final) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j) := by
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
def TickTimed {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) (s' : Tcp M Bf Rn Rw Ow) : Prop :=
  ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
    (tcpHostForm config.receive_bytes key).At now.val es ∧
    (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
    OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val

/-- **A CLOSING or LAST-ACK arrival whose due tick keeps the row**
(RFC 9293 §3.10.7.4): `close_arrival_quiet` on the row the take's tick
leaves. -/
theorem close_arrival_due {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (due : row.timers.wake.val ≤ (arrivalClock s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (tickOut : ∀ (s1 : Tcp M Bf Rn Rw Ow) (L : List (CallsEv Msg)) (closed : Bool)
      (s' : Tcp M Bf Rn Rw Ow),
      TcpTopRel mem laws config key s1 L h → SlotSome mem s1 i row → s1.clock = arrivalClock s now →
      Tcp.tick_row_for_take mem s1 i (arrivalClock s now) = ok (closed, s') →
      TickRowOut mem laws config key s1 L h i row (arrivalClock s now) closed s' ∧
      TickTimed mem laws config key L h (arrivalClock s now) s')
    (kept : ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      row1.state = row.state)
    (go : CloseGoStep)
    (offers : row.state = .Closing → ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      row1.send.una = row1.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row1 inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers row1 inc.agreed inc.proto)
    (challenge : ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row1 inc →
      row1.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row1.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row1.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row1.incarnation.challenge.window_ms.val)
    (finAcked : row.state = .LastAck → ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      (∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
        TcpLayerTopCloseArriveClosingLastAck.FinAckedRun mem row1 decoded sg bytes (dgCeBit dg)
          row1.now) →
      ArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b := by
  have hphase3 : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (close_state_closing state)⟩
  refine TcpLayerTopCloseArrivalRoute.arrive_close_transport now b rel hphase3 fun unicast => ?_
  let now1 : U64 := arrivalClock s now
  let t : Nat := (tcpHostForm config.receive_bytes key).clock l now
  have hnow1_eq : now1.val = max now.val s.clock.val := by
    dsimp only [now1, arrivalClock]
    by_cases hgt : now > s.clock
    · have : s.clock.val < now.val := hgt; simp only [hgt, ↓reduceIte]; omega
    · have : ¬ (s.clock.val < now.val) := hgt; simp only [hgt, ↓reduceIte]; omega
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_t : now1.val = t := by
    show now1.val = (tcpHostForm config.receive_bytes key).clock l now
    unfold Machines.Rfc.clock; rw [← rel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
    hign, hfind, hslot, hfin_eq⟩ := selected.target
  obtain ⟨_, _, -, -, hNb0, -, -⟩ := selected.active
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, -, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have htext : sg.text.val ≤ 65535 := by omega
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have h4t : HasFourTuple row.state := by rcases state with h | h <;> rw [h] <;> trivial
  -- the take path
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (close_state_closing state)
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now hdec hfind hslot hfin_eq hp3
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows' }
  -- the clock tick
  obtain ⟨relC, atC, onC⟩ := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core now []
    (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
  let L : List (CallsEv Msg) := l ++ [.clockTick t]
  have hobs : TcpObsEq mem s1 (if now > s.clock then { s with clock := now } else s) := by
    have hrows : (if now > s.clock then { s with clock := now } else s).rows = s.rows := by
      split <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [s1, now1, arrivalClock]
      by_cases hgt : now > s.clock <;> simp only [hgt, ↓reduceIte]
    · rw [hrows]; exact hsame.1
    · intro j; rw [hrows]; exact hsame.2 j
  have rel1 : TcpTopRel mem laws config key s1 L h :=
    tcpTopRel_of_obsEq hobs (by simpa only [List.append_nil] using relC)
  have hL : (tcpHostForm config.receive_bytes key).clock L now1 = t := by
    have latestClock : (tcpHostForm config.receive_bytes key).latest L = t :=
      TcpLayerTopDataKept.latest_snoc_at
        (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
    unfold Machines.Rfc.clock
    rw [latestClock]
    omega
  -- the take's tick of the row, due at the arrival clock
  have hslot1 : SlotSome mem s1 i row := by
    obtain ⟨n, hcount, hi, hread⟩ := hslot
    exact ⟨n, hsame.1.trans hcount, hi, (hsame.2 i).trans hread⟩
  obtain ⟨closed, s1b, row0, esR, backT, htk, -, hrun0, hs2, hrow0now, -, -, -, -, hslot1b,
      hclosed, -⟩ :=
    TcpLayerTopCloseArriveClosingDue.close_due_tick rel1 hslot1 state now1 rfl due
      (fun closed' s' htk' => (tickOut s1 L closed' s' rel1 hslot1 rfl htk').1)
  have hstate0 : row0.state = row.state := kept row0 hrun0
  have state0 : row0.state = .Closing ∨ row0.state = .LastAck := hstate0 ▸ state
  have hcl0 : closed = false := by
    cases closed with
    | false => rfl
    | true =>
      exfalso
      have hc := hclosed.mp rfl
      rw [hstate0] at hc
      exact (close_state_ne state).1 hc
  subst hcl0
  have htk1 : Tcp.tick_row_for_take mem { s1 with clock := now1 } i now1 = ok (false, s1b) := htk
  obtain ⟨esT, rel1b, atT, ownT, onT⟩ := (tickOut s1 L false s1b rel1 hslot1 rfl htk).2
  let L1 : List (CallsEv Msg) := L ++ esT
  have hL1 : (tcpHostForm config.receive_bytes key).clock L1 now1 = t := by
    have hat : (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock L now1) esT := by
      rw [hL, ← hnow1_t]; exact atT
    show (tcpHostForm config.receive_bytes key).clock (L ++ esT) now1 = t
    rw [clock_append_at hat, hL]
  have onT' : OnTime (tcpHostForm config.receive_bytes key) L esT t t := by
    rw [← hnow1_t]; exact onT
  have hs1b_clk : s1b.clock = now1 := by rw [hs2]; rfl
  have hs1b_rep : s1b.reports_owed = (row0.reports.pending || s1.reports_owed) := by rw [hs2]; rfl
  -- the second tick inside `arrive_row_with` changes nothing
  obtain ⟨csA, -, hRowsA, hNbA, hDueA⟩ := rel1.witness
  have premA : TickPremises row :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (TcpLayerTopTimersTickSlot.slotInv_of_invs rel1.clock_inv rel1.host_queue hRowsA hNbA hDueA
        hslot1) h4t
  have h4t0' : HasFourTuple row0.state := by rcases state0 with h0 | h0 <;> rw [h0] <;> trivial
  obtain ⟨csB, -, hRowsB, hNbB, hDueB⟩ := rel1b.witness
  have prem0 : TickPremises row0 :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (TcpLayerTopTimersTickSlot.slotInv_of_invs rel1b.clock_inv rel1b.host_queue hRowsB hNbB hDueB
        hslot1b) h4t0'
  have hwakeA := hNbA.timers_wake_eq i row hslot1
  have hleA : row.now.val ≤ now1.val :=
    Nat.le_trans (rel.clock_inv.row_now_le i row hslot) hclk_le
  have htickA : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now1 > row.now then now1 else row.now } now1 = ok row0 := by
    unfold TickRun at hrun0
    simp only [show ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl due, ↓reduceIte] at hrun0
    exact hrun0
  have hstepA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).now.val
      ≤ now1.val := by
    show (if now1 > row.now then now1 else row.now).val ≤ now1.val
    by_cases hgt : now1 > row.now
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hgt, ↓reduceIte]; exact hleA
  obtain ⟨-, htick⟩ := rowTick_after_tick
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := if now1 > row.now then now1 else row.now } row0 now1 premA prem0 state hstepA
    hwakeA due htickA hstate0
  -- the tick keeps the ends
  have hwfA := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRowsA hslot1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a17, a18, _, _, _, _, _, _,
    _, a26, _⟩ := hwfA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
  have hnsA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := by
    show row.state ≠ _; rcases state with h0 | h0 <;> rw [h0] <;> intro hh <;> cases hh
  obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn) now1 hnsA
      hwfA.2.1 hwfA.1 a26.1 a17 a18
  have hcT : cT = row0 := TcpLayerArrive.ok_inj (htc.symm.trans htickA)
  subst cT
  have hends0 : row0.ends = row.ends := hendsT
  -- the record of the ticked row
  obtain ⟨cs, hR, hRows, hNb, hDue⟩ := rel1b.witness
  have h4t0 : HasFourTuple row0.state := by rcases state0 with h | h <;> rw [h] <;> trivial
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, hmatch, _⟩ := (hRows.slot_wf i row0 hslot1b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t0
  obtain ⟨init, hcs_eq⟩ : ∃ init, cs (slotRecordId i row0) = init ++ [inc] := by
    cases h0 : cs (slotRecordId i row0) with
    | nil => rw [h0] at hlast; simp at hlast
    | cons a rest =>
      rw [h0] at hlast
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hlast
      obtain rfl := Option.some.inj hlast
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  have hst6 : row0.state = .Established ∨ row0.state = .FinWait1 ∨ row0.state = .FinWait2 ∨
      row0.state = .CloseWait ∨ row0.state = .Closing ∨ row0.state = .LastAck :=
    by rcases state0 with h | h
       · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
       · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc.agreed inc.proto := by
    by_cases hu : row0.send.una = row0.send.iss
    · rcases state with hcl | hla
      · exact offers hcl row0 hrun0 hu L1 _ inc hmatch
      · exfalso
        have hla0 : row0.state = .LastAck := hstate0.trans hla
        rcases (hRows.syn_una_iss_sync i row0 hslot1b h4t0).2 hu with h1 | h1 | h1 | h1 <;>
          rw [hla0] at h1 <;> cases h1
    · obtain ⟨_, hiss_una, hun, hnm, _⟩ :=
        (hRows.slot_wf i row0 hslot1b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t0
      have hiss_lt_una : row0.send.iss.val < row0.send.una.val := by
        rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
        · exact hlt
        · exact absurd (UScalar.eq_of_val_eq heq.symm) hu
      have hst0 : row0.state = .Closing ∨ row0.state = .LastAck := state0
      have hph : phase inc.agreed inc.proto = .synchronized := by
        rw [hmatch.phase_eq]; rcases hst0 with h0 | h0 <;> simp [rowPhase, h0]
      have hpeer := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
      have hsynack := (hmatch.snd_sync h4t0 (by omega)).2.2.2.1
      have hest : established inc.agreed inc.proto = true := by
        unfold established; rw [hpeer, hsynack]; simp [hiss_lt_una]
      intro hne; rw [hest] at hne; cases hne
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot1b hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot1b hst6
      hlast hmatch hco)
  -- addresses and ports
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row.ends = inc.pair := by rw [← hends0]; exact hmatch.pair_eq h4t0
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  -- the segment the host form reads
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  -- the segment facts the classifier reads
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (discardsSyn arv || (segSpec.header.flags.syn && _)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false :=
    fun x _ => crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase
  have hnd : Lookup.discardsIngress arv = false := by
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hce' : (if sackUsed row0 decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true →
      arv.ce = true := by
    intro hc
    change dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  -- the actual run of the ticked row: the second tick changes nothing
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  have hrow := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 row0 s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (dgCeBit dg) now1 ends htick
    (by rcases state0 with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) hends
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 decoded sg bytes ends (dgCeBit dg) now1
    (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state row0 sg
      (close_state_ne state0).2.1)
    (Or.inl (close_state_ne state0).2.2.1)
    (by
      change row0.state ≠ .SynReceived
      rcases state0 with st | st <;> rw [st] <;> exact conn.State.noConfusion)
  dsimp only at hroute
  -- the take
  have hclk1 : Tcp.step_clock mem s1 now1 = ok (now1, { s1 with clock := now1 }) := by
    unfold Tcp.step_clock
    have hng : ¬ (now1 > s1.clock) := Nat.lt_irrefl _
    simp only [hng, ↓reduceIte]
    rfl
  have hfind1 : Tcp.find_for mem { s1 with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopDataTake.find_for_congr mem s { s1 with clock := now1 } net _ _ hsame.1 hsame.2 _ hfind
  have harrive_of : ∀ (after : Tcp M Bf Rn Rw Ow),
      Tcp.take_general mem s1 net bytes sy (dgCeBit dg) now1 = ok (.Row i, after) →
      (tcpTakes mem).arrive s now b = ok (.Done, after) := by
    intro after htake
    rw [hb_eq]
    exact takes_arrive_of_take_with_ce mem s after now proto dg haddr hnet hbytes hsy hce
      (htwc.trans htake) (unicast _ _ _ _ _ hb_eq haddr hnet)
  -- the run and its classification
  have hwf0 := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot1b
  have hsound0 := hRows.cold_mask_sound _ _ hslot1b
  have hsync0 : TcpLayerTopCloseArriveTotal.SyncState row0.state := by
    rcases state0 with h0 | h0
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h0))))
  obtain ⟨h20, hmax20, -, -, -⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg', hseg', -, -, -, -, -, hat20, htext20, -⟩ := seg_of_spec decoded bytes h4do
  rw [hseg] at hseg'
  obtain rfl := Result.ok_injective hseg'
  obtain ⟨final0, hrun00⟩ := TcpLayerTopCloseArriveTotal.arrive_open_general_with_sync_total_spec
    (mem := mem) (laws := laws) row0 sg bytes
    (runSack row0 decoded sg (dgCeBit dg)) (runSackLen row0 decoded sg (dgCeBit dg))
    (if sackUsed row0 decoded sg (dgCeBit dg) then dgCeBit dg else false)
    hsync0 hwf0 hsound0 (by omega) (by omega)
  obtain ⟨reply, final, hrun⟩ : ∃ (reply : arrive.Reply) (final : conn.Conn Bf Rn),
      CloseRun mem row0 decoded sg bytes (dgCeBit dg) row0.now reply final :=
    ⟨.None, final0, hrun00⟩
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 s1b.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) now1 =
        ok (reply, final) := by
    have hkey : s1b.key = s.key := by rw [hs2]; rfl
    rw [hkey, hrow, hroute]; exact hrun
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with config.receive_bytes key
    (netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env row0.now.val (tcpOcts bytes.val)
    arv hsr rfl hrecv hdisc hce' hrun
  have hnow0 : row0.now.val = (tcpHostForm config.receive_bytes key).clock L1 now1 := by
    rw [hL1, hrow0now]; exact hnow1_t
  cases outcome with
  | reset hnone hrecvR hseq hrst =>
    subst hnone
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg bytes _ _ _ _ final hrun hrst'
    have hns : row0.incarnation.state ≠ conn.State.SynReceived := by
      rcases state0 with h0 | h0 <;> (show row0.state ≠ _; rw [h0]; intro hh; cases hh)
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg.seq hns env.next_lim env.wnd_le
    rw [hres] at hres'
    obtain rfl := Result.ok_injective hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = row0.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = TcpLayerTopDataGeneralRx.rxRcvNxt row0 := hseq
      rw [hsr.seq, TcpLayerTopDataGeneralRx.rxRcvNxt, TcpLayerArrive.ofNat32_eq,
        Nat.mod_eq_of_lt hsq] at e
      exact e
    have hpos_v : pos.val = row0.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec row0.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp
      obtain rfl := TcpLayerArrive.ok_inj hp
      rw [hpv]
      exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    subst hc'
    -- the take writes the closed row back
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_after_tick mem laws
      s1 net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 hclk1 htk1 hslot1b state0 harr
      (Or.inl rfl)
    -- the host step
    let xR : Rx := TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .reset false
      rs.queued none
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨hlim, hint, hcnt⟩ := challenge row0 hrun0 L1 _ inc hmatch
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hlim hint hcnt (fun ht => absurd ht Bool.false_ne_true)
    have hwf := hRows.slot_wf i row0 hslot1b
    have hnr : row0.reset = conn.Reset.None := hRows.live_no_reset i row0 hslot1b (close_state_ne state0).1
    let afterR : Tcp M Bf Rn Rw Ow := { s1b with
      rows := rows_final
      reports_owed := true || s1b.reports_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := now1) (b := b) (rep := .aborted) (crep := .Aborted)
      rel1b hR hRows hNb hDue hslot1b h4t0 (close_state_ne state0).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch rfl hnow0 hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨i, row0, hslot1b, h4t0, hmatch.pair_eq h4t0⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      (by show s1b.clock.val = max now1.val s1b.clock.val; rw [hs1b_clk, Nat.max_self])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hcount hotherF hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes row0.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => rel1b.host_queue.advice_owed_sound hadv i row0 hslot1b)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwf.2.2.2.2.2.2.2.2.2.1 rfl (Or.inl ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf.1) (TcpLayerTopCloseHelpers.ringWf_clear hwf.2.1)
      rfl rfl rfl rfl rfl rfl hdef0 hsound
      (by show row0.now.val ≤ s1b.clock.val; rw [hrow0now, hs1b_clk])
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL1] at hR1 hAt hOT
    let ev1 : CallsEv Msg :=
      .host (.conn (slotRecordId i row0) ⟨some inc.pair, none, .entry (.received xR m)⟩)
    let ev2 : CallsEv Msg :=
      .queueReport (slotRecordId i row0) t .aborted
    refine ⟨.Done, afterR, harrive_of afterR htake, trivial, Or.inl ⟨[.clockTick t] ++ esT ++ [ev1, ev2], ?_, ?_,
      ?_, (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L1, L, List.append_assoc] using hR1 :
        TcpTopRel mem laws config key afterR (l ++ ([.clockTick t] ++ esT ++ [ev1, ev2])) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inPre | inStep
      · rcases List.mem_append.mp inPre with inClock | inTick
        · exact atC event inClock at' time
        · exact (atT event inTick at' time).trans hnow1_t
      · exact hAt event inStep at' time
    · intro recover
      simpa only [L1, L, List.append_assoc] using hOT (onT' (onC recover))
  | nonProc act ceHon throttled hnone hact hrecvN hrowN hece hreply hthrottle =>
    subst hnone
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        final = TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm := ⟨_, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_after_tick mem laws
      s1 net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 hclk1 htk1 hslot1b state0 harr
      (Or.inr ⟨(close_state_ne state0).1, (close_state_ne state0).2.2.2⟩)
    let xN : Rx := TcpLayerTopDataGeneralRx.openRxWithThrottle row0 row0.now.val (tcpOcts bytes.val) arv
      act ceHon rs.queued none throttled
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨hlim, hint, hcnt⟩ := challenge row0 hrun0 L1 _ inc hmatch
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hlim hint hcnt (fun ht => (hthrottle ht).2.2)
    have hon_of : row0.agreed.stamps = conn.Stamps.On →
        TcpLayerTopDataGeneralRx.rxTsOn row0 = true := by
      intro hst
      show (match row0.agreed.stamps with | .On => true | .Off => false) = true
      rw [hst]
    have hnss : row0.state ≠ .SynSent := fun h0 => by
      rcases state0 with h1 | h1 <;> (have h2 := h1.symm.trans h0; cases h2)
    have hts' : (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).agreed.stamps =
        conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ∧
          tc.lastRecordMs =
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs <
              (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).now.val -
              (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv_cold.ts_recent_at.val) ∧
          (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ≤
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv.next.val ∧
          (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv.edge.val -
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto row0
        (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t0 hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔
        (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).ecn.ece_owed = true := by
      show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, TcpLayerTopDataGeneralRx.openRxWithThrottle, TcpLayerTopDataGeneralRx.openRx]
      have hece2 : ece = (row0.ecn.ece_owed || ceHon) := hece
      have hbeq : (act == .process) = false := by simpa using hne
      cases ceHon with
      | true => simp [hece2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
        rw [hece2, Bool.or_false]
        exact (hmatch.ecn_sync h4t0).2.2.2.1
    have hrep : ((TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).reports.pending ||
        s1b.reports_owed) = s1b.reports_owed := by
      show (row0.reports.pending || s1b.reports_owed) = s1b.reports_owed
      rw [hs1b_rep]
      cases row0.reports.pending <;> rfl
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (x := xN) (m := m)
      (s' := { s1b with
        rows := rows_final
        reports_owed := (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).reports.pending ||
          s1b.reports_owed })
      (now := now1) (b := b)
      rel1b hR hRows hNb hDue hslot1b h4t0 (close_state_ne state0).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hnow0 hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, TcpLayerTopDataGeneralRx.openRxWithThrottle,
        TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨i, row0, hslot1b, h4t0, hmatch.pair_eq h4t0⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by show s1b.clock.val = max now1.val s1b.clock.val; rw [hs1b_clk, Nat.max_self])
      rfl rfl rfl rfl rfl hrep rfl rfl rfl hcount hotherF hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
      hrowN.challenge_le
      (by show row0.now.val ≤ s1b.clock.val; rw [hrow0now, hs1b_clk])
      (Nat.le_refl _)
      hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
    obtain ⟨hR1, hAt, hOT⟩ := H
    let evN : CallsEv Msg :=
      .host (.conn (slotRecordId i row0) ⟨some inc.pair, none, .entry (.received xN m)⟩)
    let afterN : Tcp M Bf Rn Rw Ow := { s1b with
      rows := rows_final
      reports_owed := (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).reports.pending ||
        s1b.reports_owed }
    refine ⟨.Done, afterN, harrive_of afterN htake, trivial, Or.inl ⟨[.clockTick t] ++ esT ++ [evN], ?_, ?_, ?_,
      (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L1, L, List.append_assoc] using hR1 :
        TcpTopRel mem laws config key afterN (l ++ ([.clockTick t] ++ esT ++ [evN])) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inPre | inStep
      · rcases List.mem_append.mp inPre with inClock | inTick
        · exact atC event inClock at' time
        · exact (atT event inTick at' time).trans hnow1_t
      · rw [hL1] at hAt
        exact hAt event inStep at' time
    · intro recover
      rw [hL1] at hOT
      simpa only [L1, L, List.append_assoc] using hOT (onT' (onC recover))
  | ackStage hverd hflags hact hstep _ _ =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, hnotgo, hgo_reply⟩ := hstep
    by_cases hstepGo : step = .Go
    · subst hstepGo
      have hnone := hgo_reply rfl
      subst hnone
      obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 s1b.rows i
      obtain ⟨_, _, _, hread1b⟩ := id hslot1b
      rw [hread1b] at erow'
      obtain rfl := TcpLayerArrive.ok_inj erow'
      obtain ⟨ecount', eread'⟩ := laws.rows.2.1 s1b.rows i row0 back' emut' final
      let s' : Tcp M Bf Rn Rw Ow := { s1b with
        rows := back' (some final)
        reports_owed := final.reports.pending || s1b.reports_owed }
      have hrep' : s'.reports_owed =
          (s1b.reports_owed || row0.reports.pending || final.reports.pending) := by
        change (final.reports.pending || s1b.reports_owed) =
          (s1b.reports_owed || row0.reports.pending || final.reports.pending)
        rw [hs1b_rep]
        cases final.reports.pending <;> cases row0.reports.pending <;> cases s1.reports_owed <;> rfl
      have hadv' : s'.advice_owed = s1b.advice_owed := rfl
      have hclk' : s'.clock.val = (tcpHostForm config.receive_bytes key).clock L1 now1 := by
        rw [hL1, show s'.clock = now1 from hs1b_clk]; exact hnow1_t
      have hcnt' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1b.rows := ecount'
      have hother' : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1b.rows j := by
        intro j hj
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) j = _
        rw [eread']; simp only [hj, ↓reduceIte]
      have hat' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i = ok (some final) := by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) i = _
        rw [eread']; simp
      obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ := go (m := m) rel1b hR hRows hNb hDue hslot1b
        state0 hcs_eq hmatch env hnow0 hrecv hdec hseg rfl hrep hdisc hnc hce' hnet_pair hloc_a.symm
        hloc_port hrem_port (fun hr => absurd hr (by simp [arv, dgArrival]))
        hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hnd hact
        hgo hrun hclk' rfl rfl rfl rfl rfl hrep' hadv' rfl rfl hcnt' hother' hat'
      have hb : tcpReading.below (downs h) (.record b) =
          .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
            ((TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process
              ceHon q samp).input m)) := by
        rw [hb_eq]
        exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
      obtain ⟨relS, atS, onS⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out rel1b hR
        hRows hNb hDue hslot1b h4t0 hcs_eq hmatch hb hout
        (by show s1b.clock.val = max now1.val s1b.clock.val; rw [hs1b_clk, Nat.max_self]) rfl rfl rfl rfl rfl hrep'
        hadv' rfl rfl hcnt' hother' hat'
      obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_after_tick mem laws
        s1 net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 hclk1 htk1 hslot1b state0 harr
        (Or.inr ⟨hout.not_closed, hout.not_listen⟩)
      let after : Tcp M Bf Rn Rw Ow := { s1b with
        rows := rows_final
        reports_owed := final.reports.pending || s1b.reports_owed }
      have hobs' : TcpObsEq mem after s' := by
        refine ⟨rfl, ?_, ?_⟩
        · rw [hcount, hcnt']
        · intro j
          by_cases hj : j = i
          · subst hj; rw [hrowF, hat']
          · rw [hotherF j hj, hother' j hj]
      let es : List (CallsEv Msg) := procEv (slotRecordId i row0) inc.pair
        (TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process ceHon q
          samp) m :: rest
      have relA : TcpTopRel mem laws config key after (L1 ++ es) (h ++ [.below b]) :=
        tcpTopRel_of_obsEq hobs' relS
      refine ⟨.Done, after, harrive_of after htake, trivial, Or.inl ⟨[.clockTick t] ++ esT ++ es, ?_, ?_, ?_,
        (fun h => by cases h), (fun _ h => by cases h)⟩⟩
      · exact (by simpa only [L1, L, List.append_assoc] using relA :
          TcpTopRel mem laws config key after (l ++ ([.clockTick t] ++ esT ++ es)) (h ++ [.below b]))
      · intro event member at' time
        rcases List.mem_append.mp member with inPre | inStep
        · rcases List.mem_append.mp inPre with inClock | inTick
          · exact atC event inClock at' time
          · exact (atT event inTick at' time).trans hnow1_t
        · rw [hL1] at atS
          exact atS event inStep at' time
      · intro recover
        rw [hL1] at onS
        simpa only [L1, L, List.append_assoc] using onS (onT' (onC recover))
    · have hU2 : row0.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
      have flight : row0.send.max.val - row0.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
      obtain ⟨ack', step', c2', hgo', hlift', -, inside⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          (bufLaw laws) (runsLaw laws) row0 sg (runSack row0 decoded sg (dgCeBit dg))
          (runSackLen row0 decoded sg (dgCeBit dg)) env.state env.cold env.send_buf env.sacked env.iss_lo
          (Nat.lt_of_le_of_lt env.iss_le_una hU2) env.iss_le_una env.una_le_max (le_of_lt env.max_lim) hU2
          env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded flight
      rw [hgo] at hgo'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hgo')
      rw [hlift] at hlift'
      obtain rfl := Result.ok_injective hlift'
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, after⟩ := inside ⟨hlo, hhi⟩
      by_cases finished : (match row0.send.fin with
        | .Sent at' => decide ((if row0.send.una.val < ack.val then ack.val else row0.send.una.val) > at'.val)
        | _ => false) = true
      · rcases state0 with hcl | hla
        · exact absurd ((after.2 finished).2.1 hcl).1 hstepGo
        · have hclosed := (after.2 finished).2.2.1 hla
          have hfinal : final = { c2 with owes := c2.ack_owed || c2.owes } := (hnotgo hstepGo).2
          have hfinal_st : final.state = .Closed := by rw [hfinal]; exact hclosed.2.1
          have hrst_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by
            rw [← hfl]; exact hflags.1
          have hsyn_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false := by
            rw [← hfl]; exact hflags.2.1
          have hack_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by
            rw [← hfl]; exact hflags.2.2
          obtain ⟨hmiss, hpass⟩ := lastAck_closed_run_checks
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            row0 sg bytes _ _ _ reply final hla hrun hrst_f hfinal_st env.next_lim htext
          have hfin_at : ∃ at' : U64, row0.send.fin = conn.Fin.Sent at' ∧
              at'.val < (if row0.send.una.val < ack.val then ack.val else row0.send.una.val) := by
            have hfa : (match row0.send.fin with
                | .Sent at' =>
                  decide ((if row0.send.una.val < ack.val then ack.val else row0.send.una.val) > at'.val)
                | _ => false) = true := finished
            cases hf : row0.send.fin with
            | Sent at' => rw [hf] at hfa; exact ⟨at', rfl, of_decide_eq_true hfa⟩
            | None => rw [hf] at hfa; simp at hfa
            | Queued => rw [hf] at hfa; simp at hfa
          refine finAcked (hstate0.symm.trans hla) row0 hrun0 ?_
          intro dg' src' dst' net' bytes' decoded' sg' harr'
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := decodedArrival_unique harrival harr'
          exact ⟨hrst_f, hmiss, hpass, hsyn_f, hack_f, ack, reply, final, hlift, ⟨hlo, hhi⟩, hfin_at,
            hrun⟩
      · exact absurd (after.1 (Bool.eq_false_iff.mpr finished)).1 hstepGo

#print axioms close_arrival_due

/-- **LAST-ACK -> CLOSED after a due tick that keeps the row**
(RFC 9293 §3.10.7.4, fifth check, LAST-ACK STATE):
`TcpLayerTopCloseArriveClosingLastAck.lastAck_fin_acked` without its
no-timer premise. -/
theorem lastAck_fin_acked_due {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin)
    (hlaR : row.state = .LastAck)
    (due : row.timers.wake.val ≤ (arrivalClock s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (tickOut : ∀ (s1 : Tcp M Bf Rn Rw Ow) (L : List (CallsEv Msg)) (closed : Bool)
      (s' : Tcp M Bf Rn Rw Ow),
      TcpTopRel mem laws config key s1 L h → SlotSome mem s1 i row → s1.clock = arrivalClock s now →
      Tcp.tick_row_for_take mem s1 i (arrivalClock s now) = ok (closed, s') →
      TickRowOut mem laws config key s1 L h i row (arrivalClock s now) closed s' ∧
      TickTimed mem laws config key L h (arrivalClock s now) s')
    (kept : ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      row1.state = row.state)
    (log : ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      ∀ (s2 : Tcp M Bf Rn Rw Ow) (L2 : List (CallsEv Msg)) cs inc,
      TcpTopRel mem laws config key s2 L2 h →
      TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s2 L2 b i row1 hasFin →
      row1.state = .LastAck →
       s2.clock = arrivalClock s now →
      ActiveRowInc mem laws s2 cs L2 i row1 inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        DecodedArrival b dg src dst net bytes decoded sg →
        Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (arrivalClock s now).val ∧ x.bytes = tcpOcts bytes.val ∧
          x.arrival = dgArrival dg net segSpec ∧ x.d.action = .process ∧
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE) :
    ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      (∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
        TcpLayerTopCloseArriveClosingLastAck.FinAckedRun mem row1 decoded sg bytes (dgCeBit dg)
          row1.now) →
      ArriveObl mem laws config key s l h now b := by
  intro row1 hrun1 acked0
  have state : row.state = .Closing ∨ row.state = .LastAck := .inr hlaR
  have hphase3 : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (close_state_closing state)⟩
  refine TcpLayerTopCloseArrivalRoute.arrive_close_transport now b rel hphase3 fun unicast => ?_
  let now1 : U64 := arrivalClock s now
  let t : Nat := (tcpHostForm config.receive_bytes key).clock l now
  have hnow1_eq : now1.val = max now.val s.clock.val := by
    dsimp only [now1, arrivalClock]
    by_cases hgt : now > s.clock
    · have : s.clock.val < now.val := hgt; simp only [hgt, ↓reduceIte]; omega
    · have : ¬ (s.clock.val < now.val) := hgt; simp only [hgt, ↓reduceIte]; omega
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_t : now1.val = t := by
    show now1.val = (tcpHostForm config.receive_bytes key).clock l now
    unfold Machines.Rfc.clock; rw [← rel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
    hign, hfind, hslot, hfin_eq⟩ := selected.target
  obtain ⟨_, _, -, -, hNb0, -, -⟩ := selected.active
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, -, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have htext : sg.text.val ≤ 65535 := by omega
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have h4t : HasFourTuple row.state := by rcases state with h | h <;> rw [h] <;> trivial
  -- the take path
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (close_state_closing state)
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now hdec hfind hslot hfin_eq hp3
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows' }
  -- the clock tick
  obtain ⟨relC, atC, onC⟩ := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core now []
    (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
  let L : List (CallsEv Msg) := l ++ [.clockTick t]
  have hobs : TcpObsEq mem s1 (if now > s.clock then { s with clock := now } else s) := by
    have hrows : (if now > s.clock then { s with clock := now } else s).rows = s.rows := by
      split <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [s1, now1, arrivalClock]
      by_cases hgt : now > s.clock <;> simp only [hgt, ↓reduceIte]
    · rw [hrows]; exact hsame.1
    · intro j; rw [hrows]; exact hsame.2 j
  have rel1 : TcpTopRel mem laws config key s1 L h :=
    tcpTopRel_of_obsEq hobs (by simpa only [List.append_nil] using relC)
  have hL : (tcpHostForm config.receive_bytes key).clock L now1 = t := by
    have latestClock : (tcpHostForm config.receive_bytes key).latest L = t :=
      TcpLayerTopDataKept.latest_snoc_at
        (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
    unfold Machines.Rfc.clock
    rw [latestClock]
    omega
  -- the take's tick of the row, due at the arrival clock
  have hslot1 : SlotSome mem s1 i row := by
    obtain ⟨n, hcount, hi, hread⟩ := hslot
    exact ⟨n, hsame.1.trans hcount, hi, (hsame.2 i).trans hread⟩
  obtain ⟨closed, s1b, row0, esR, backT, htk, -, hrun0, hs2, hrow0now, -, -, -, -, hslot1b,
      hclosed, -⟩ :=
    TcpLayerTopCloseArriveClosingDue.close_due_tick rel1 hslot1 state now1 rfl due
      (fun closed' s' htk' => (tickOut s1 L closed' s' rel1 hslot1 rfl htk').1)
  have hstate0 : row0.state = row.state := kept row0 hrun0
  have state0 : row0.state = .Closing ∨ row0.state = .LastAck := hstate0 ▸ state
  have hcl0 : closed = false := by
    cases closed with
    | false => rfl
    | true =>
      exfalso
      have hc := hclosed.mp rfl
      rw [hstate0] at hc
      exact (close_state_ne state).1 hc
  subst hcl0
  have htk1 : Tcp.tick_row_for_take mem { s1 with clock := now1 } i now1 = ok (false, s1b) := htk
  obtain ⟨esT, rel1b, atT, ownT, onT⟩ := (tickOut s1 L false s1b rel1 hslot1 rfl htk).2
  let L1 : List (CallsEv Msg) := L ++ esT
  have hL1 : (tcpHostForm config.receive_bytes key).clock L1 now1 = t := by
    have hat : (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock L now1) esT := by
      rw [hL, ← hnow1_t]; exact atT
    show (tcpHostForm config.receive_bytes key).clock (L ++ esT) now1 = t
    rw [clock_append_at hat, hL]
  have onT' : OnTime (tcpHostForm config.receive_bytes key) L esT t t := by
    rw [← hnow1_t]; exact onT
  have hs1b_clk : s1b.clock = now1 := by rw [hs2]; rfl
  have hs1b_rep : s1b.reports_owed = (row0.reports.pending || s1.reports_owed) := by rw [hs2]; rfl
  -- the second tick inside `arrive_row_with` changes nothing
  obtain ⟨csA, -, hRowsA, hNbA, hDueA⟩ := rel1.witness
  have premA : TickPremises row :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (TcpLayerTopTimersTickSlot.slotInv_of_invs rel1.clock_inv rel1.host_queue hRowsA hNbA hDueA
        hslot1) h4t
  have h4t0' : HasFourTuple row0.state := by rcases state0 with h0 | h0 <;> rw [h0] <;> trivial
  obtain ⟨csB, -, hRowsB, hNbB, hDueB⟩ := rel1b.witness
  have prem0 : TickPremises row0 :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (TcpLayerTopTimersTickSlot.slotInv_of_invs rel1b.clock_inv rel1b.host_queue hRowsB hNbB hDueB
        hslot1b) h4t0'
  have hwakeA := hNbA.timers_wake_eq i row hslot1
  have hleA : row.now.val ≤ now1.val :=
    Nat.le_trans (rel.clock_inv.row_now_le i row hslot) hclk_le
  have htickA : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now1 > row.now then now1 else row.now } now1 = ok row0 := by
    unfold TickRun at hrun0
    simp only [show ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl due, ↓reduceIte] at hrun0
    exact hrun0
  have hstepA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).now.val
      ≤ now1.val := by
    show (if now1 > row.now then now1 else row.now).val ≤ now1.val
    by_cases hgt : now1 > row.now
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hgt, ↓reduceIte]; exact hleA
  obtain ⟨-, htick⟩ := rowTick_after_tick
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := if now1 > row.now then now1 else row.now } row0 now1 premA prem0 state hstepA
    hwakeA due htickA hstate0
  -- the tick keeps the ends
  have hwfA := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRowsA hslot1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a17, a18, _, _, _, _, _, _,
    _, a26, _⟩ := hwfA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
  have hnsA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := by
    show row.state ≠ _; rcases state with h0 | h0 <;> rw [h0] <;> intro hh <;> cases hh
  obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn) now1 hnsA
      hwfA.2.1 hwfA.1 a26.1 a17 a18
  have hcT : cT = row0 := TcpLayerArrive.ok_inj (htc.symm.trans htickA)
  subst cT
  have hends0 : row0.ends = row.ends := hendsT
  have hdet : row1 = row0 := tickRun_det hrun1 hrun0
  subst row1
  -- the record of the ticked row
  obtain ⟨cs, hR, hRows, hNb, hDue⟩ := rel1b.witness
  have h4t0 : HasFourTuple row0.state := by rcases state0 with h | h <;> rw [h] <;> trivial
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, hmatch, _⟩ := (hRows.slot_wf i row0 hslot1b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t0
  obtain ⟨init, hcs_eq⟩ : ∃ init, cs (slotRecordId i row0) = init ++ [inc] := by
    cases h0 : cs (slotRecordId i row0) with
    | nil => rw [h0] at hlast; simp at hlast
    | cons a rest =>
      rw [h0] at hlast
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hlast
      obtain rfl := Option.some.inj hlast
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  -- addresses and ports
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row.ends = inc.pair := by rw [← hends0]; exact hmatch.pair_eq h4t0
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hla0 : row0.state = .LastAck := hstate0.trans hlaR
  -- the run and the endpoint log
  have hacked := acked0
  obtain ⟨hrst, hmissing, hchecks, hsyn, hack_flag, ack, reply, final, hlift, hin, hfin, hrun⟩ :=
    hacked dg src dst net bytes decoded sg harrival
  obtain ⟨segSpec, hrec_net, hfl_s, hack_s, hsrcp_s, hdstp_s⟩ :=
    TcpLayerTopCloseArriveClosingLastAck.decode_received_seg_facts hdec hseg
  obtain ⟨hdis_f, -⟩ := syn_ignored_false_facts hsy hign_seg hfl_s
  have hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq, hdstp_s]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq, hsrcp_s]; unfold endsToPair; rw [hsp_eq]
  have hact : ActiveRowInc mem laws s1b cs L1 i row0 inc :=
    ⟨hslot1b, (close_state_ne state0).1, hlast, hmatch⟩
  have hfind1b : Tcp.find_for mem s1b net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    find_for_after_same_ends hRows hslot h4t hslot1b h4t0 hends0 hfind
  have hsel1b : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s1b L1 b i row0 hasFin :=
    ⟨⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
        hign, hfind1b, hslot1b, hfin_eq⟩,
     ⟨cs, inc, hR, hRows, hNb, hDue, hact⟩⟩
  have hinc_mem := List.mem_of_getLast? hlast
  obtain ⟨x, rsE, hxt, hxb, hxarr, hact_proc, hrsE, htrk, hno1⟩ :=
    log row0 hrun0 s1b L1 cs inc rel1b hsel1b hla0 hs1b_clk hact dg src dst net bytes decoded sg
      segSpec harrival hrec_net
  have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
  have hnd : Lookup.discardsIngress x.arrival = false := by
    rw [hxarr]
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  -- the row's send facts
  have hwf0 := hRows.slot_wf i row0 hslot1b
  obtain ⟨hiss_lo, hiss_una, huna_nxt, hnxt_max, hmax_lim, hflight, -, hmaxw, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfin_wf, -, -, -⟩ :=
    hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t0
  have hmax_buf := hRows.send_max_le_buf i row0 hslot1b h4t0
  have huna_iss := (hRows.syn_una_iss_sync i row0 hslot1b h4t0).2
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hiss_lt_una : row0.send.iss.val < row0.send.una.val := by
    rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
    · exact hlt
    · exfalso
      rcases huna_iss (UScalar.eq_of_val_eq heq.symm) with h1 | h1 | h1 | h1 <;>
        rw [hla0] at h1 <;> cases h1
  have hiss_lt_max : row0.send.iss.val < row0.send.max.val := by omega
  have hph : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch.phase_eq]; unfold rowPhase; rw [hla0]
  have hpeer := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
  have hsynack := (hmatch.snd_sync h4t0 hiss_lt_max).2.2.2.1
  have hest : established inc.agreed inc.proto = true := by
    unfold established; rw [hpeer, hsynack]; simp [hiss_lt_una]
  have hss := hmatch.state_sync h4t0
  rw [hla0] at hss
  obtain ⟨-, -, hla_log, -⟩ := hss
  have hnss : row0.state ≠ .SynSent := by rw [hla0]; exact conn.State.noConfusion
  obtain ⟨rs, hrs, -, hfinDone, -, hpeerFin, -⟩ := hmatch.rcv_sync h4t0 hnss
  have hdone : rs.finDone = true := by
    rw [hfinDone, ← hpeerFin]
    have hla' := hla_log
    unfold lastAck at hla'
    simp only [Bool.and_eq_true] at hla'
    exact hla'.2
  have hst6 : row0.state = .Established ∨ row0.state = .FinWait1 ∨ row0.state = .FinWait2 ∨
      row0.state = .CloseWait ∨ row0.state = .Closing ∨ row0.state = .LastAck :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hla0))))
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc.agreed inc.proto := by
    intro hne; rw [hest] at hne; cases hne
  obtain ⟨ackState, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot1b hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot1b hst6
      hlast hmatch hco)
  -- the log after the arrival
  obtain ⟨_net0, _hnet0, _hown, hev_inc⟩ :=
    (hR.1 (slotRecordId i row0) hmatch.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hack_x : x.seg.header.flags.ack = true := by rw [hxs, hfl_s]; exact hack_flag
  have hlift_v : ack.val = TcpLayerAcceptable.lifted row0.send.una.val sg.ack.val := by
    have spec := TcpLayerAcceptable.lift_seq_spec row0.send.una sg.ack (by omega)
    rw [hlift] at spec
    simpa using spec
  obtain ⟨hiss1, hend1, hnrst1, hpab1, hla1, hfa1, htw1⟩ :=
    TcpLayerTopCloseArriveFinAckRfc.lastAck_rfc_after hmatch hla0 hev_inc hiss_una (by omega) hflight
      hfin_wf hmax_buf huna_iss x sg.ack.val ack.val row0.send.max_window.val hact_proc hack_x
      (by rw [hxs, hack_s]) sg.ack.hBounds (by omega) hlift_v hin hmaxw hfin
  have hws1 := TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet inc.proto [.received x]
    (by
      intro e he
      rw [List.mem_singleton] at he
      subst he
      refine ⟨rfl, fun r hr => ?_⟩
      cases hr
      rw [hxs, hfl_s]; exact hsyn)
    (hRows.all_syns_ws (slotRecordId i row0) hmatch.in_names inc hinc_mem)
  -- the native run closes the row
  have hreset0 := hRows.live_no_reset i row0 hslot1b (by rw [hla0]; exact conn.State.noConfusion)
  have inactive0 : row0.state ≠ .SynReceived := by
    rw [hla0]
    exact conn.State.noConfusion
  have hunsent0 := TcpLayerArrive.syn_ack_unsent_false
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 (.inl inactive0)
  obtain ⟨step, ackRow, hack, hstop, -⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_ack
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 sg bytes _ _ _ reply final row0 hrun hrst hunsent0 hmissing hchecks
    ⟨hsyn, rfl⟩ hack_flag
  obtain ⟨hdrop, -, -, hclose0⟩ := TcpLayerTopCloseArriveLastAckRow.lastAck_close_row_fin_acked
    laws config hwf0 env hla0 hreset0 (now1 := now1) (by rw [hrow0now]) hack hlift hin hfin
  have hnotgo : step ≠ .Go := by rw [hdrop]; exact arrive.Step.noConfusion
  obtain ⟨hreply, hframe⟩ := hstop hnotgo
  have hnone : reply = .None := by
    simpa only [hdrop, TcpLayerTopDataGeneralOpenBranch.stepReply] using hreply
  subst hnone
  have hclose : TcpLayerTopCloseArriveLastAckBurst.LastAckCloseRel laws config i row0 final now1 := by
    rw [hframe]; exact hclose0
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  have hrow := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 row0 s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (dgCeBit dg) now1 ends htick (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hla0)))))) hends
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 decoded sg bytes ends (dgCeBit dg) now1
    (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state row0 sg
      (close_state_ne state0).2.1)
    (Or.inl (close_state_ne state0).2.2.1)
    (by
      change row0.state ≠ .SynReceived
      rw [hla0]
      exact conn.State.noConfusion)
  dsimp only at hroute
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 s1b.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) now1 =
        ok (.None, final) := by
    have hkey : s1b.key = s.key := by rw [hs2]; rfl
    rw [hkey, hrow, hroute]; exact hrun
  -- the take
  have hclk1 : Tcp.step_clock mem s1 now1 = ok (now1, { s1 with clock := now1 }) := by
    unfold Tcp.step_clock
    have hng : ¬ (now1 > s1.clock) := Nat.lt_irrefl _
    simp only [hng, ↓reduceIte]
    rfl
  have hfind1 : Tcp.find_for mem { s1 with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopDataTake.find_for_congr mem s { s1 with clock := now1 } net _ _ hsame.1 hsame.2 _ hfind
  have harrive_of : ∀ (after : Tcp M Bf Rn Rw Ow),
      Tcp.take_general mem s1 net bytes sy (dgCeBit dg) now1 = ok (.Row i, after) →
      (tcpTakes mem).arrive s now b = ok (.Done, after) := by
    intro after htake
    rw [hb_eq]
    exact takes_arrive_of_take_with_ce mem s after now proto dg haddr hnet hbytes hsy hce
      (htwc.trans htake) (unicast _ _ _ _ _ hb_eq haddr hnet)
  obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_after_tick mem laws
    s1 net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 hclk1 htk1 hslot1b state0 harr
    (Or.inl hclose.state)
  -- the host step
  have hcLnow : (tcpHostForm config.receive_bytes key).clock L now = t := by
    have latestClock : (tcpHostForm config.receive_bytes key).latest L = t :=
      TcpLayerTopDataKept.latest_snoc_at
        (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
    have hle_t : now.val ≤ t := by
      show now.val ≤ (tcpHostForm config.receive_bytes key).clock l now
      unfold Machines.Rfc.clock; omega
    unfold Machines.Rfc.clock
    rw [latestClock]
    omega
  have hcL1now : (tcpHostForm config.receive_bytes key).clock L1 now = t := by
    have hat : (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock L now) esT := by
      rw [hcLnow, ← hnow1_t]; exact atT
    show (tcpHostForm config.receive_bytes key).clock (L ++ esT) now = t
    rw [clock_append_at hat, hcLnow]
  obtain ⟨es, hrel', hat, htime⟩ := TcpLayerTopCloseArriveLastAckFinish.lastAck_close_step mem laws
    config key now b rel1b
    hR hRows hNb hDue hact hcs_eq hla0 (by rw [hs1b_clk]) (by rw [hcL1now]; exact hnow1_t)
    hb_eq haddr hnet hbytes
    hrem_a.symm hloc_a.symm hloc_port hrem_port hnet_pair hcount hrowF hotherF
    hxt hxb hxarr hact_proc hnd hrs hdone hiss1 hend1 hnrst1 hpab1 hla1 hfa1 htw1 hws1
    hrsE htrk hno1 hclose
  let afterT : Tcp M Bf Rn Rw Ow := { s1b with rows := rows_final, reports_owed := final.reports.pending || s1b.reports_owed }
  let afterS : Tcp M Bf Rn Rw Ow := { s1b with clock := now1, rows := rows_final, reports_owed := true }
  have heq : afterT = afterS := by
    show ({ s1b with rows := rows_final, reports_owed := final.reports.pending || s1b.reports_owed } : Tcp M Bf Rn Rw Ow) =
      ({ s1b with clock := now1, rows := rows_final, reports_owed := true } : Tcp M Bf Rn Rw Ow)
    simp only [hclose.reports, Bool.true_or]
    rw [← hs1b_clk]
  rw [hcL1now] at hat htime
  refine ⟨.Done, afterT, harrive_of afterT htake, trivial, Or.inl ⟨[.clockTick t] ++ esT ++ es, ?_, ?_, ?_,
    (fun h => by cases h), (fun _ h => by cases h)⟩⟩
  · rw [heq]
    exact (by simpa only [L1, L, List.append_assoc] using hrel' :
      TcpTopRel mem laws config key afterS (l ++ ([.clockTick t] ++ esT ++ es)) (h ++ [.below b]))
  · intro event member at' time
    rcases List.mem_append.mp member with inPre | inStep
    · rcases List.mem_append.mp inPre with inClock | inTick
      · exact atC event inClock at' time
      · exact (atT event inTick at' time).trans hnow1_t
    · exact hat event inStep at' time
  · intro recover
    simpa only [L1, L, List.append_assoc] using htime (onT' (onC recover))

#print axioms lastAck_fin_acked_due

/-- **A CLOSING or LAST-ACK arrival whose due tick keeps the row, every
arm**: `close_arrival_due` with its LAST-ACK close `finAcked` proved by
`lastAck_fin_acked_due`. -/
theorem close_arrival_due_full {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (due : row.timers.wake.val ≤ (arrivalClock s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (tickOut : ∀ (s1 : Tcp M Bf Rn Rw Ow) (L : List (CallsEv Msg)) (closed : Bool)
      (s' : Tcp M Bf Rn Rw Ow),
      TcpTopRel mem laws config key s1 L h → SlotSome mem s1 i row → s1.clock = arrivalClock s now →
      Tcp.tick_row_for_take mem s1 i (arrivalClock s now) = ok (closed, s') →
      TickRowOut mem laws config key s1 L h i row (arrivalClock s now) closed s' ∧
      TickTimed mem laws config key L h (arrivalClock s now) s')
    (kept : ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      row1.state = row.state)
    (go : CloseGoStep)
    (offers : row.state = .Closing → ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      row1.send.una = row1.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row1 inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers row1 inc.agreed inc.proto)
    (challenge : ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row1 inc →
      row1.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row1.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row1.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row1.incarnation.challenge.window_ms.val)
    (log : row.state = .LastAck → ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      ∀ (s2 : Tcp M Bf Rn Rw Ow) (L2 : List (CallsEv Msg)) cs inc,
      TcpTopRel mem laws config key s2 L2 h →
      TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s2 L2 b i row1 hasFin →
      row1.state = .LastAck →
      s2.clock = arrivalClock s now →
      ActiveRowInc mem laws s2 cs L2 i row1 inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        DecodedArrival b dg src dst net bytes decoded sg →
        Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (arrivalClock s now).val ∧ x.bytes = tcpOcts bytes.val ∧
          x.arrival = dgArrival dg net segSpec ∧ x.d.action = .process ∧
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE) :
    ArriveObl mem laws config key s l h now b :=
  close_arrival_due now b rel selected state due tickOut kept go offers challenge
    (fun hla => lastAck_fin_acked_due now b rel selected hla due tickOut kept (log hla))

#print axioms close_arrival_due_full

/-! ## 3. Discharges of `tickOut`, `kept`, `closingDueSurvive`, and `lastAckDueSurvive` -/

section Discharges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Discharges `tickOut` of `close_arrival_due_full` from the shared Phase 4
tick record inputs (`timerTickRecordInputs`) and deferred receipt
(`timerTickDeferredReceipt`). -/
theorem closingDue_tickOut
    {s : Tcp M Bf Rn Rw Ow} {h : List LayerEv} {now : U64} {i : Usize} {row : conn.Conn Bf Rn}
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (due : row.timers.wake.val ≤ (arrivalClock s now).val ∧ row.timers.wake.val < seq.FAR.val) :
    ∀ (s1 : Tcp M Bf Rn Rw Ow) (L : List (CallsEv Msg)) (closed : Bool)
      (s' : Tcp M Bf Rn Rw Ow),
      TcpTopRel mem laws config key s1 L h → SlotSome mem s1 i row → s1.clock = arrivalClock s now →
      Tcp.tick_row_for_take mem s1 i (arrivalClock s now) = ok (closed, s') →
      TickRowOut mem laws config key s1 L h i row (arrivalClock s now) closed s' ∧
      TickTimed mem laws config key L h (arrivalClock s now) s' := by
  intro s1 L closed s' rel1 hslot1 hclk1 htk
  obtain ⟨cs1, reads1, rows1, notBefore1, due1⟩ := rel1.witness
  have heff1 : TcpLayerTopTimersChosen.effNow s1 (arrivalClock s now) = arrivalClock s now := by
    unfold TcpLayerTopTimersChosen.effNow
    rw [hclk1]
    simp
  have hstep1 : TcpLayerTopTimersChosen.stepped s1 (arrivalClock s now) = s1 := by
    unfold TcpLayerTopTimersChosen.stepped
    rw [hclk1]
    simp
  have hinputs1 : TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs1 i row
      (TcpLayerTopTimersChosen.effNow s1 (arrivalClock s now)) :=
    timerTickRecordInputs (arrivalClock s now) rel1 reads1 hslot1
  have hdue1 : TcpLayerTopTimersTickEarly.TickDue row
      (TcpLayerTopTimersChosen.effNow s1 (arrivalClock s now)) := by
    rw [heff1]
    exact Or.inl due
  have htk_clk : Tcp.tick_row_for_take mem s1 i s1.clock = ok (closed, s') := by
    rwa [hclk1]
  have hinputs_clk : TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs1 i row s1.clock := by
    rw [hclk1, ← heff1]
    exact hinputs1
  have hout : TickRowOut mem laws config key s1 L h i row (arrivalClock s now) closed s' := by
    rw [← hclk1]
    exact TcpLayerTopTimersTickRtoOk.tick_row_out_dispatch rel1 reads1 rows1 notBefore1 due1
      hslot1 htk_clk hinputs_clk timerTickDeferredReceipt
  obtain ⟨closed2, after2, _, events2, _, _, htk2, _, _, _, _, rel2, _, _, _, _, _, hown2, hat2, hon2⟩ :=
    TcpLayerTopTimersTickRtoOk.arrival_due_tick_records (arrivalClock s now) rel1 reads1 rows1
      notBefore1 due1 hslot1 hdue1 hinputs1 timerTickDeferredReceipt
  rw [heff1, hstep1] at htk2
  rw [heff1] at hat2 hon2
  have hng1 : ¬ (arrivalClock s now > s1.clock) := by
    rw [hclk1]
    exact Nat.lt_irrefl _
  simp only [hng1, ↓reduceIte, List.nil_append] at rel2 hat2 hon2
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective (htk2.symm.trans htk))
  exact ⟨hout, events2, rel2, hat2, hown2, hon2⟩

#print axioms closingDue_tickOut

/-- The waiting-deferred-first-send conditions under which `output.Conn.tick`
enters `output.Conn.retransmit_timeout` with `SND.UNA = SND.MAX`: either the
retransmission timer fires with no ECN hold (`TickDeferredDue`), or an ECN
timer hold releases a retained first handoff whose restored deadline is already
reached (`TickHeldDeferred ∧ DeferredDeadlineDue`). -/
def ClosingDeferredDue {B E : Type} (row : conn.Conn B E) (eff : U64) : Prop :=
  TcpLayerTopTimersTickRtoOk.TickDeferredDue row eff ∨
    (TcpLayerTopTimersTickRtoOk.TickHeldDeferred row eff ∧
      TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row eff)

/-- The row-level condition under which `output.Conn.tick` (and hence
`Tcp.tick_row_for_take`) closes a `CLOSING` or `LAST-ACK` row at `eff`.
Definitionally equal (`rfl`) to `TcpLayerTopCloseArriveClosingDueClose.ClosingTickCloses`. -/
def ClosingTickCloses {B E : Type} (row : conn.Conn B E) (eff : U64) : Prop :=
  (row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val) ∧
  (((row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row eff) ∨
   (TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff ∧
      (row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val) ∧
      row.send.una.val < row.send.max.val ∧ TcpLayerTopTimersTickReturnRun.R2Hit row eff) ∨
   (ClosingDeferredDue row eff ∧ TcpLayerTopTimersTickReturnRun.R2Hit row eff))

private theorem ite_incarnation_state {B E : Type} {P : Prop} [inst : Decidable P]
    {a b : conn.Conn B E} {s : conn.State}
    (ha : a.incarnation.state = s) (hb : b.incarnation.state = s) :
    (@ite _ P inst a b).incarnation.state = s := by
  cases inst with
  | isFalse _ => exact hb
  | isTrue _ => exact ha

private theorem retransmit_timeout_not_r2_state {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (rowI row2 : conn.Conn Bf Rn) (eff : U64)
    (una : rowI.send.una.val ≤ rowI.send.max.val)
    (flight : rowI.send.max.val - rowI.send.una.val ≤ 1073741826)
    (mss : rowI.congestion.mss.val ≤ 65535)
    (cfg : rowI.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                               minimum := 1000#u64, maximum := some 60000#u64 })
    (valid : (RttProofs.config rowI.rtt_config).Valid)
    (bounded : (RttProofs.tcp rowI.rtt).Bounded)
    (floor : 1000 ≤ rowI.rtt.rto.val) (cap : rowI.rtt.rto.val ≤ 60000)
    (notR2 : ¬ TcpLayerTopTimersTickReturnRun.R2Hit rowI eff)
    (run : output.Conn.retransmit_timeout bR bM eR eM rowI eff = ok row2) :
    row2.state = rowI.state := by
  classical
  dsimp only [TcpLayerTopTimersTickReturnRun.R2Hit] at notR2
  obtain ⟨row2', hok2, _, hBackoff⟩ :=
    TcpLayerTopTimersTickRto.retransmit_timeout_spec bR bM eR eM rowI eff
      una flight mss cfg valid bounded floor cap
  obtain rfl := TcpLayerScoreboard.ok_inj (run.symm.trans hok2)
  change row2.incarnation.state = rowI.incarnation.state
  rcases hBackoff notR2 with ⟨_, _, _, _, _, _, _, _, _, waitingShape⟩ | ⟨_, sent⟩
  · rcases waitingShape with ⟨_, afterEq⟩ | ⟨_, _, _, _, _, _, afterEq⟩ <;>
      rw [afterEq] <;> exact ite_incarnation_state rfl rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, afterEq, _⟩ := sent
    rw [afterEq]
    exact ite_incarnation_state rfl rfl

/-- If `Tcp.tick_row_for_take` closes a related `CLOSING` or `LAST-ACK` row,
`ClosingTickCloses row eff` holds. -/
theorem closing_tick_closes_of_closed
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (slot : SlotSome mem s i row)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (tick : Tcp.tick_row_for_take mem s i eff = ok (true, after)) :
    ClosingTickCloses row eff := by
  obtain ⟨_, _, rows, notBefore, dueBefore⟩ := rel.witness
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore slot
  have four : HasFourTuple row.state := by rcases state with h0 | h0 <;> rw [h0] <;> trivial
  have notClosed : row.state ≠ .Closed := by
    rcases state with h0 | h0 <;> rw [h0] <;> exact conn.State.noConfusion
  have notTw : row.state ≠ .TimeWait := by
    rcases state with h0 | h0 <;> rw [h0] <;> exact conn.State.noConfusion
  have twFarFalse : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only i row slot notTw).2
  have notFar : ¬ (eff = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, hfar⟩
    rw [twFarFalse] at hfar
    cases hfar
  have notTwDue : ¬ TcpLayerTopTimersTickReturnRun.TwDue row eff := fun tw => notTw tw.1
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
  have ⟨_, _, _, slotRead⟩ := slot
  rw [slotRead] at read
  obtain rfl := TcpLayerScoreboard.ok_inj read
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
    TcpLayerTopTimersTickCloseRow.tick_premises inv four
  obtain ⟨row', htick, _, _, hwk⟩ := TcpLayerTopTimersTickRto.output_tick_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row eff p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  have bumped := (TcpLayerTopTimersTickHost.output_tick_bumped
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row eff).trans htick
  have wake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val := by
    by_contra notWake
    let row0 : conn.Conn Bf Rn := { row with now := if eff > row.now then eff else row.now }
    have run0 : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row eff row0 := by
      unfold TickRun
      rw [ite_eq_right (fun d => d.elim notWake notFar)]
    have noListen : backToListen row.state row0.state = false := by
      rcases state with h0 | h0 <;> simp [backToListen, row0, h0]
    have spec0 := tick_row_for_take_spec mem s i eff row row0 back readMut run0
    rw [noListen] at spec0
    simp only [Bool.false_eq_true, ↓reduceIte] at spec0
    have closedEq := (Prod.mk.inj (TcpLayerScoreboard.ok_inj (tick.symm.trans spec0))).1
    exact notClosed ((stateClosed_iff row0.state).mp closedEq.symm)
  have run1 : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row eff row' := by
    unfold TickRun
    rw [ite_eq_left (Or.inl wake)]
    exact bumped
  have noListen : backToListen row.state row'.state = false := by
    rcases state with h0 | h0 <;> simp [backToListen, h0]
  have spec1 := tick_row_for_take_spec mem s i eff row row' back readMut run1
  rw [noListen] at spec1
  simp only [Bool.false_eq_true, ↓reduceIte] at spec1
  have row'Closed : row'.state = .Closed :=
    (stateClosed_iff row'.state).mp
      ((Prod.mk.inj (TcpLayerScoreboard.ok_inj (tick.symm.trans spec1))).1.symm)
  refine ⟨wake, ?_⟩
  by_cases idle : (row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row eff
  · exact .inl idle
  · right
    have noIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff :=
      ⟨fun x => idle (.inl x), fun x => idle (.inr x)⟩
    obtain ⟨closedIdle, rowI, hidl, _, hcf⟩ := hwk ⟨wake, notTwDue⟩
    obtain ⟨closedIdle', rowI', hI, hct', hcf'⟩ := TcpLayerTopTimersTickRow.idle_due_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { ({ row with now := if row.now.val < eff.val then eff else row.now } : conn.Conn Bf Rn) with
        owes := true } eff p1 (by simpa [keepAliveDeadline, userTimeoutDeadline] using p10)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj (hidl.symm.trans hI))
    have hcf0 : closedIdle = false := by
      cases hc : closedIdle
      · rfl
      · exfalso
        obtain ⟨hreach, _⟩ := hct' hc
        rcases hreach with ⟨_, hle, hlt, _⟩ | hfar
        · exact noIdle.1 ⟨hle, hlt⟩
        · exact noIdle.2 hfar
    obtain ⟨_, hshape⟩ := hcf' hcf0
    obtain ⟨_, _, _, _, _, _, hIeq⟩ := TcpLayerTopTimersTickCloseR2Row.idle_kept_shape hshape
    obtain ⟨row2, hrow2_spec, _, _, _, _, _, _, _, hrow'⟩ := hcf hcf0
    have row2Closed : row2.state = .Closed := by
      have stEq : row'.state = row2.state := by rw [hrow']
      exact stEq.symm.trans row'Closed
    have rowI_notClosed : rowI.state ≠ .Closed := by
      rw [hIeq]
      exact notClosed
    have retransmitI : rowI.incarnation.timers.retransmit.val ≤ eff.val ∧
        rowI.incarnation.timers.retransmit.val < seq.FAR.val := by
      by_contra notRet
      rw [ite_eq_right notRet] at hrow2_spec
      exact rowI_notClosed (hrow2_spec ▸ row2Closed)
    have retransmit : row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val := by
      simpa [hIeq] using retransmitI
    rw [ite_eq_left retransmitI] at hrow2_spec
    by_cases hold : (decide (rowI.send.max = rowI.send.una) && rowI.incarnation.ecn.timer_hold) = true
    · rw [ite_eq_left hold] at hrow2_spec
      have holdParts := Bool.and_eq_true_iff.mp hold
      have maxEqI : rowI.send.max = rowI.send.una := of_decide_eq_true holdParts.1
      have maxEq : row.send.max = row.send.una := by rwa [hIeq] at maxEqI
      have notOut : ¬ row.send.una.val < row.send.max.val := by
        rw [maxEq]
        exact Nat.lt_irrefl _
      have holdRow : row.ecn.timer_hold = true := by
        have hI := holdParts.2
        rwa [hIeq] at hI
      cases hfh : row.retrans.first_handoff with
      | None =>
        have hfhI : rowI.retrans.first_handoff = .None := by rw [hIeq]; exact hfh
        rw [TcpLayerTopTimersTickRto.tickEcnRelease_no_handoff
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          rowI eff hfhI] at hrow2_spec
        obtain ⟨mask, hmask, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          { rowI with
            incarnation.timers.retransmit := seq.FAR,
            incarnation.ecn.timer_hold := false }
        have sameRow2 := TcpLayerScoreboard.ok_inj (hrow2_spec.symm.trans hmask)
        have stEq : row2.state = rowI.state := by rw [sameRow2]
        exact False.elim (rowI_notClosed (stEq.symm.trans row2Closed))
      | Deferred =>
        have hfhI : rowI.retrans.first_handoff = .Deferred := by rw [hIeq]; exact hfh
        obtain ⟨mask, deadline, hdead, hrel⟩ :=
          TcpLayerTopTimersTickRto.tickEcnRelease_deferred
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            rowI eff hfhI
        rw [hrel] at hrow2_spec
        let ready : conn.Conn Bf Rn := { rowI with
          incarnation.ecn.timer_hold := false,
          incarnation.timers.retransmit := deadline,
          incarnation.cold_mask := mask }
        have dueDead : deadline.val ≤ eff.val ∧ deadline.val < seq.FAR.val := by
          by_contra notDue
          rw [ite_eq_right notDue] at hrow2_spec
          have sameRow2 : row2 = ready := TcpLayerScoreboard.ok_inj hrow2_spec.symm
          have stEq : row2.state = rowI.state := by rw [sameRow2]
          exact rowI_notClosed (stEq.symm.trans row2Closed)
        rw [ite_eq_left dueDead] at hrow2_spec
        have readyNotClosed : ready.state ≠ .Closed := rowI_notClosed
        have hr2Ready : TcpLayerTopTimersTickReturnRun.R2Hit ready eff := by
          by_contra notR2
          have stEq := retransmit_timeout_not_r2_state
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            ready row2 eff
            (by dsimp only [ready]; rw [hIeq]; exact p2)
            (by dsimp only [ready]; rw [hIeq]; exact p3)
            (by dsimp only [ready]; rw [hIeq]; exact p4)
            (by dsimp only [ready]; rw [hIeq]; exact p5)
            (by dsimp only [ready]; rw [hIeq]; exact p6)
            (by dsimp only [ready]; rw [hIeq]; exact p7)
            (by dsimp only [ready]; rw [hIeq]; exact p8)
            (by dsimp only [ready]; rw [hIeq]; exact p9)
            notR2 hrow2_spec
          exact readyNotClosed (stEq.symm.trans row2Closed)
        have hr2 : TcpLayerTopTimersTickReturnRun.R2Hit row eff := by
          change TcpLayerTopTimersTickReturnRun.R2Hit rowI eff at hr2Ready
          rw [hIeq] at hr2Ready
          exact hr2Ready
        have hdeadRow : deadline.val = min (row.retrans.una_since.val + row.rtt.rto.val) seq.FAR.val := by
          rw [hIeq] at hdead
          exact hdead
        have defDead : TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row eff := by
          unfold TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue
          omega
        exact .inr ⟨.inr ⟨⟨⟨notTwDue, wake, noIdle.1, retransmit, notOut, holdRow⟩, hfh⟩, defDead⟩, hr2⟩
    · rw [ite_eq_right hold] at hrow2_spec
      have hr2I : TcpLayerTopTimersTickReturnRun.R2Hit rowI eff := by
        by_contra notR2
        have stEq := retransmit_timeout_not_r2_state
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          rowI row2 eff (by rw [hIeq]; exact p2) (by rw [hIeq]; exact p3) (by rw [hIeq]; exact p4)
          (by rw [hIeq]; exact p5) (by rw [hIeq]; exact p6) (by rw [hIeq]; exact p7)
          (by rw [hIeq]; exact p8) (by rw [hIeq]; exact p9) notR2 hrow2_spec
        exact rowI_notClosed (stEq.symm.trans row2Closed)
      have hr2 : TcpLayerTopTimersTickReturnRun.R2Hit row eff := by rw [hIeq] at hr2I; exact hr2I
      by_cases outstanding : row.send.una.val < row.send.max.val
      · exact .inl ⟨noIdle, retransmit, outstanding, hr2⟩
      · have unaEq : row.send.max = row.send.una :=
          UScalar.eq_of_val_eq (by omega)
        have noHold : row.ecn.timer_hold = false := by
          cases hhold : row.ecn.timer_hold
          · rfl
          · exfalso
            apply hold
            rw [hIeq]
            change (decide (row.send.max = row.send.una) && row.ecn.timer_hold) = true
            simp [unaEq, hhold]
        exact .inr ⟨.inl ⟨notTwDue, wake, noIdle, retransmit, outstanding, noHold⟩, hr2⟩

#print axioms closing_tick_closes_of_closed

/-- Discharges `kept` of `close_arrival_due_full` from
`¬ ClosingTickCloses row (effNow s now)`. -/
theorem closingDue_kept
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (hslot : SlotSome mem s i row)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (notCloses : ¬ ClosingTickCloses row
      (TcpLayerTopTimersChosen.effNow s now)) :
    ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      row1.state = row.state := by
  have harr_eq : arrivalClock s now = TcpLayerTopTimersChosen.effNow s now := rfl
  intro row1 hrun1
  obtain ⟨o, back, hrd, hmut⟩ := laws.rows.1 s.rows i
  have hmut' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i =
      ok (some row, back) := by
    obtain ⟨_, _, _, hr⟩ := hslot
    rw [hrd] at hr
    rw [hmut, TcpLayerArrive.ok_inj hr]
  have hback : backToListen row.state row1.state = false := by
    rcases state with h0 | h0 <;> rw [h0] <;> rfl
  have htk1 := tick_row_for_take_spec mem s i (TcpLayerTopTimersChosen.effNow s now) row row1 back
    hmut' (harr_eq ▸ hrun1)
  rw [hback] at htk1
  simp only [Bool.false_eq_true, ↓reduceIte] at htk1
  have hnot_closed : row1.state ≠ .Closed := by
    intro hcl1
    have hsc : stateClosed row1.state = true := (stateClosed_iff row1.state).mpr hcl1
    rw [hsc] at htk1
    exact notCloses (closing_tick_closes_of_closed rel hslot state htk1)
  let row0 : conn.Conn Bf Rn :=
    { row with now := if arrivalClock s now > row.now then arrivalClock s now else row.now }
  have hrun0 :
      (if (row.timers.wake.val ≤ (arrivalClock s now).val ∧ row.timers.wake.val < seq.FAR.val) ∨
          (arrivalClock s now = seq.FAR ∧ row.incarnation.tw_at_far = true) then
        output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row0 (arrivalClock s now) = ok row1
      else row1 = row0) := hrun1
  split at hrun0
  · obtain ⟨_, -, hRows, -, -⟩ := rel.witness
    have hwf := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot
    have h4t : HasFourTuple row.state := by rcases state with h0 | h0 <;> rw [h0] <;> trivial
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a17, a18, _, _, _, _, _, _,
      _, a26, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
    have hns : row0.incarnation.state ≠ .SynReceived := by
      show row.state ≠ _; rcases state with h0 | h0 <;> rw [h0] <;> intro hh <;> cases hh
    obtain ⟨row', htick, -, -, -, -, -, -, -, -, -, -, -, hst_or⟩ :=
      TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws) row0 (arrivalClock s now)
        hns hwf.2.1 hwf.1 a26.1 a17 a18
    obtain rfl := TcpLayerArrive.ok_inj (hrun0.symm.trans htick)
    rcases hst_or with hcl | ⟨hst_eq, _⟩
    · exact False.elim (hnot_closed hcl)
    · exact hst_eq
  · rw [hrun0]

#print axioms closingDue_kept

/-- Direct discharge of `closingDueSurvive` in
`TcpLayerTopAssemblyDischarges.closeInputs_live` from the existing parameters of
`closeInputs_live`. -/
theorem closingDueSurvive_live
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (unaIssCrossingOffers : ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now }
        inc.agreed inc.proto)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .Closing →
        (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ¬ ClosingTickCloses row
            (TcpLayerTopTimersChosen.effNow s now) →
        ArriveObl mem laws config key s l h now b := by
  intro s l h now b rel _ i row hasFin sel hcl due notCloses
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
  have hkept := closingDue_kept rel hslot (.inl hcl) notCloses
  refine close_arrival_due_full now b rel sel (.inl hcl) due
    (closingDue_tickOut timerTickRecordInputs timerTickDeferredReceipt due)
    hkept
    (TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs closeGoInputs)
    (fun _ row1 hrun1 huna1 L nm inc hm1 => ?_)
    (fun row1 _ L nm inc hm1 => ⟨hm1.settings_reads.2.1, hm1.settings_reads.2.2,
      challengeCountOk L nm row1 inc hm1⟩)
    (fun hla => absurd (hcl.symm.trans hla) conn.State.noConfusion)
  have hst1 : row1.state = .Closing := (hkept row1 hrun1).trans hcl
  have harr1 : arrivalClock ({ s with clock := row1.now } : Tcp M Bf Rn Rw Ow) row1.now = row1.now := by
    unfold arrivalClock
    exact ite_eq_right (Nat.lt_irrefl _)
  have hrow1_eq : ({ row1 with now := arrivalClock ({ s with clock := row1.now } : Tcp M Bf Rn Rw Ow) row1.now } : conn.Conn Bf Rn) = row1 := by
    rw [harr1]
  simpa only [hrow1_eq] using
    unaIssCrossingOffers (s := { s with clock := row1.now }) row1.now row1 L nm inc (.inl hst1) huna1
      (by simpa only [hrow1_eq] using hm1)

#print axioms closingDueSurvive_live

/-- Direct discharge of `lastAckDueSurvive` in
`TcpLayerTopAssemblyDischarges.closeInputs_live` from the existing parameters of
`closeInputs_live` (with `lastAckFinAckedLog` taking `SelectedCloseArrival` and
`ActiveRowInc`). -/
theorem lastAckDueSurvive_live
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (lastAckFinAckedLog : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool),
      TcpTopRel mem laws config key s l h →
      TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .LastAck →
      ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        TcpLayerTopCloseArriveClosingLastAck.DecodedArrival b dg src dst net bytes decoded sg →
        Received (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net))
          (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now).val ∧
          x.bytes = tcpOcts bytes.val ∧
          x.arrival = TcpLayerTopCloseArriveCommon.dgArrival dg net segSpec ∧
          x.d.action = .process ∧
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h → IsPhase3Arrival mem s b →
      ∀ i row hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .LastAck →
        (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
          row.timers.wake < seq.FAR) →
        ¬ ClosingTickCloses row
            (TcpLayerTopTimersChosen.effNow s now) →
        ArriveObl mem laws config key s l h now b := by
  intro s l h now b rel _ i row hasFin sel hla due notCloses
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
  have hkept := closingDue_kept rel hslot (.inr hla) notCloses
  refine close_arrival_due_full now b rel sel (.inr hla) due
    (closingDue_tickOut timerTickRecordInputs timerTickDeferredReceipt due)
    hkept
    (TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs closeGoInputs)
    (fun hcl => absurd (hla.symm.trans hcl) conn.State.noConfusion)
    (fun row1 _ L nm inc hm1 => ⟨hm1.settings_reads.2.1, hm1.settings_reads.2.2,
      challengeCountOk L nm row1 inc hm1⟩)
    (fun _ row1 _ s2 L2 cs inc rel2 sel2 hla1 hclk2 hact dg src dst net bytes decoded sg segSpec harr hrec => ?_)
  have harr2 : arrivalClock s2 (arrivalClock s now) = arrivalClock s now := by
    unfold arrivalClock
    rw [hclk2]
    exact ite_eq_right (Nat.lt_irrefl _)
  simpa only [harr2] using
    lastAckFinAckedLog (arrivalClock s now) b i row1 hasFin rel2 sel2 hla1 cs inc hact
      dg src dst net bytes decoded sg segSpec harr hrec

#print axioms lastAckDueSurvive_live

end Discharges

end TcpLayerTopCloseArriveClosingDueSurvive
