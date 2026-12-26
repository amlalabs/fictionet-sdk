import TcpLayer.Lemmas.Timers.Waits
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Tick.Rto

/-! # Phase 3 (close): the second tick of a CLOSING or LAST-ACK arrival

When the wake of a CLOSING or LAST-ACK row is reached at the arrival clock,
the take ticks the row (`Tcp.tick_row_for_take`, `output.rs` `Conn::tick`) and
`arrive_row_with` then ticks the ticked row again at the same clock
(`TcpLayerTopDataGeneralRowWith.rowTick`). The first tick can leave the wake
reached: the persist timer stays at or below the clock when data is unsent and
SND.NXT = SND.UNA (`Conn::tick` clears it only otherwise), which happens in
CLOSING with the FIN queued and after a retransmission timeout rewinds SND.NXT.

`rowTick_after_tick`: when the first tick keeps the row in its state, the
second tick returns the row unchanged. The first tick leaves the row
`Settled` (`tick_settles`): `owes` set, the user timeout, the retransmission
timer and the delayed-ACK timer not reached, a reached persist timer only with
data unsent at SND.NXT = SND.UNA, and the wake settled. A settled CLOSING or
LAST-ACK row at its own clock is a fixed point of `Conn::tick`
(`tick_settled`): the keep-alive deadline is `FAR` outside ESTABLISHED,
CLOSE-WAIT and FIN-WAIT-2, so `idle_due` keeps the row, and every timer branch
keeps its field.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersTickRow

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingTick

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
    ¬ (¬ TcpLayerTopTimersWaits.Waits r ∨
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
    (h7 : r'.send.max = r.send.max) (h8 : r'.retrans.retry_since = r.retrans.retry_since)
    (h9 : r'.keep_alive_ms = r.keep_alive_ms) (h10 : r'.probes_unanswered = r.probes_unanswered)
    (h11 : r'.last_heard = r.last_heard) (h12 : r'.keep_alive_from = r.keep_alive_from)
    (h13 : r.rtt.rto.val ≤ r'.rtt.rto.val)
    (handoff : r'.retrans.first_handoff = r.retrans.first_handoff)
    (hnsr : r.state ≠ .SynReceived) :
    userTimeoutDeadline r ≤ userTimeoutDeadline r' := by
  have hho_r : TcpEffect.halfOpenPassive r = false := by
    unfold TcpEffect.halfOpenPassive TcpEffect.inSynReceived
    cases hs : r.incarnation.state <;> simp [hs] at hnsr ⊢
  have hho_r' : TcpEffect.halfOpenPassive r' = false := by
    unfold TcpEffect.halfOpenPassive TcpEffect.inSynReceived
    have hs' : r'.incarnation.state = r.incarnation.state := h2
    rw [hs']; cases hs : r.incarnation.state <;> simp [hs] at hnsr ⊢
  have waiting : TcpEffect.undelivered r' = TcpEffect.undelivered r := by
    unfold TcpEffect.undelivered
    rw [show r'.incarnation.send.una = r.incarnation.send.una from h3,
      show r'.incarnation.send.max = r.incarnation.send.max from h7,
      show r'.incarnation.retrans.first_handoff = r.incarnation.retrans.first_handoff from handoff]
  unfold userTimeoutDeadline
  rw [waiting, h1, h2, h3, h4, h5, h6, h8, h9, h10, h11, h12, hho_r, hho_r']
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte]
  have wait := Nat.succ_le_succ (min_le_min h13 (le_refl seq.FAR.val))
  split_ifs <;>
    first
    | exact le_rfl
    | exact max_le_max le_rfl (min_le_min (Nat.add_le_add_left wait _) le_rfl)

private theorem closing_timer_guards (row : conn.Conn B E) (now : U64)
    (state : row.state = .Closing ∨ row.state = .LastAck) :
    (¬ (row.incarnation.state = conn.State.TimeWait ∧
      ((row.incarnation.timers.time_wait.val ≤ now.val ∧
        row.incarnation.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true)))) ∧
    TcpEffect.isFinWait2Due row now ≠ true := by
  have other (s : conn.State) (notClosing : s ≠ .Closing) (notLast : s ≠ .LastAck) :
      row.state ≠ s := by
    intro reached
    exact state.elim (fun h => notClosing (reached.symm.trans h)) (fun h => notLast (reached.symm.trans h))
  exact ⟨fun due => other .TimeWait (by intro h; cases h) (by intro h; cases h) due.1,
    TcpEffect.not_fin_wait_2_due_of_state (other .FinWait2 (by intro h; cases h) (by intro h; cases h))⟩

/-! ## A settled row is a fixed point of the tick -/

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
  obtain ⟨row', htick, hearly, _, _, hdue⟩ := spec
  rw [htick]
  obtain ⟨hnotw, noOrphan⟩ := closing_timer_guards row now state
  by_cases hw : TcpEffect.tickWakeDue row now = true
  · obtain ⟨closed, rowI, hidle, hc, hnc⟩ := hdue ⟨hw, hnotw, noOrphan⟩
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
      rcases (hct rfl).1 with (⟨-, hle, hlt, -⟩ | hfar) | hka
      · exact sUt ⟨hle, hlt⟩
      · exact sFar hfar
      · exact TcpLayerTopTimersTickRow.not_keepAliveAbortDue_of_not_eligible (fun hel => by
          rcases state with s | s <;> (change row.incarnation.state = _ at s; rw [s] at hel) <;>
            rcases hel with h | h | h <;> cases h) p10 hka.1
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


/-! ## The retransmission timeout keeps a settled shape -/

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
    (e9 : marked.retrans.retry_since = X.retrans.retry_since)
    (e10 : marked.probes_unanswered = X.probes_unanswered)
    (e11 : marked.last_heard = X.last_heard) (e12 : marked.keep_alive_from = X.keep_alive_from)
    (e13 : marked.rtt.rto = X.rtt.rto)
    (handoff : marked.retrans.first_handoff = X.retrans.first_handoff)
    (p1 : HasFourTuple X.state → X.send.iss.val ≤ X.send.una.val)
    (p9 : X.rtt.rto.val ≤ 60000)
    (p10 : X.idle = conn.Idle.On → X.user_timeout_at.val = userTimeoutDeadline X)
    (hnsr : X.incarnation.state ≠ conn.State.SynReceived) :
    row2.owes = X.owes ∧ row2.now = X.now ∧
    ¬ (row2.timers.retransmit.val ≤ now.val ∧ row2.timers.retransmit.val < seq.FAR.val) ∧
    (¬ (X.user_timeout_at.val ≤ now.val ∧ X.user_timeout_at.val < seq.FAR.val) →
      ¬ (row2.user_timeout_at.val ≤ now.val ∧ row2.user_timeout_at.val < seq.FAR.val)) ∧
    (idleUtAtFar row2 now → idleUtAtFar X now) := by
  obtain ⟨rtt, deadline, -, hrto, hlo, -, -, hdl, hidle⟩ := hwait
  have waiting : TcpEffect.undelivered (backed marked deadline rtt) = TcpEffect.undelivered X := by
    change TcpEffect.undelivered marked = TcpEffect.undelivered X
    unfold TcpEffect.undelivered
    rw [show marked.incarnation.send = X.incarnation.send from e6,
      show marked.incarnation.retrans.first_handoff = X.incarnation.retrans.first_handoff from handoff]
  have hfar : idleUtAtFar (backed marked deadline rtt) now → idleUtAtFar X now := by
    intro h
    unfold idleUtAtFar at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, _, h6, h7⟩ := h
    have e5' : marked.incarnation.state = X.incarnation.state := e5
    have e6' : marked.incarnation.send = X.incarnation.send := e6
    have e8' : marked.incarnation.probe_answered = X.incarnation.probe_answered := e8
    have e9' : marked.incarnation.retrans.retry_since = X.incarnation.retrans.retry_since := e9
    have hnot_ho : ¬ (TcpEffect.halfOpenPassive X = true ∧ X.incarnation.retrans.retransmissions = 0#u8) :=
      fun ⟨hho, _⟩ => hnsr ((TcpEffect.halfOpenPassive_iff X).mp hho).1
    exact ⟨h1, by rw [← e7]; exact h2, by rw [← e5']; exact h3, by rw [← e5']; exact h4,
      by rw [← e6', ← e8']; exact h5, hnot_ho, waiting ▸ h6,
      by rw [← e7, ← e9']; exact h7⟩
  rcases hidle with ⟨-, rfl⟩ | ⟨hon, ko, ack, ackAt, ka, ut, idl, wk, -, -, harm, hrow⟩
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
    let input := { backed marked deadline rtt with
      incarnation.ecn.reduced_until :=
        TcpLayerTier1.waitingFirstReducedUntil marked.send (decide (marked.send.una = marked.send.iss))
      incarnation.congestion.recover := marked.incarnation.send.una
      incarnation.cold_mask := TcpEffect.backoffColdMask marked
      incarnation.send_cold.sack_dups := 0#u8
      incarnation.keep_alive_owed := ko
      incarnation.ack_owed := ack
      incarnation.timers.ack := ackAt }
    have hutv : row2.user_timeout_at.val = userTimeoutDeadline input :=
      arm_idle_ut bR bM eR eM input row2 harm hiss
    have hmono : userTimeoutDeadline X ≤ userTimeoutDeadline input := by
      refine userTimeoutDeadline_mono (hnsr := hnsr) (handoff := handoff) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
    change ut.val = userTimeoutDeadline input at hutv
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
    obtain ⟨-, hclose⟩ := hit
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
          rfl rfl rfl rfl p1 p9 p10' hns
    · rcases ite_cases (fun R : conn.Conn B E => row2 = TcpLayerTopTimersTickRto.halfOpenArmed ({ R with
            incarnation.cold_mask := mask,
            incarnation.resend := resend',
            incarnation.timers := { R.timers with persist := seq.FAR, retransmit := retrans' },
            incarnation.send := { R.send with next := next' },
            incarnation.congestion := c',
            incarnation.rtt := rtt',
            incarnation.karn := { R.karn with active := false },
            incarnation.ecn := { R.ecn with cwr_owed := cwr, reduced_until := red, timer_hold := false },
            incarnation.send_cold := { R.send_cold with
              rxt := X.send.una, prev_loss_start := pls, prev_loss_end := ple,
              sack_resent := 0#u64, ep_seg_budget := 0#u64,
              ep_seg_sent := 0#u64, sack_dups := 0#u8 },
            sacked := { R.sacked with len := 0#usize, dropped := 0#u64 },
            incarnation.cc := { R.cc with cubic := cb' } } : conn.Conn B E)) hrow with hr | hr <;>
        (clear hrow
         have hho_id : ∀ r : conn.Conn B E, r.incarnation.state ≠ .SynReceived →
             TcpLayerTopTimersTickRto.halfOpenArmed r = r := fun r hr_st => by
           unfold TcpLayerTopTimersTickRto.halfOpenArmed
           cases h : TcpEffect.halfOpenPassive r
           · simp
           · exfalso; exact hr_st ((TcpEffect.halfOpenPassive_iff r).mp h).1
         replace hr := hr.trans (hho_id _ hns)
         subst row2
         refine ⟨rfl, rfl, not_reached_backoff hlo hret, fun h => h, fun h => ?_⟩
         obtain ⟨a1, a2, a3, a4, a5, _, a6, a7⟩ := h
         exact ⟨a1, a2, a3, a4, a5, fun ⟨hho', _⟩ => hns ((TcpEffect.halfOpenPassive_iff X).mp hho').1, a6, a7⟩)

#print axioms rto_settles

/-! ## The first tick leaves the row settled -/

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
  obtain ⟨row', htick', _, _, _, hdue⟩ := spec
  obtain rfl := TcpLayerArrive.ok_inj (htick.symm.trans htick')
  obtain ⟨hnotw, noOrphan⟩ := closing_timer_guards row now state
  have hcl : row.incarnation.state ≠ conn.State.Closed := by
    rcases state with s | s <;> (change row.incarnation.state = _ at s; rw [s]; intro h; cases h)
  obtain ⟨closed, rowI, hidle, hc, hnc⟩ := hdue ⟨TcpEffect.tickWakeDue_iff.mpr (Or.inl due), hnotw, noOrphan⟩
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
    obtain ⟨⟨hut0, hfar0, _⟩, hshape⟩ := hcf rfl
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
            · have hns_row : row.incarnation.state ≠ conn.State.SynReceived := by
                rcases state with s | s <;> (change row.incarnation.state = _ at s; rw [s]; intro h; cases h)
              have premX' : TickPremises ({ owed row now with
                  incarnation.ecn := TcpLayerTopTimersTickRto.deferredReleaseEcn (owed row now) deadline now,
                  incarnation.timers.retransmit := deadline,
                  incarnation.cold_mask := mask } : conn.Conn B E) := by
                refine ⟨premX.1, premX.2.1, premX.2.2.1, premX.2.2.2.1, premX.2.2.2.2.1, premX.2.2.2.2.2.1,
                  premX.2.2.2.2.2.2.1, premX.2.2.2.2.2.2.2.1, premX.2.2.2.2.2.2.2.2.1,
                  premX.2.2.2.2.2.2.2.2.2.1, premX.2.2.2.2.2.2.2.2.2.2.1, fun hon => ?_⟩
                have h10 := premX.2.2.2.2.2.2.2.2.2.2.2 hon
                refine ⟨h10.1, ?_⟩
                rw [h10.2]
                have hho1 : TcpEffect.halfOpenPassive ({ owed row now with
                    incarnation.ecn := TcpLayerTopTimersTickRto.deferredReleaseEcn (owed row now) deadline now,
                    incarnation.timers.retransmit := deadline,
                    incarnation.cold_mask := mask } : conn.Conn B E) = false := by
                  cases h : TcpEffect.halfOpenPassive _ with
                  | false => rfl
                  | true => exact absurd ((TcpEffect.halfOpenPassive_iff _).mp h).1 hns_row
                have hho2 : TcpEffect.halfOpenPassive row = false := by
                  cases h : TcpEffect.halfOpenPassive row with
                  | false => rfl
                  | true => exact absurd ((TcpEffect.halfOpenPassive_iff row).mp h).1 hns_row
                simp only [userTimeoutDeadline, owed, conn.Conn.state, conn.Conn.user_timeout_ms,
                  conn.Conn.send, conn.Conn.probe_answered, conn.Conn.retrans,
                  conn.Conn.keep_alive_ms, conn.Conn.probes_unanswered, conn.Conn.last_heard,
                  conn.Conn.keep_alive_from, conn.Conn.rtt, hho1, hho2, Bool.false_eq_true, ↓reduceIte]
                rfl
              obtain ⟨o, n, r, u, f⟩ := rto_settles bR bM eR eM
                ({ owed row now with
                  incarnation.ecn := TcpLayerTopTimersTickRto.deferredReleaseEcn (owed row now) deadline now,
                  incarnation.timers.retransmit := deadline,
                  incarnation.cold_mask := mask } : conn.Conn B E) row2 now premX' state h3 kept2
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
    · change ¬ (at'.val ≤ now.val ∧ at'.val < seq.FAR.val)
      by_cases reached : row2.timers.ack.val ≤ now.val ∧ row2.timers.ack.val < seq.FAR.val
      · rw [ite_eq_left reached] at hack
        exact not_reached_of_far hack.2
      · rw [ite_eq_right reached] at hack
        exact hack.2 ▸ reached
    · change (pt'.val ≤ now.val ∧ pt'.val < seq.FAR.val) → _
      let discard := ¬ TcpLayerTopTimersWaits.Waits row2 ∨
        row2.send.max ≠ row2.send.una ∨ row2.state = .SynSent ∨ row2.state = .SynReceived
      by_cases reached : (row2.timers.persist.val ≤ now.val ∧ row2.timers.persist.val < seq.FAR.val) ∧ discard
      · rw [ite_eq_left reached] at hper
        exact fun due => (not_reached_of_far hper due).elim
      · rw [ite_eq_right reached] at hper
        rw [hper]
        exact fun due shouldDiscard => reached ⟨due, shouldDiscard⟩

#print axioms tick_settles

/-! ## The second tick inside `arrive_row_with` -/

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

end TcpLayerTopCloseArriveClosingTick
