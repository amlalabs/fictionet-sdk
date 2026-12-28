import TcpLayer.Effect.Output.Tick
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Output.ProbeStep
import TcpLayer.Lemmas.Timers.Quiet.OfferNoneOwed
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc.Spec

/-! # The tail of `Conn::tick` leaves a quiet row

After the retransmission step of `tick`, the tail takes the delayed ACK that is due, serves the
persist timer and settles the timers. `tick_tail_quiet`: when the other timers lie past `now`,
no timer of the row the tail leaves is due at `now`, except the persist timer of a row with
something to send. A probe of the closed window sets the persist timer one RTO from `now`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersDeferred
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersQuiet

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- A timer not reached at `now` runs out later, if it is set or `now` is before `FAR`. -/
theorem later_of_not_reached {t now : U64} (hr : seq.reached t now = ok false) :
    (t ≠ seq.FAR → now.val < t.val) ∧ (now.val < seq.FAR.val → now.val < t.val) := by
  rw [TcpLayerTier1.reached_eq_le_lt] at hr
  have hf := ok_inj hr
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UScalar.le_equiv, UScalar.lt_equiv] at hf
  have hle : t.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
  refine ⟨fun hne => ?_, fun hlt => ?_⟩
  · rcases hf with h1 | h2
    · omega
    · exfalso; exact hne (UScalar.eq_of_val_eq (by omega))
  · rcases hf with h1 | h2 <;> omega

/-- A row whose timers are the settled `t` is quiet when each timer of `t` lies past `now`. -/
private theorem quiet_of_settle {out : conn.Conn B E} {t : conn.Timers} {now : U64}
    (settle : conn.Timers.settle t = ok out.incarnation.timers)
    (ack : t.ack ≠ seq.FAR → now.val < t.ack.val)
    (others : now.val < seq.FAR.val →
      now.val < t.retransmit.val ∧ now.val < t.time_wait.val ∧ now.val < t.idle.val ∧
      (now.val < t.persist.val ∨
        (out.owes = true ∧ out.reset = conn.Reset.None ∧
          (out.incarnation.state = .Established ∨ out.incarnation.state = .FinWait1 ∨
            out.incarnation.state = .FinWait2 ∨ out.incarnation.state = .CloseWait ∨
            out.incarnation.state = .Closing ∨ out.incarnation.state = .LastAck) ∧
          ∃ u, conn.Conn.unsent iR iM eR eM out = ok u ∧ TcpEffect.waitsWith out u = true)))
    (floor : HasFourTuple out.incarnation.state → 1000 ≤ out.incarnation.rtt.rto.val)
    (mss : HasFourTuple out.incarnation.state →
      out.incarnation.agreed.send_mss.val +
        (match out.incarnation.agreed.stamps with | .On => 12 | .Off => 0) + 20 ≤ 65515)
    (reset : out.incarnation.state ≠ .Closed → out.reset = conn.Reset.None) (waits : WaitsOpen out) :
    RowTickedQuiet iR iM eR eM now out := by
  obtain ⟨timers, wake⟩ := TcpEffect.settle_wake _ _ settle
  have ackEq : out.incarnation.timers.ack = t.ack := congrArg (·.ack) timers
  have retransmitEq : out.incarnation.timers.retransmit = t.retransmit := congrArg (·.retransmit) timers
  have timeWaitEq : out.incarnation.timers.time_wait = t.time_wait := congrArg (·.time_wait) timers
  have persistEq : out.incarnation.timers.persist = t.persist := congrArg (·.persist) timers
  have idleEq : out.incarnation.timers.idle = t.idle := congrArg (·.idle) timers
  unfold RowTickedQuiet
  rw [ackEq, retransmitEq, timeWaitEq, persistEq, idleEq]
  refine ⟨fun _ => ack, fun before => ?_, floor, mss, reset, wake, waits⟩
  obtain ⟨retransmit, timeWait, idle, persist⟩ := others before
  refine ⟨retransmit, ?_, timeWait, idle, persist⟩
  by_cases far : t.ack = seq.FAR
  · rw [far]; exact before
  · exact ack far

theorem tick_tail_quiet {self2 out : conn.Conn B E} {now : U64}
    (run : TcpEffect.TickTailRun iR iM eR eM self2 now out)
    (later : now.val < seq.FAR.val →
      now.val < self2.incarnation.timers.retransmit.val ∧
      now.val < self2.incarnation.timers.time_wait.val ∧
      now.val < self2.incarnation.timers.idle.val)
    (floor : HasFourTuple self2.incarnation.state → 1000 ≤ self2.incarnation.rtt.rto.val)
    (mss : HasFourTuple self2.incarnation.state →
      self2.incarnation.agreed.send_mss.val +
        (match self2.incarnation.agreed.stamps with | .On => 12 | .Off => 0) + 20 ≤ 65515)
    (reset : self2.incarnation.state ≠ .Closed → self2.reset = conn.Reset.None)
    (persist : self2.incarnation.timers.persist = seq.FAR ∨
      (HasFourTuple self2.incarnation.state ∧ self2.owes = true ∧
        (self2.incarnation.state = .TimeWait → ∀ u, conn.Conn.unsent iR iM eR eM self2 = ok u →
          TcpEffect.waitsWith self2 u = false)))
    (waits : WaitsOpen self2) :
    RowTickedQuiet iR iM eR eM now out := by
  have ackLater : ∀ {ackDue : Bool}, seq.reached self2.incarnation.timers.ack now = ok ackDue →
      TcpEffect.tickAckTimer self2 ackDue ≠ seq.FAR →
        now.val < (TcpEffect.tickAckTimer self2 ackDue).val := by
    intro ackDue due set
    cases ackDue with
    | true => exact absurd rfl set
    | false => exact (later_of_not_reached due).1 set
  have ran : seq.reached self2.incarnation.timers.persist now = ok true →
      HasFourTuple self2.incarnation.state ∧ self2.owes = true ∧
        (self2.incarnation.state = .TimeWait → ∀ u, conn.Conn.unsent iR iM eR eM self2 = ok u →
          TcpEffect.waitsWith self2 u = false) := by
    intro due
    refine persist.resolve_left fun far => ?_
    have reached := (TcpLayerTier1.reached_iff _ now true due).1 rfl
    rw [far] at reached
    omega
  cases run with
  | not_due ackRun notDue settle =>
    exact quiet_of_settle settle (ackLater ackRun)
      (fun before => ⟨(later before).1, (later before).2.1, (later before).2.2,
        Or.inl ((later_of_not_reached notDue).2 before)⟩) floor mss reset ⟨waits.closed, waits.opened⟩
  | @persist_due ackDue unsent settled ackRun due _ unsentRun settle =>
    obtain ⟨four, owes, quietTw⟩ := ran due
    refine quiet_of_settle settle (ackLater ackRun)
      (fun before => ⟨(later before).1, (later before).2.1, (later before).2.2, ?_⟩) floor mss reset
      ⟨waits.closed, waits.opened⟩
    cases stops : ((!TcpEffect.waitsWith self2 unsent ||
        (self2.incarnation.send.max != self2.incarnation.send.una)) ||
          TcpEffect.tickSynState self2.incarnation.state) with
    | true =>
      have far : TcpEffect.tickPersistTimer self2 true unsent = seq.FAR := by
        unfold TcpEffect.tickPersistTimer
        simp only [Bool.true_and, stops, ↓reduceIte]
      left
      dsimp only
      rw [far]
      exact before
    | false =>
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at stops
      obtain ⟨⟨some_, _⟩, noSyn⟩ := stops
      have notTw : self2.incarnation.state ≠ .TimeWait := fun tw =>
        Bool.noConfusion ((quietTw tw unsent unsentRun).symm.trans some_)
      refine Or.inr ⟨owes, reset (fun closed => by rw [closed] at four; exact four), ?_,
        unsent, unsentRun, some_⟩
      change self2.incarnation.state = _ ∨ self2.incarnation.state = _ ∨
        self2.incarnation.state = _ ∨ self2.incarnation.state = _ ∨
        self2.incarnation.state = _ ∨ self2.incarnation.state = _
      cases state : self2.incarnation.state <;>
        simp_all [HasFourTuple, TcpEffect.tickSynState]
  | @probing ackDue _ ackRun due probes tail =>
    obtain ⟨four, _⟩ := ran due
    cases tail with
    | early _ early =>
      exact quiet_of_settle (TcpEffect.settle_eq _) (ackLater ackRun) (fun before => ⟨(later before).1, (later before).2.1,
        (later before).2.2, Or.inl (by
          have ahead := TcpEffect.probeTimed_later probes early
          have far := seq.FAR_val_max
          change now.val < (TcpEffect.probeAt _).val
          omega)⟩) floor mss reset ⟨waits.closed, waits.opened⟩
    | owed _ timeout =>
      obtain ⟨ended, _⟩ | ⟨_, _, rfl⟩ := TcpEffect.probe_timeout_cases probes timeout
      · cases ended
      have rto : 1000 ≤ self2.incarnation.rtt.rto.val := floor four
      exact quiet_of_settle (TcpEffect.settle_eq _) (fun set => absurd rfl set) (fun before => ⟨(later before).1,
        (later before).2.1, (later before).2.2, Or.inl (by
          have again := TcpEffect.probeAgainAt_later self2 now (by omega)
          have far := (TcpEffect.probeAgainAt self2 now).hBounds
          change now.val < (TcpEffect.probeAgainAt self2 now).val
          omega)⟩) floor mss reset
        ⟨fun closed => absurd (closed ▸ four : HasFourTuple .Closed) id, waits.opened⟩
    | ended _ timeout =>
      obtain ⟨_, _, ended⟩ | ⟨goesOn, _⟩ := TcpEffect.probe_timeout_cases probes timeout
      swap
      · cases goesOn
      cases ended with
      | listen _ _ synRcvd _ listen =>
        obtain ⟨_, after, _, listenRun, shape, _⟩ :=
          TcpLayerTopTimersTickRto.passive_back_to_listen_spec iR iM eR eM
            (TcpLayerRetransmitTimeout.advised (TcpEffect.tickAcked self2 ackDue))
        rw [listenRun] at listen
        obtain rfl := ok_inj listen
        have received : self2.incarnation.state = .SynReceived := synRcvd
        rw [shape]
        exact rowTickedQuiet_of_no_timers id rfl
          (fun _ => reset (by rw [received]; exact conn.State.noConfusion))
          (.of_idle (by nofun) (not_waits rfl rfl))
      | close _ _ _ _ _ _ _ closeRow =>
        obtain ⟨_, after, _, closed, shape, _⟩ :=
          TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM _
        rw [closed] at closeRow
        obtain rfl := ok_inj closeRow
        rw [shape]
        exact rowTickedQuiet_of_closed rfl rfl (waitsOpen_closedRow _ _)

end TcpLayerTopTimersQuiet
