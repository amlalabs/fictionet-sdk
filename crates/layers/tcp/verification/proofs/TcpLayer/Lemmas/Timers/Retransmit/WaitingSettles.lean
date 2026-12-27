import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting

/-! # A retransmission timeout with nothing in flight keeps a settled row settled

`WaitingBackoff` backs the RTO off and re-arms the idle timer. The retransmission timer lies past `now`, and
neither the user timeout nor the keep-alive deadline comes due by it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersTickRow

set_option autoImplicit false

namespace TcpLayerTopTimersTickRto

variable {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The keep-alive deadline is not reached at `now`. -/
abbrev KaQuiet (r : conn.Conn B E) (now : U64) : Prop :=
  ¬ (r.keep_alive_at.val ≤ now.val ∧ r.keep_alive_at.val < seq.FAR.val)

theorem ite_cases {α : Type _} {c : Prop} {_ : Decidable c} {a b : α} (P : α → Prop)
    (h : P (if c then a else b)) : P a ∨ P b := by
  split at h
  exacts [.inl h, .inr h]

theorem not_reached_of_far {x now : U64} (h : x = seq.FAR) :
    ¬ (x.val ≤ now.val ∧ x.val < seq.FAR.val) := by
  rw [h]; exact fun hh => Nat.lt_irrefl _ hh.2

/-- A retransmission deadline `now + RTO` capped at `FAR`, with RTO at least
one second, is not reached at `now`. -/
theorem not_reached_backoff {d now : U64} {rto : Nat} (hlo : 1000 ≤ rto)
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
    (h7 : r'.send.max = r.send.max) (h8 : TcpEffect.undeliveredSince r' = TcpEffect.undeliveredSince r)
    (h9 : r'.keep_alive_ms = r.keep_alive_ms) (h10 : r'.probes_unanswered = r.probes_unanswered)
    (h11 : r'.incarnation.idle_timeout_from = r.incarnation.idle_timeout_from) (h12 : r'.keep_alive_from = r.keep_alive_from)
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

/-- An owed keep-alive has its deadline at `FAR`. -/
theorem keepAliveDeadline_owed (row : conn.Conn B E) :
    keepAliveDeadline ({ row with incarnation.keep_alive_owed := conn.KeepAlive.Owed } :
      conn.Conn B E) = seq.FAR.val := by
  unfold keepAliveDeadline
  simp

/-- The row `WaitingBackoff` re-arms: the retransmission deadline and the
backed-off estimator. -/
private abbrev backed (marked : conn.Conn B E) (deadline : U64) (rtt : fictionet_core.rtt.Tcp) :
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

private theorem arm_idle_ka (r r2 : conn.Conn B E)
    (h : alive.Conn.arm_idle bR bM eR eM r = ok r2)
    (hiss : HasFourTuple r.incarnation.state → r.incarnation.send.iss.val ≤ r.incarnation.send.una.val) :
    r2.keep_alive_at.val = keepAliveDeadline r := by
  obtain ⟨ka, ut, it, wt, h', hka, -⟩ := arm_idle_spec bR bM eR eM r hiss
  rw [h] at h'
  rw [TcpLayerArrive.ok_inj h']
  exact hka

/-- The backoff of a timeout with nothing in flight
(`WaitingBackoff`) on a row `marked` that agrees with
`X` on the fields read here. -/
theorem waiting_settles (marked X row2 : conn.Conn B E) (now : U64)
    (hwait : WaitingBackoff bR bM eR eM marked row2 now)
    (e1 : marked.owes = X.owes) (e2 : marked.now = X.now)
    (e3 : marked.user_timeout_at = X.user_timeout_at) (e4 : marked.idle = X.idle)
    (e5 : marked.state = X.state) (e6 : marked.send = X.send) (e7 : marked.settings = X.settings)
    (e8 : marked.probe_answered = X.probe_answered)
    (e9 : TcpEffect.undeliveredSince marked = TcpEffect.undeliveredSince X)
    (e10 : marked.probes_unanswered = X.probes_unanswered)
    (e11 : marked.incarnation.idle_timeout_from = X.incarnation.idle_timeout_from) (e12 : marked.keep_alive_from = X.keep_alive_from)
    (e13 : marked.rtt.rto = X.rtt.rto) (e14 : marked.keep_alive_at = X.keep_alive_at)
    (handoff : marked.retrans.first_handoff = X.retrans.first_handoff)
    (p1 : HasFourTuple X.state → X.send.iss.val ≤ X.send.una.val)
    (p9 : X.rtt.rto.val ≤ 60000)
    (p10 : X.idle = conn.Idle.On → X.user_timeout_at.val = userTimeoutDeadline X)
    (hnsr : X.incarnation.state ≠ conn.State.SynReceived)
    (closingTimer : TcpEffect.isFinWait2Due marked now = TcpEffect.isFinWait2Due X now) :
    row2.owes = X.owes ∧ row2.now = X.now ∧
    ¬ (row2.timers.retransmit.val ≤ now.val ∧ row2.timers.retransmit.val < seq.FAR.val) ∧
    (¬ (X.user_timeout_at.val ≤ now.val ∧ X.user_timeout_at.val < seq.FAR.val) →
      ¬ (row2.user_timeout_at.val ≤ now.val ∧ row2.user_timeout_at.val < seq.FAR.val)) ∧
    (idleUtAtFar row2 now → idleUtAtFar X now) ∧
    (KaQuiet X now → KaQuiet row2 now) ∧
    TcpEffect.isFinWait2Due row2 now = TcpEffect.isFinWait2Due X now := by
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
    have e9' : TcpEffect.undeliveredSince (backed marked deadline rtt) = TcpEffect.undeliveredSince X := e9
    have hnot_ho : ¬ (TcpEffect.halfOpenPassive X = true ∧ X.incarnation.retrans.retransmissions = 0#u8) :=
      fun ⟨hho, _⟩ => hnsr ((TcpEffect.halfOpenPassive_iff X).mp hho).1
    exact ⟨h1, by rw [← e7]; exact h2, by rw [← e5']; exact h3, by rw [← e5']; exact h4,
      by rw [← e6', ← e8']; exact h5, hnot_ho, waiting ▸ h6,
      by rw [← e7, ← e9']; exact h7⟩
  rcases hidle with ⟨-, rfl⟩ | ⟨hon, ko, ack, ackAt, ka, ut, idl, wk, hko, -, harm, hrow⟩
  · refine ⟨e1, e2, not_reached_backoff hlo hdl, fun quiet => ?_, hfar, fun quiet => ?_, closingTimer⟩
    · rw [← e3] at quiet; exact quiet
    · change ¬ (X.keep_alive_at.val ≤ now.val ∧ X.keep_alive_at.val < seq.FAR.val) at quiet
      rw [← e14] at quiet; exact quiet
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
    have hkav : row2.keep_alive_at.val = keepAliveDeadline input :=
      arm_idle_ka bR bM eR eM input row2 harm hiss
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
    refine ⟨e1, e2, not_reached_backoff hlo hdl, fun quiet reached => quiet ?_, hfar, fun _ reached => ?_, closingTimer⟩
    · have hXv := p10 hXon
      change ut.val = userTimeoutDeadline input at hutv
      change ut.val ≤ now.val ∧ ut.val < seq.FAR.val at reached
      omega
    · change ka.val = keepAliveDeadline input at hkav
      change ka.val ≤ now.val ∧ ka.val < seq.FAR.val at reached
      rw [hkav] at reached
      cases ko with
      | Owed => exact Nat.lt_irrefl _ ((keepAliveDeadline_owed input).symm.trans_lt reached.2)
      | No => exact nomatch hko.mpr reached

#print axioms waiting_settles

end TcpLayerTopTimersTickRto
