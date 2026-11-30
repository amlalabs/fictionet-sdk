import Quic.Facts.Streams
import Quic.Spec.Machines

section

namespace QuicSpec.Machines
open QuicSpec
/-- Along a run of a machine whose steps never raise `rank`, `rank` never
rises. -/
theorem rank_antitone {σ ε : Type} {step : σ → ε → σ → Prop} {st : Nat → σ}
    {ev : Nat → Option ε} (rank : σ → Nat) (run : Run step st ev)
    (mono : ∀ s e t, step s e t → rank t ≤ rank s) (i : Nat) :
    ∀ d, rank (st (i + d)) ≤ rank (st i)
  | 0 => Nat.le_refl _
  | d + 1 => by
    have ih := rank_antitone rank run mono i d
    have r := run (i + d)
    have : rank (st (i + d + 1)) ≤ rank (st (i + d)) := by
      revert r
      cases ev (i + d) with
      | none => intro r; simp only at r; rw [r]
      | some e => intro r; exact mono _ _ _ r
    rw [← Nat.add_assoc]
    omega

/-- If from every instant with a positive rank the rank later falls below
it, the run reaches rank 0. -/
theorem reaches_zero {σ : Type} {st : Nat → σ} (rank : σ → Nat)
    (progress : ∀ i, 0 < rank (st i) → ∃ j, i ≤ j ∧ rank (st (j + 1)) < rank (st i)) :
    ∃ k, rank (st k) = 0 := by
  have key : ∀ r i, rank (st i) = r → ∃ k, rank (st k) = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro i hi
      by_cases z : r = 0
      · exact ⟨i, hi.trans z⟩
      · obtain ⟨j, -, lt⟩ := progress i (by omega)
        exact ih _ (by omega) (j + 1) rfl
  exact key _ 0 rfl

/-- The step the run takes at an instant where it has an event. -/
theorem Run.step_at {σ ε : Type} {step : σ → ε → σ → Prop} {st : Nat → σ}
    {ev : Nat → Option ε} (run : Run step st ev) {j : Nat} {e : ε} (h : ev j = some e) :
    step (st j) e (st (j + 1)) := by
  have r := run j
  rw [h] at r
  exact r

namespace SendPart
open QuicSpec.Streams
theorem rank_mono : ∀ s e t, SendStep s e t → rank t ≤ rank s := by
  intro s e t h
  cases h <;> decide

theorem rank_zero {s : SendStreamPhase} : rank s = 0 ↔ SendTerminal s := by
  cases s <;> simp [rank, SendTerminal]

theorem after_fin {s t : SendStreamPhase} (h : SendStep s (.sendFrame true) t) :
    t = .dataSent := by
  cases h <;> rfl

theorem after_reset {s t : SendStreamPhase} (h : SendStep s .sendReset t) : t = .resetSent := by
  cases h <;> rfl

theorem after_acked {s t : SendStreamPhase} (h : SendStep s .allAcked t) : t = .dataRecvd := by
  cases h; rfl

theorem after_reset_acked {s t : SendStreamPhase} (h : SendStep s .resetAcked t) :
    t = .resetRecvd := by
  cases h; rfl

/-- RFC 9000 3.1, Figure 2: every sending part that is not in a terminal
state ("Data Recvd" or "Reset Recvd") has a transition. -/
theorem never_stuck (s : SendStreamPhase) (h : ¬ SendTerminal s) :
    ∃ e t, SendStep s e t := by
  cases s with
  | ready => exact ⟨_, _, .readySend⟩
  | send => exact ⟨_, _, .send⟩
  | dataSent => exact ⟨_, _, .acked⟩
  | resetSent => exact ⟨_, _, .resetAcked⟩
  | dataRecvd => exact absurd trivial h
  | resetRecvd => exact absurd trivial h

/-- RFC 9000 3.1: "Data Recvd" and "Reset Recvd" are final: no transition
leaves them. -/
theorem terminal_final {s t : SendStreamPhase} {e : SendEvent} (term : SendTerminal s) :
    ¬ SendStep s e t := fun h => terminal_sends_nothing h term

/-- RFC 9000 3.1: in every run that meets the fairness of `Fair`, the sending
part reaches a terminal state ("Data Recvd" or "Reset Recvd"). -/
theorem finishes {st : Nat → SendStreamPhase} {ev : Nat → Option SendEvent}
    (run : Run SendStep st ev) (fair : Fair st ev) : ∃ k, SendTerminal (st k) := by
  obtain ⟨app, net, resetNet⟩ := fair
  -- A RESET_STREAM in "Reset Sent" is acknowledged later: rank 0 after it.
  have fromReset : ∀ i, st i = .resetSent → ∃ j, i ≤ j ∧ rank (st (j + 1)) = 0 := by
    intro i h
    obtain ⟨j, ij, e⟩ := resetNet i h
    exact ⟨j, ij, by rw [after_reset_acked (run.step_at e)]; rfl⟩
  obtain ⟨k, hk⟩ := reaches_zero (st := st) rank (by
    intro i pos
    cases hs : st i with
    | ready | send =>
      obtain ⟨j, ij, e⟩ := app i (by rw [hs]; simp)
      refine ⟨j, ij, ?_⟩
      rcases e with e | e
      · rw [after_fin (run.step_at e)]; decide
      · rw [after_reset (run.step_at e)]; decide
    | dataSent =>
      obtain ⟨j, ij, e⟩ := net i hs
      rcases e with e | e
      · exact ⟨j, ij, by rw [after_acked (run.step_at e)]; decide⟩
      · obtain ⟨m, jm, z⟩ := fromReset (j + 1) (after_reset (run.step_at e))
        exact ⟨m, by omega, by rw [z]; decide⟩
    | resetSent =>
      obtain ⟨j, ij, z⟩ := fromReset i hs
      exact ⟨j, ij, by rw [z]; decide⟩
    | dataRecvd | resetRecvd => simp [hs, rank] at pos)
  exact ⟨k, rank_zero.mp hk⟩

theorem example_run : Run SendStep exampleStates exampleEvents := by
  intro i
  match i with
  | 0 => exact .readySend
  | 1 => exact .sendFin
  | 2 => exact .acked
  | n + 3 => rfl

theorem example_late (n : Nat) : exampleStates (n + 3) = .dataRecvd := rfl

theorem example_fair : Fair exampleStates exampleEvents := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h
    match i, h with
    | 0, _ | 1, _ => exact ⟨1, by omega, .inl rfl⟩
    | 2, h => simp [exampleStates] at h
    | n + 3, h => simp [example_late] at h
  · intro i h
    match i, h with
    | 2, _ => exact ⟨2, by omega, .inl rfl⟩
    | 0, h | 1, h => simp [exampleStates] at h
    | n + 3, h => simp [example_late] at h
  · intro i h
    match i, h with
    | 0, h | 1, h | 2, h => simp [exampleStates] at h
    | n + 3, h => simp [example_late] at h

/-- The premises of `finishes` can hold, and the run reaches "Data Recvd". -/
theorem example_finishes : exampleStates 3 = .dataRecvd ∧
    ∃ k, SendTerminal (exampleStates k) :=
  ⟨rfl, finishes example_run example_fair⟩

end SendPart
namespace RecvPart
open QuicSpec.Streams
theorem rank_mono : ∀ s e t, RecvStep s e t → rank t ≤ rank s := by
  intro s e t h
  cases h <;> decide

theorem rank_zero {s : RecvStreamPhase} : rank s = 0 ↔ RecvTerminal s := by
  cases s <;> simp [rank, RecvTerminal]

theorem after_fin {s t : RecvStreamPhase} (h : RecvStep s (.streamFrame true) t) :
    t = .sizeKnown := by
  cases h <;> rfl

theorem after_reset {s t : RecvStreamPhase} (h : RecvStep s .resetReceived t) :
    t = .resetRecvd ∨ t = .dataRecvd := by
  cases h <;> simp

theorem after_all {s t : RecvStreamPhase} (h : RecvStep s .allReceived t) : t = .dataRecvd := by
  cases h; rfl

theorem after_read {s t : RecvStreamPhase} (h : RecvStep s .allRead t) : t = .dataRead := by
  cases h; rfl

theorem after_reset_read {s t : RecvStreamPhase} (h : RecvStep s .resetRead t) :
    t = .resetRead := by
  cases h; rfl

/-- RFC 9000 3.2, Figure 3: every receiving part that is not in a terminal
state ("Data Read" or "Reset Read") has a transition. -/
theorem never_stuck (s : RecvStreamPhase) (h : ¬ RecvTerminal s) :
    ∃ e t, RecvStep s e t := by
  cases s with
  | recv => exact ⟨_, _, .recv⟩
  | sizeKnown => exact ⟨_, _, .complete⟩
  | dataRecvd => exact ⟨_, _, .read⟩
  | resetRecvd => exact ⟨_, _, .resetRead⟩
  | dataRead => exact absurd trivial h
  | resetRead => exact absurd trivial h

/-- RFC 9000 3.2: "Data Read" and "Reset Read" are final. -/
theorem terminal_final {s t : RecvStreamPhase} {e : RecvEvent} (term : RecvTerminal s) :
    ¬ RecvStep s e t := by
  intro h
  cases h <;> simp [RecvTerminal] at term

/-- RFC 9000 3.2: in every run that meets the fairness of `Fair`, the
receiving part reaches a terminal state ("Data Read" or "Reset Read"). -/
theorem finishes {st : Nat → RecvStreamPhase} {ev : Nat → Option RecvEvent}
    (run : Run RecvStep st ev) (fair : Fair st ev) : ∃ k, RecvTerminal (st k) := by
  obtain ⟨netFin, netAll, appRead, appReset⟩ := fair
  have fromReset : ∀ i, st i = .resetRecvd → ∃ j, i ≤ j ∧ rank (st (j + 1)) = 0 := by
    intro i h
    obtain ⟨j, ij, e⟩ := appReset i h
    exact ⟨j, ij, by rw [after_reset_read (run.step_at e)]; rfl⟩
  -- Rank 1 ("Data Recvd" or "Reset Recvd") always reaches rank 0.
  have fromOne : ∀ i, rank (st i) = 1 → ∃ j, i ≤ j ∧ rank (st (j + 1)) = 0 := by
    intro i h
    cases hs : st i with
    | resetRecvd => exact fromReset i hs
    | dataRecvd =>
      obtain ⟨j, ij, e⟩ := appRead i hs
      rcases e with e | e
      · exact ⟨j, ij, by rw [after_read (run.step_at e)]; rfl⟩
      · obtain ⟨m, jm, z⟩ := fromReset (j + 1) e
        exact ⟨m, by omega, z⟩
    | _ => simp [hs, rank] at h
  obtain ⟨k, hk⟩ := reaches_zero (st := st) rank (by
    intro i pos
    cases hs : st i with
    | recv =>
      obtain ⟨j, ij, e⟩ := netFin i hs
      refine ⟨j, ij, ?_⟩
      rcases e with e | e
      · rw [after_fin (run.step_at e)]; decide
      · rcases after_reset (run.step_at e) with r | r <;> rw [r] <;> decide
    | sizeKnown =>
      obtain ⟨j, ij, e⟩ := netAll i hs
      refine ⟨j, ij, ?_⟩
      rcases e with e | e
      · rw [after_all (run.step_at e)]; decide
      · rcases after_reset (run.step_at e) with r | r <;> rw [r] <;> decide
    | dataRecvd | resetRecvd =>
      obtain ⟨j, ij, z⟩ := fromOne i (by rw [hs]; rfl)
      exact ⟨j, ij, by rw [z]; decide⟩
    | dataRead | resetRead => simp [hs, rank] at pos)
  exact ⟨k, rank_zero.mp hk⟩

theorem example_run : Run RecvStep exampleStates exampleEvents := by
  intro i
  match i with
  | 0 => exact .recv
  | 1 => exact .fin
  | 2 => exact .complete
  | 3 => exact .read
  | n + 4 => rfl

theorem example_late (n : Nat) : exampleStates (n + 4) = .dataRead := rfl

theorem example_fair : Fair exampleStates exampleEvents := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i h
    match i, h with
    | 0, _ | 1, _ => exact ⟨1, by omega, .inl rfl⟩
    | 2, h | 3, h => simp [exampleStates] at h
    | n + 4, h => simp [example_late] at h
  · intro i h
    match i, h with
    | 2, _ => exact ⟨2, by omega, .inl rfl⟩
    | 0, h | 1, h | 3, h => simp [exampleStates] at h
    | n + 4, h => simp [example_late] at h
  · intro i h
    match i, h with
    | 3, _ => exact ⟨3, by omega, .inl rfl⟩
    | 0, h | 1, h | 2, h => simp [exampleStates] at h
    | n + 4, h => simp [example_late] at h
  · intro i h
    match i, h with
    | 0, h | 1, h | 2, h | 3, h => simp [exampleStates] at h
    | n + 4, h => simp [example_late] at h

/-- The premises of `finishes` can hold, and the run reaches "Data Read". -/
theorem example_finishes : exampleStates 4 = .dataRead ∧
    ∃ k, RecvTerminal (exampleStates k) :=
  ⟨rfl, finishes example_run example_fair⟩

end RecvPart
namespace BidiStream
open QuicSpec.Streams
/-- RFC 9000 3.4: every bidirectional stream that is not done has a step
(`BidiStep`) on the part that is not terminal. -/
theorem never_stuck (b : Bidi) (h : ¬ Done b) : ∃ e c, BidiStep b e c := by
  by_cases s : SendTerminal b.send
  · have r : ¬ RecvTerminal b.recv := fun r => h ⟨s, r⟩
    obtain ⟨e, t, step⟩ := RecvPart.never_stuck _ r
    exact ⟨.inr e, _, .recv step⟩
  · obtain ⟨e, t, step⟩ := SendPart.never_stuck _ s
    exact ⟨.inl e, _, .send step⟩

end BidiStream
namespace Close
open QuicSpec.Connection
/-- Every transition of `CloseStep` moves strictly towards discarding the
state, so no sequence of transitions is longer than three. -/
theorem rank_lt {s t : CloseState} {e : CloseEvent} (h : CloseStep s e t) : rank t < rank s := by
  cases h <;> decide

/-- RFC 9000 10.2: every state but the discarded one has a transition: an
open connection can be closed by sending a CONNECTION_CLOSE, and the closing
and draining states end ("Once its closing or draining state ends"). -/
theorem never_stuck (s : CloseState) (h : s ≠ .discarded) : ∃ e t, CloseStep s e t := by
  cases s with
  | «open» => exact ⟨_, _, .sendClose (frames := [.connectionCloseApp 0 []]) ⟨.connectionCloseApp 0 [], by simp, trivial⟩⟩
  | closing => exact ⟨_, _, .endClosing⟩
  | draining => exact ⟨_, _, .endDraining⟩
  | discarded => exact absurd rfl h

/-- The discarded state is final. -/
theorem discarded_final {e : CloseEvent} {t : CloseState} : ¬ CloseStep .discarded e t := by
  intro h
  cases h

/-- RFC 9000 10.2: "After sending a CONNECTION_CLOSE frame, an endpoint
immediately enters the closing state": sending a packet without a
CONNECTION_CLOSE frame moves an open connection nowhere. -/
theorem no_closing_without_frame {t : CloseState} : ¬ CloseStep .open (.sent [.padding]) t := by
  intro h
  cases h with
  | sendClose close =>
    obtain ⟨f, hf, hc⟩ := close
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    exact hc

/-- RFC 9000 10.1: before the idle timeout has passed, the idle timer
discards nothing. -/
theorem no_idle_close_early {t : CloseState} : ¬ CloseStep .open (.idle (some 10) 0 10) t := by
  intro h
  cases h with
  | idleTimeout expired =>
    obtain ⟨p, hp, lt⟩ := expired
    simp only [Option.some.injEq] at hp
    subst hp
    norm_num at lt

/-- RFC 9000 10.3.1: on a stateless reset an open or closing endpoint enters
the draining period, and no other state. -/
theorem reset_drains {s t : CloseState} (h : CloseStep s .statelessReset t) : t = .draining := by
  cases h <;> rfl

/-- RFC 9000 10.2: once a connection has entered the closing or draining
state, in every run where the closing and draining timers fire, its state is
discarded. -/
theorem finishes {st : Nat → CloseState} {ev : Nat → Option CloseEvent} (run : Run Step st ev)
    (fair : Fair st ev) {i : Nat} (closed : st i ≠ .open) : ∃ k, st k = .discarded := by
  have anti := rank_antitone rank run (fun _ _ _ h => Nat.le_of_lt (rank_lt h))
  -- From instant `i` on, the rank is at most 2, and it falls at every event.
  obtain ⟨k, hk⟩ := reaches_zero (st := fun d => st (i + d)) rank (by
    intro d pos
    have le := anti i d
    have r2 : rank (st i) ≤ 2 := by cases h : st i <;> simp_all [rank]
    have : st (i + d) = .closing ∨ st (i + d) = .draining := by
      cases h : st (i + d) with
      | «open» =>
        rw [h] at le
        have : rank CloseState.open = 3 := rfl
        omega
      | closing => exact .inl rfl
      | draining => exact .inr rfl
      | discarded => simp [h, rank] at pos
    obtain ⟨j, ij, e⟩ := fair (i + d) this
    have s := run.step_at e
    have at_j := anti (i + d) (j - (i + d))
    rw [show i + d + (j - (i + d)) = j by omega] at at_j
    refine ⟨j - i, by omega, ?_⟩
    rw [show i + (j - i + 1) = j + 1 by omega]
    exact Nat.lt_of_lt_of_le (rank_lt s) at_j)
  refine ⟨i + k, ?_⟩
  cases h : st (i + k) <;> simp_all [rank]

theorem example_run : Run Step exampleStates exampleEvents := by
  intro i
  match i with
  | 0 => exact CloseStep.sendClose ⟨.connectionCloseApp 0 [], by simp, trivial⟩
  | 1 => exact CloseStep.endClosing
  | n + 2 => rfl

theorem example_late (n : Nat) : exampleStates (n + 2) = .discarded := rfl

theorem example_fair : Fair exampleStates exampleEvents := by
  intro i h
  match i, h with
  | 1, _ => exact ⟨1, by omega, rfl⟩
  | 0, h => simp [exampleStates] at h
  | n + 2, h => simp [example_late] at h

/-- The premises of `finishes` can hold. -/
theorem example_finishes : ∃ k, exampleStates k = .discarded :=
  finishes example_run example_fair (i := 1) (by simp [exampleStates])

end Close
namespace Congestion
open QuicSpec.Recovery
theorem inv_step {mds minWindow : Nat} {now : Rat} {c d : Controller} {e : CongestionEvent}
    (h : ControllerStep mds minWindow now c e d) (inv : Inv minWindow c) : Inv minWindow d := by
  intro start hs
  cases h with
  | ackSlowStart =>
    obtain ⟨s, hs', le⟩ := inv start hs
    exact ⟨s, hs', by simp only; omega⟩
  | ackAvoidance _ _ _ grow _ =>
    obtain ⟨s, hs', le⟩ := inv start hs
    exact ⟨s, hs', by simp only; omega⟩
  | ackLimited => exact inv start hs
  | ackInRecovery _ floor _ =>
    obtain ⟨s, hs', _⟩ := inv start hs
    refine ⟨s, hs', ?_⟩
    simp only [hs', Option.getD_some] at floor ⊢
    exact floor
  | exitRecovery => simp at hs
  | lossInRecovery => exact inv start hs
  | enterRecovery _ floor _ => exact ⟨_, rfl, floor⟩
  | ecnInRecovery => exact inv start hs
  | ecnEnterRecovery _ floor _ => exact ⟨_, rfl, floor⟩
  | ecnUnvalidated => exact inv start hs
  | persistent => simp at hs

theorem reachable_inv {mds minWindow : Nat} {c : Controller} (h : Reachable mds minWindow c) :
    Inv minWindow c := by
  induction h with
  | initial => intro start hs; simp [Controller.initial] at hs
  | step _ s ih => exact inv_step s ih

/-- RFC 9002 7.3 and 7.6.2: a reachable controller is never stuck: every
event that can reach it (an acknowledgment, a loss, an ECN-CE increase, and
persistent congestion when it is established, 7.6.2), at any time, has a
transition. -/
theorem never_stuck {mds minWindow : Nat} {c : Controller} (reach : Reachable mds minWindow c)
    (now : Rat) (e : CongestionEvent)
    (established : ∀ duration firstRttSample ackedTimes lost,
      e = .persistentCongestion duration firstRttSample ackedTimes lost →
        PersistentCongestionIn duration firstRttSample ackedTimes lost) :
    ∃ d, ControllerStep mds minWindow now c e d := by
  have inv := reachable_inv reach
  cases e with
  | acked t b limited =>
    by_cases ends : c.EndsRecovery t
    · obtain ⟨start, hs, lt⟩ := ends
      exact ⟨_, .exitRecovery hs lt⟩
    by_cases rec : c.InRecovery t
    · obtain ⟨start, hs, _⟩ := rec
      obtain ⟨s, hs', le⟩ := inv start hs
      refine ⟨_, .ackInRecovery (w := c.congestionWindow) ⟨start, hs, ‹_›⟩ ?_ (Nat.le_refl _)⟩
      simpa [hs'] using le
    cases limited with
    | true => exact ⟨_, .ackLimited ends⟩
    | false =>
      by_cases ss : c.SlowStart
      · exact ⟨_, .ackSlowStart rec ends ss⟩
      · exact ⟨_, .ackAvoidance (w := c.congestionWindow) rec ends ss (Nat.le_refl _)
          (by simp)⟩
  | lost t =>
    by_cases rec : c.InRecovery t
    · exact ⟨_, .lossInRecovery rec⟩
    · exact ⟨_, .enterRecovery (w := max (c.congestionWindow / 2) minWindow) rec
        (Nat.le_refl _) (by omega)⟩
  | ecnCe t validated =>
    cases validated with
    | false => exact ⟨_, .ecnUnvalidated⟩
    | true =>
      by_cases rec : c.InRecovery t
      · exact ⟨_, .ecnInRecovery rec⟩
      · exact ⟨_, .ecnEnterRecovery (w := max (c.congestionWindow / 2) minWindow) rec
          (Nat.le_refl _) (by omega)⟩
  | persistentCongestion duration firstRttSample ackedTimes lost =>
    exact ⟨_, .persistent (established _ _ _ _ rfl)⟩

/-- RFC 9002 7.3.2: "A recovery period ends and the sender enters congestion
avoidance when a packet sent during the recovery period is acknowledged."
"The congestion window MUST be set to the reduced value of the slow start
threshold before exiting the recovery period." The acknowledgment that ends
a recovery period leaves the window at the reduced threshold (or the minimum
window, B.6) and the period over. -/
theorem exit_sets_threshold {mds minWindow : Nat} {now t : Rat} {b : Nat} {limited : Bool}
    {c d : Controller} (h : ControllerStep mds minWindow now c (.acked t b limited) d)
    (ends : c.EndsRecovery t) :
    d.congestionWindow = max (c.ssthresh.getD c.congestionWindow) minWindow ∧
      d.recoveryStart = none := by
  cases h with
  | ackSlowStart _ notEnding => exact absurd ends notEnding
  | ackAvoidance _ notEnding => exact absurd ends notEnding
  | ackLimited notEnding => exact absurd ends notEnding
  | ackInRecovery inRecovery =>
    obtain ⟨s, hs, le⟩ := inRecovery
    obtain ⟨s', hs', lt⟩ := ends
    rw [hs] at hs'
    cases hs'
    exact absurd (lt_of_lt_of_le lt le) (lt_irrefl _)
  | exitRecovery => exact ⟨rfl, rfl⟩

/-- A loss detected while not in recovery followed by the acknowledgment of
a packet sent after the loss: with an initial window of 12000 bytes and a
minimum window of 2400, the window is 6000 afterwards, whatever window the
sender chose during the recovery period. -/
theorem loss_then_exit {w d : Controller}
    (h₁ : ControllerStep 1200 2400 5 (Controller.initial 12000) (.lost 4) w)
    (h₂ : ControllerStep 1200 2400 7 w (.acked 6 1200 false) d) :
    d.congestionWindow = 6000 := by
  cases h₁ with
  | lossInRecovery inRecovery =>
    obtain ⟨s, hs, _⟩ := inRecovery
    simp [Controller.initial] at hs
  | enterRecovery =>
    have := (exit_sets_threshold h₂ ⟨5, rfl, by decide⟩).1
    rw [this]
    rfl

end Congestion
namespace Pto
open QuicSpec.Recovery

/-- RFC 9002 6.2.1: the PTO backoff can always move: "When a PTO timer
expires, the PTO backoff MUST be increased". -/
theorem never_stuck (role : Role) (validated : Bool) (n : Nat) :
    ∃ m, PtoCountStep role validated n m :=
  ⟨_, .expire⟩

end Pto
namespace PathValidation
theorem Keeps.refl (s : PathValidationState) : Keeps s s :=
  ⟨id, id, fun _ h => h, fun _ h => h⟩

theorem Keeps.trans {s t u : PathValidationState} (a : Keeps s t) (b : Keeps t u) : Keeps s u :=
  ⟨b.address ∘ a.address, b.mtu ∘ a.mtu, fun d h => b.challenges d (a.challenges d h),
    fun d h => b.expanded d (a.expanded d h)⟩

theorem step_keeps (s : PathValidationState) (e : PathValidationEvent) : Keeps s (s.step e) := by
  cases e with
  | sent d =>
    refine ⟨id, id, fun x hx => ?_, fun x hx => ?_⟩
    · simp [PathValidationState.step, hx]
    · simp only [PathValidationState.step]
      split <;> simp [hx]
  | received size responses =>
    exact ⟨fun h => by simp [PathValidationState.step, h],
      fun h => by simp [PathValidationState.step, h], fun _ h => h, fun _ h => h⟩
  | responseOnOtherPath data =>
    exact ⟨fun h => by simp [PathValidationState.step, h],
      fun h => by simp [PathValidationState.step, h], fun _ h => h, fun _ h => h⟩

theorem fold_keeps (s : PathValidationState) (h : List PathValidationEvent) :
    Keeps s (h.foldl PathValidationState.step s) := by
  induction h generalizing s with
  | nil => exact Keeps.refl s
  | cons e h ih => exact (step_keeps s e).trans (ih _)

theorem step_clear {s : PathValidationState} (e : PathValidationEvent) (h : MtuClear s) :
    MtuClear (s.step e) := by
  intro m
  cases e with
  | sent d =>
    simp only [PathValidationState.step] at m ⊢
    split
    · exact h m
    · simp [m]
  | received size responses =>
    simp only [PathValidationState.step] at m ⊢
    simp [m]
  | responseOnOtherPath data =>
    simp only [PathValidationState.step] at m ⊢
    simp [m]

theorem fold_clear {s : PathValidationState} (h : List PathValidationEvent) (c : MtuClear s) :
    MtuClear (h.foldl PathValidationState.step s) := by
  induction h generalizing s with
  | nil => exact c
  | cons e h ih => exact ih (step_clear e c)

/-- In every history the second validation the MTU rules ask for is due only
while the MTU is not validated. -/
theorem mtu_clear (b : Bool) (h : List PathValidationEvent) :
    MtuClear (pathValidationState b h) :=
  fold_clear h (fun m => by simp at m)

/-- RFC 9000 8.2.3: "Path validation succeeds when a PATH_RESPONSE frame is
received that contains the data that was sent in a previous PATH_CHALLENGE
frame." Over a network that delivers the response: once a challenge `x` was
sent and a response carrying `x` arrives, the address is validated, for the
rest of the history. If the challenge went in a datagram of at least 1200
bytes, the MTU is validated too and no further validation is due (8.2.1). -/
theorem response_validates (b : Bool) (h₁ h₂ h₃ : List PathValidationEvent)
    (d : PathDatagram) (size : Nat) (responses : List Bytes) (x : Bytes)
    (sent : x ∈ d.challengeData) (answered : x ∈ responses) :
    let s := pathValidationState b
      (h₁ ++ PathValidationEvent.sent d :: h₂ ++ PathValidationEvent.received size responses :: h₃)
    s.addressValidated = true ∧
      (1200 ≤ d.len → s.mtuValidated = true ∧ s.needsExpanded = false) := by
  intro s
  let s1 := h₁.foldl PathValidationState.step ⟨0, 0, b, [], [], false, false⟩
  let s2 := s1.step (.sent d)
  let s3 := h₂.foldl PathValidationState.step s2
  let s4 := s3.step (.received size responses)
  have hs : s = h₃.foldl PathValidationState.step s4 := by
    simp only [s, pathValidationState, List.foldl_append, List.foldl_cons, s4, s3, s2, s1]
  have inS2 : x ∈ s2.challenges := by simp [s2, PathValidationState.step, sent]
  have inS3 := (fold_keeps s2 h₂).challenges x inS2
  have av4 : s4.addressValidated = true := by
    simp only [s4, PathValidationState.step, Bool.or_eq_true, List.any_eq_true,
      decide_eq_true_eq]
    exact Or.inr ⟨x, answered, inS3⟩
  have keep := fold_keeps s4 h₃
  refine ⟨hs ▸ keep.address av4, fun big => ?_⟩
  have inE2 : x ∈ s2.expandedChallenges := by
    simp [s2, PathValidationState.step, big, sent]
  have inE3 := (fold_keeps s2 h₂).expanded x inE2
  have mtu4 : s4.mtuValidated = true := by
    simp only [s4, PathValidationState.step, Bool.or_eq_true, List.any_eq_true,
      decide_eq_true_eq]
    exact Or.inr ⟨x, answered, inE3⟩
  have mtu : s.mtuValidated = true := hs ▸ keep.mtu mtu4
  exact ⟨mtu, mtu_clear b _ mtu⟩

/-- The premises of `response_validates` can hold: a server on a new path
receives 400 bytes, sends a 1200-byte datagram with a PATH_CHALLENGE (which
the anti-amplification limit allows), and the PATH_RESPONSE arrives. -/
theorem example_validates :
    let s := pathValidationState false
      ([PathValidationEvent.received 400 []] ++
        PathValidationEvent.sent ⟨true, [ofHex "0001020304050607"], 1200, True⟩ :: [] ++
        PathValidationEvent.received 60 [ofHex "0001020304050607"] :: [])
    s.addressValidated = true ∧ s.mtuValidated = true ∧ s.needsExpanded = false := by
  have := response_validates false [.received 400 []] [] [] ⟨true, [ofHex "0001020304050607"], 1200, True⟩
    60 [ofHex "0001020304050607"] (ofHex "0001020304050607") (by simp) (by simp)
  exact ⟨this.1, this.2 (by decide)⟩

end PathValidation
end QuicSpec.Machines

end
