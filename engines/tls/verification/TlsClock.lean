import TlsQuicInterface
import TlsServerFinishedExample
import TlsPostAuthExample

/-! # The clock stays below 2^64 (decision 1)

Decision 1 (crm/ideas/lane-decisions-20261118.md) and Fable's clock decision
(crm/ideas/tls-a1-alerts-tick-decision-fable-20261118.md): the millisecond
clock is a 64-bit machine integer. `Step.tick` takes
`c.nowMs + elapsed < clockLimit`, and a tick past the limit has no step, so
the engine refuses it and keeps its state. Only a tick moves the clock
(`Step.clock`), so every reachable endpoint and every run state of a
configuration whose start time fits keeps its clock below the limit. RFC
8446 gives the clock no range; section 4.2.11.1 measures ticket age in
milliseconds. -/

namespace TlsEngine

/-! ## Facts that depend only on the clock -/

/-- `P` holds of the state's clock. -/
def ClockHolds (P : Nat → Prop) (c : State) : Prop := P c.nowMs

section Holds

variable {P : Nat → Prop}

theorem ClockHolds.erase {c : State} (h : ClockHolds P c) : ClockHolds P (erase c) := h

theorem ClockHolds.abort {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} (abort : Abort w k cfg c a d effects) (h : ClockHolds P c) :
    ClockHolds P d := by
  rw [abort.erased]
  exact h

theorem ClockHolds.same {c d : State} (same : SameButWrite c d) (h : ClockHolds P c) :
    ClockHolds P d := by
  rw [same]
  exact h

theorem ClockHolds.commit {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} {phase : Phase} (h : ClockHolds P c) :
    ClockHolds P (commitMessage w k cfg c s m phase) := by
  unfold ClockHolds
  rw [commit_nowMs]
  exact h

theorem ClockHolds.consume {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {bytes : Bytes} {effects : List Effect} {work : Nat} (h : ClockHolds P c)
    (consumed : Consume w k cfg c bytes d effects work) : ClockHolds P d := by
  induction consumed with
  | empty c => exact h
  | «prefix» c bytes _ _ => exact h
  | message _ _ _ _ _ _ _ _ _ _ _ _ received _ ih =>
    cases received
    exact ih h.commit
  | malformed _ _ _ _ _ _ _ _ abort => exact ClockHolds.abort abort h
  | unknown _ _ _ _ _ _ _ _ abort => exact ClockHolds.abort abort h
  | rejected _ _ _ _ _ _ _ _ _ _ _ abort => exact ClockHolds.abort abort h
  | boundary _ _ _ _ _ _ _ _ _ _ _ abort => exact ClockHolds.abort abort h
  | optional _ _ _ _ _ _ _ _ _ _ _ abort => exact ClockHolds.abort abort h

theorem ClockHolds.deliver {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    (h : ClockHolds P c) (delivered : Deliver w k cfg c kind bytes d effects) : ClockHolds P d := by
  cases delivered
  case handshake =>
    rename_i consumed
    exact h.consume consumed
  case fatal => exact h.erase
  case rejected => exact ClockHolds.abort (by assumption) h
  case canceledRejected => exact ClockHolds.abort (by assumption) h
  all_goals exact h

theorem ClockHolds.bumpRead {cfg : Config} {c : State} (h : ClockHolds P c) :
    ClockHolds P (bumpRead cfg c) := by
  unfold TlsEngine.bumpRead
  split <;> exact h

theorem ClockHolds.receiveRecord {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {r : TLSPlaintext} {effects : List Effect} (h : ClockHolds P c)
    (received : ReceiveRecord w k cfg c r d effects) : ClockHolds P d := by
  cases received
  case plain =>
    rename_i delivered
    exact h.deliver delivered
  case encrypted =>
    rename_i delivered
    exact ClockHolds.deliver (ClockHolds.bumpRead (cfg := cfg) (c := { c with earlySkipEnded := true }) h)
      delivered
  case badHeader => exact ClockHolds.abort (by assumption) h
  case badMac => exact ClockHolds.abort (by assumption) h
  case badInner => exact ClockHolds.abort (by assumption) h
  case skipExceeded => exact ClockHolds.abort (by assumption) h
  case exhausted => exact ClockHolds.abort (by assumption) h
  all_goals exact h

theorem ClockHolds.localFlight {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} (h : ClockHolds P c)
    (flight : LocalFlight w k cfg c messages d effects) : ClockHolds P d := by
  induction flight with
  | last => exact h.commit
  | more _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih h.commit

/-- Every step but a tick keeps the clock. -/
theorem ClockHolds.step {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {input : Input} {effects : List Effect} (h : ClockHolds P c)
    (notTick : ∀ elapsed, input ≠ .tick elapsed)
    (step : Step w k cfg c input d effects) : ClockHolds P d := by
  cases step
  case receive =>
    rename_i received
    exact h.receiveRecord received
  case malformedRecord => exact ClockHolds.abort (by assumption) h
  case send =>
    rename_i chunks _ _ emit
    exact emit.preserve _ (fun _ _ h => h) (h.same chunks.same).commit
  case sendFlight =>
    rename_i planned sent _ _ _ _ _ _ flight _ _ _ emit
    have same : SameButWrite planned (sentFlight c planned sent) := rfl
    exact emit.preserve _ (fun _ _ h => h) ((h.localFlight flight).same same)
  case abortNegotiation => exact ClockHolds.abort (by assumption) h
  case invalidSelectedBinder => exact ClockHolds.abort (by assumption) h
  case invalidSelectedBinderFlight => exact ClockHolds.abort (by assumption) h
  case application =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := h.same record.same
    exact after
  case earlyApplication =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := h.same record.same
    exact after
  case close =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := h.same record.same
    exact after
  case cancelClose =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := h.same record.same
    exact after
  case cancel =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := h.same record.same
    exact after
  case truncatedEnd => exact h.erase
  case transportFailure => exact h.erase
  case internalFailure => exact ClockHolds.abort (by assumption) h
  case tick elapsed _ => exact absurd rfl (notTick elapsed)
  all_goals exact h

end Holds

/-! ## Steps and the clock -/

section Steps

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- Only a tick moves the clock, by exactly its elapsed time. -/
theorem Step.clock {c d : State} {input : Input} {effects : List Effect}
    (step : Step w k cfg c input d effects) : d.nowMs = c.nowMs + input.elapsed := by
  by_cases tick : ∃ elapsed, input = .tick elapsed
  · obtain ⟨elapsed, rfl⟩ := tick
    cases step
    rfl
  · have notTick : ∀ elapsed, input ≠ .tick elapsed := fun e h => tick ⟨e, h⟩
    have same : ClockHolds (· = c.nowMs) d := ClockHolds.step (P := (· = c.nowMs)) rfl notTick step
    have zero : input.elapsed = 0 := by
      cases input <;> first | rfl | exact absurd rfl (notTick _)
    rw [zero, Nat.add_zero]
    exact same

/-- A tick is taken exactly when the clock stays in range. A tick that would
pass `clockLimit` has no step: the engine refuses it and keeps its state. -/
theorem Step.tick_iff {c : State} {elapsed : Nat} :
    (∃ d effects, Step w k cfg c (.tick elapsed) d effects) ↔ c.nowMs + elapsed < clockLimit := by
  constructor
  · rintro ⟨d, effects, step⟩
    cases step
    assumption
  · intro fits
    exact ⟨_, _, Step.tick c elapsed fits⟩

/-- Every state a step reaches has its clock in range, when the state
before it did. -/
theorem Step.clock_lt {c d : State} {input : Input} {effects : List Effect}
    (step : Step w k cfg c input d effects) (before : c.nowMs < clockLimit) :
    d.nowMs < clockLimit := by
  cases input
  case tick elapsed =>
    rw [step.clock]
    exact Step.tick_iff.mp ⟨d, effects, step⟩
  all_goals
    rw [step.clock]
    exact before

/-- A configuration that starts its clock at 0, has no early-data skip
budget, and whose PSKs allow no early data fits the machine limits. -/
theorem Config.fits_of_zero {cfg : Config} (zero : cfg.startTimeMs = 0)
    (skip : cfg.earlySkipLimit = 0) (early : ∀ p ∈ cfg.psks, p.earlyLimit = 0) : cfg.Fits :=
  ⟨by rw [zero]; unfold clockLimit; omega, by rw [skip]; unfold counterLimit; omega,
    fun p mem => by rw [early p mem]; unfold counterLimit; omega⟩

/-- Decision 1: a reachable endpoint's clock is below 2^64. -/
theorem reachable_clock (fits : cfg.Fits) {e : Endpoint} (reach : Reachable w k cfg e) :
    e.connection.nowMs < clockLimit := by
  induction reach with
  | initial => exact fits.startTime
  | step _ transition ih =>
    cases transition with
    | input c d pending effects value step _ => exact step.clock_lt ih
    | drain => exact ih
    | empty => exact ih

/-- Every state of a run is below the clock limit. -/
theorem Run.clock (r : Run w k cfg) (fits : cfg.Fits) (n : Nat) :
    (r.states n).nowMs < clockLimit := by
  induction n with
  | zero => rw [r.initial]; exact fits.startTime
  | succ n ih => exact (r.step n).clock_lt ih

/-- The clock is the start time plus the ticks taken. -/
theorem Run.clock_eq (r : Run w k cfg) (n : Nat) :
    (r.states n).nowMs = cfg.startTimeMs + ((List.range n).map fun i => (r.inputs i).elapsed).sum := by
  induction n with
  | zero => rw [r.initial]; simp
  | succ n ih =>
    rw [(r.step n).clock, ih, List.range_succ, List.map_append, List.sum_append]
    simp [Nat.add_assoc]

/-- QUIC mode: no event moves the TLS clock. -/
theorem EventStep.clock {c d : State} {e : QuicEvent} (step : EventStep w k cfg c e d) :
    d.nowMs = c.nowMs := by
  cases step
  case sent => exact commit_nowMs ..
  case took => exact commit_nowMs ..
  case refused => rfl
  case aborted => rfl
  case secret => rfl

/-- QUIC mode: every state of a walk from a fresh state keeps the fresh
state's clock, which is below the limit. -/
theorem Walk.clock {states : List State} {events : List QuicEvent}
    (walk : Walk w k cfg states events) {c0 : State} (start : states[0]? = some c0)
    (fresh : FreshState c0) : ∀ c ∈ states, c.nowMs < clockLimit := by
  obtain ⟨now, shares, counter, fits, rfl⟩ := fresh
  have each : ∀ (i : Nat) (c : State), states[i]? = some c → c.nowMs = now := by
    intro i
    induction i with
    | zero =>
      intro c hc
      rw [start] at hc
      cases hc
      rfl
    | succ i ih =>
      intro d hd
      have lt : i < events.length := by
        have := (List.getElem?_eq_some_iff.mp hd).1
        have len := walk.1
        omega
      obtain ⟨e, he⟩ : ∃ e, events[i]? = some e := ⟨events[i], List.getElem?_eq_getElem lt⟩
      obtain ⟨c, d', hc, hd', step⟩ := walk.2 i e he
      rw [hd] at hd'
      cases hd'
      rw [step.clock]
      exact ih c hc
  intro c mem
  obtain ⟨i, hi⟩ := List.getElem?_of_mem mem
  rw [each i c hi]
  exact fits

end Steps

/-! ## Witnesses -/

section Witnesses

open HandshakeExample

theorem config_fits : config.Fits := Config.fits_of_zero rfl rfl (by simp [config])
theorem pskConfig_fits : pskConfig.Fits :=
  Config.fits_of_zero rfl rfl (by simp [pskConfig, externalPsk])
theorem certConfig_fits : certConfig.Fits :=
  Config.fits_of_zero rfl rfl (by simp [certConfig, serverConfig, config])
theorem postConfig_fits : postConfig.Fits :=
  Config.fits_of_zero rfl rfl (by simp [postConfig, config])

/-- The horizon: 584 million years of milliseconds fit below the limit. -/
example : 584000000 * (365 * 24 * 60 * 60 * 1000) < clockLimit := by decide

/-- Taken and refused, on the connected state of a PSK handshake that
received the client's Finished (`ticketFinishedRun`, clock 0): a tick to the
last millisecond is a step; from there a tick of 1 has no step and a tick of
0 has one. -/
theorem connected_tick_limit :
    (∃ d effects, Step ticketCodec crypto pskConfig (ticketFinishedRun.states 6)
      (.tick (clockLimit - 1)) d effects) ∧
    ∀ d effects, Step ticketCodec crypto pskConfig (ticketFinishedRun.states 6)
      (.tick (clockLimit - 1)) d effects →
      (¬ ∃ d' effects', Step ticketCodec crypto pskConfig d (.tick 1) d' effects') ∧
      (∃ d' effects', Step ticketCodec crypto pskConfig d (.tick 0) d' effects') := by
  have zero : (ticketFinishedRun.states 6).nowMs = 0 := by
    show pskConnected.nowMs = 0
    set_option linter.unusedSimpArgs false in
    simp [pskConnected, pskRead, pskTicketed, pskFinished, pskExtended, pskAnswered, pskHeard,
      serverStart, serverConfig, config, pskConfig, commit_nowMs, bumpWrite_nowMs, bumpRead_nowMs]
  have room : clockLimit - 1 < clockLimit := by unfold clockLimit; omega
  refine ⟨Step.tick_iff.mpr (by rw [zero]; simpa using room), fun d effects step => ?_⟩
  have at_ : d.nowMs = clockLimit - 1 := by rw [step.clock, zero]; rfl
  refine ⟨fun taken => ?_, Step.tick_iff.mpr (by rw [at_]; simpa using room)⟩
  have := Step.tick_iff.mp taken
  rw [at_] at this
  unfold clockLimit at this
  omega

end Witnesses

#print axioms Step.clock
#print axioms Step.tick_iff
#print axioms reachable_clock
#print axioms Run.clock
#print axioms Run.clock_eq
#print axioms EventStep.clock
#print axioms Walk.clock
#print axioms connected_tick_limit

end TlsEngine
