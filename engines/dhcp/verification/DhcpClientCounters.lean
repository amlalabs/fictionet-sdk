import DhcpClientChain
import DhcpClientStep

/-! # The machine domain is met by every run of realistic length

Owner decision 1: "assuming the clock does not overflow, ...". The
translated client's domain (`ClientWithin`) bounds the clock, the entropy
index and the try count by `LIMIT` (2^62). This file shows, on the spec
side, that only the clock needs an assumption:

* `run_clock`: the clock of a run's end state is the sum of its ticks
  (`ticks`); nothing else moves it.
* `run_counters`: the entropy index grows by at most 10 and the try
  count by at most 5 per action (a transition is a pump of at most two
  timer steps, an operation, and another such pump; `no_three_timers`).
* `run_within`: an action after a run of fewer than 2^62 / 10 actions
  (about 4.6 * 10^17) is in the machine domain exactly when the clock,
  the sum of the run's ticks and the action's own, stays within `LIMIT`
  (about 146 million years of milliseconds). -/

namespace DhcpClient

open DhcpEngineSpec
open DhcpEngineSpec.Interface (tickOf ticks)

/-- `b` draws at most `k` more entropy than `a` and adds at most `j`
tries, with the clock unchanged. -/
def Moves (k j : Nat) (a b : ClientState) : Prop :=
  b.now = a.now ∧ b.entropyIndex ≤ a.entropyIndex + k ∧ b.tries ≤ a.tries + j

theorem Moves.refl (k j : Nat) (a : ClientState) : Moves k j a a :=
  ⟨rfl, by omega, by omega⟩

theorem Moves.trans {k j k' j' : Nat} {a b d : ClientState} (h1 : Moves k j a b)
    (h2 : Moves k' j' b d) : Moves (k + k') (j + j') a d :=
  ⟨h2.1.trans h1.1, by have := h1.2.1; have := h2.2.1; omega,
    by have := h1.2.2; have := h2.2.2; omega⟩

theorem Moves.mono {k j k' j' : Nat} {a b : ClientState} (h : Moves k j a b) (hk : k ≤ k')
    (hj : j ≤ j') : Moves k' j' a b :=
  ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩

theorem TimerEffects.moves {a b : ClientState} (e : TimerEffects a b) : Moves 2 1 a b :=
  ⟨e.now, e.entropy, e.tries⟩

section Pump

variable {c : DhcpEngineSpec.ClientConfig} {r : DhcpEngineSpec.Entropy}

/-- A sound configuration's retransmission delays are positive. -/
theorem retry_pos (hs : c.Sound) : ∀ k w, 0 < c.retry k w := by
  obtain ⟨-, -, -, -, -, ⟨_, _, _, _, _, -, -, -, -, -, hk, -⟩, -⟩ := hs
  exact fun k w => (hk k w).1

/-- A pump is at most two timer steps. -/
theorem pump_moves (hpos : ∀ k w, 0 < c.retry k w) {a b : ClientState}
    (h : ClientPump c r a b) : Moves 4 2 a b := by
  cases h with
  | done => exact Moves.refl _ _ _
  | full => exact Moves.refl _ _ _
  | step h1 hp =>
    have m1 := (timer_effects h1).moves
    cases hp with
    | done => exact m1.mono (by omega) (by omega)
    | full => exact m1.mono (by omega) (by omega)
    | step h2 hp2 =>
      have m2 := (timer_effects h2).moves
      cases hp2 with
      | done => exact m1.trans m2
      | full => exact m1.trans m2
      | step h3 _ => exact (no_three_timers hpos h1 h2 h3).elim

theorem boot_moves (r : DhcpEngineSpec.Entropy) (a : ClientState) (saved : Option Lease) :
    Moves 1 0 a (bootClient r a saved) := by
  unfold bootClient
  cases saved with
  | none => exact ⟨rfl, by simp [restartClient], by simp [restartClient]⟩
  | some l =>
    simp only
    split
    · exact ⟨rfl, by simp [restartClient], by simp [restartClient]⟩
    · exact ⟨rfl, by simp [restartClient], by simp [restartClient]⟩

/-- `boot_moves` from a state `b` with the counters of `a`. -/
theorem boot_moves_of (r : DhcpEngineSpec.Entropy) {a b : ClientState} (hn : b.now = a.now)
    (he : b.entropyIndex = a.entropyIndex) (ht : b.tries = a.tries) (saved : Option Lease) :
    Moves 1 0 a (bootClient r b saved) := by
  have m := boot_moves r b saved
  exact ⟨m.1.trans hn, he ▸ m.2.1, ht ▸ m.2.2⟩

/-- An operation, after its leading pump, moves the counters by at most a
timer step's worth; a tick moves the clock. -/
theorem operation_moves (hpos : ∀ k w, 0 < c.retry k w) {a b : ClientState} {x : ClientAction}
    {o : ClientObservation} (h : ClientOperation c r a x o b) :
    Moves 6 3 { a with now := a.now + tickOf x } b := by
  cases h with
  | tick adv =>
    cases adv with
    | current hp => exact (pump_moves hpos hp).mono (by omega) (by omega)
  | receive hp _ hin =>
    exact ((pump_moves hpos hp).trans (input_effects hin).moves).mono (by omega) (by omega)
  | fullReceive hp _ => exact (pump_moves hpos hp).mono (by omega) (by omega)
  | clear hp _ _ _ =>
    exact ((pump_moves hpos hp).trans (bind_effects _ _ _).moves).mono (by omega) (by omega)
  | conflict hp _ _ _ =>
    exact ((pump_moves hpos hp).trans (decline_effects _ _ _ _).moves).mono (by omega) (by omega)
  | fullProbe hp _ _ _ => exact (pump_moves hpos hp).mono (by omega) (by omega)
  | staleProbe hp _ => exact (pump_moves hpos hp).mono (by omega) (by omega)
  | boot hp _ _ =>
    exact ((pump_moves hpos hp).trans (boot_moves r _ _)).mono (by omega) (by omega)
  | changed hp _ =>
    refine ((pump_moves hpos hp).trans (?_ : Moves 2 1 _ _)).mono (by omega) (by omega)
    exact (boot_moves_of r rfl rfl rfl _).mono (by omega) (by omega)
  | inform hp _ _ _ =>
    refine ((pump_moves hpos hp).trans (?_ : Moves 2 1 _ _)).mono (by omega) (by omega)
    refine ⟨rfl, ?_, ?_⟩ <;>
      simp [startInform, newTransaction, scheduleRetry, emitClient]
  | early hp _ _ _ =>
    refine ((pump_moves hpos hp).trans (?_ : Moves 2 1 _ _)).mono (by omega) (by omega)
    refine ⟨rfl, ?_, ?_⟩ <;>
      simp [beginRenewal, newTransaction, scheduleRenewal, emitClient]
  | release hp _ _ =>
    refine ((pump_moves hpos hp).trans (?_ : Moves 2 1 _ _)).mono (by omega) (by omega)
    exact ⟨rfl, by simp [releaseClient, emitClient], by simp [releaseClient, emitClient]⟩
  | busy hp _ => exact (pump_moves hpos hp).mono (by omega) (by omega)
  | drainEmpty => exact Moves.refl _ _ _
  | drain => exact Moves.refl _ _ _

/-- A transition: at most ten draws and five tries, and the clock moved
by the action's ticks. -/
theorem transition_moves (hpos : ∀ k w, 0 < c.retry k w) {a b : ClientState}
    {x : ClientAction} {o : ClientObservation} (h : ClientTransition c r a x o b) :
    b.now = a.now + tickOf x ∧ b.entropyIndex ≤ a.entropyIndex + 10 ∧ b.tries ≤ a.tries + 5 := by
  obtain ⟨hop, hp⟩ := h
  have m := (operation_moves hpos hop).trans (pump_moves hpos hp)
  exact ⟨m.1, m.2.1, m.2.2⟩

theorem run_sound {acts : List ClientAction} {os : List ClientObservation} {a : ClientState}
    (h : ClientRun c r acts os a) : c.Sound := by
  induction h with
  | nil hs => exact hs
  | append _ _ ih => exact ih

theorem ticks_append (acts : List ClientAction) (x : ClientAction) :
    ticks (acts ++ [x]) = ticks acts + tickOf x := by
  simp [ticks]

/-- The clock of a run's end state is the sum of its ticks. -/
theorem run_clock {acts : List ClientAction} {os : List ClientObservation} {a : ClientState}
    (h : ClientRun c r acts os a) : a.now = ticks acts := by
  have hpos := retry_pos (run_sound h)
  induction h with
  | nil => rfl
  | append _ ht ih =>
    rw [(transition_moves hpos ht).1, ih, ticks_append]

/-- The counters grow with the number of actions. -/
theorem run_counters {acts : List ClientAction} {os : List ClientObservation} {a : ClientState}
    (h : ClientRun c r acts os a) :
    a.entropyIndex ≤ 10 * acts.length ∧ a.tries ≤ 5 * acts.length := by
  have hpos := retry_pos (run_sound h)
  induction h with
  | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | append _ ht ih =>
    obtain ⟨-, he, htr⟩ := transition_moves hpos ht
    obtain ⟨ie, it⟩ := ih
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

end Pump

section Client

variable {B : Type} {c : DhcpEngineSpec.ClientConfig} {r : DhcpEngineSpec.Entropy}

/-- The machine domain after a run shorter than `LIMIT / 10` actions: an
action is in it exactly when the clock, the sum of the run's ticks and
the action's own, stays within `LIMIT`. -/
theorem run_within {acts : List ClientAction} {os : List ClientObservation} {a : ClientState}
    (h : ClientRun c r acts os a) (hn : 10 * acts.length ≤ limit)
    (x : fictionet_engine_dhcp.Action B) :
    ClientWithin a x ↔ ticks acts + (match x with | .Tick ms => ms.val | _ => 0) ≤ limit := by
  have hc := run_clock h
  obtain ⟨he, ht⟩ := run_counters h
  cases x <;> simp only [ClientWithin] <;> omega

end Client

/-- The machine domain in spec terms: the clock after the action, the
entropy index and the try count within `LIMIT`. -/
def SpecWithin (a : ClientState) (x : ClientAction) : Prop :=
  a.now + tickOf x ≤ limit ∧ a.entropyIndex ≤ limit ∧ a.tries ≤ limit

/-- Every action that keeps a run realistic (`Interface.ClientRealistic`)
is in the machine domain. -/
theorem realistic_within {c : ClientConfig} {r : DhcpEngineSpec.Entropy}
    {acts : List ClientAction} {os : List ClientObservation} {a : ClientState}
    (h : ClientRun c r acts os a) (x : ClientAction)
    (hr : Interface.ClientRealistic (acts ++ [x])) : SpecWithin a x := by
  have hc := run_clock h
  obtain ⟨he, ht⟩ := run_counters h
  obtain ⟨hl, hk⟩ := hr
  rw [ticks_append] at hk
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  simp only [SpecWithin, limit]
  omega

end DhcpClient

#print axioms DhcpClient.run_clock
#print axioms DhcpClient.run_counters
#print axioms DhcpClient.run_within
#print axioms DhcpClient.realistic_within
