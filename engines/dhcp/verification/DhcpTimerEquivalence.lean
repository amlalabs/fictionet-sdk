module
public import DhcpEngineSpec.ClientCapacity
@[expose] public section

/-!
# The DHCP retransmission schedule before it used the shared one

`DhcpEngineSpec.recommendedBackoff` is now the shared
`TimersSpec.Dhcp.retransmitDelay` (core's `timers-spec`) at a 4 s first delay
on the millisecond clock. The definition it had before is kept here,
unchanged, under `DhcpEngineSpec.Before`, with a proof that it equals its
replacement on every input. Nothing else imports this file.

Kept separate: `BackoffSound`, the engine's reading of the RFC 2131 section
4.1 MUST ("a retransmission strategy that incorporates a randomized
exponential backoff algorithm"), and the shared
`TimersSpec.RandomizedExponentialBackoff` are different propositions. The RFC
gives only an example (4, 8, 16, 32, 64 seconds, each randomized by one
second), not a definition, and the two specifications read it differently:

* `BackoffSound` keeps every delay within a fixed radius of a capped
  exponential with any growth factor above one, requires the mean delay to
  grow whenever the center does, and requires dependence on the draw at
  every retry. A delay depends only on the retry count and its own draw.
* `RandomizedExponentialBackoff` requires every delay to be at least an
  exponential with growth at least three halves, or at least a level twice
  every first delay (Fictionet's `GrowthProfileOk`), with no upper bound,
  and dependence on the draws somewhere. A delay may depend on every earlier
  draw.

Each asks for something the other does not. `BackoffSound` bounds every
delay near a capped exponential and needs randomness at every retry; the
shared profile has neither requirement. The shared profile needs the delays
to reach at least twice every first delay; `BackoffSound` allows a cap
closer to the first delay. Replacing either by name would change which
strategies the engine accepts. The bridge is the schedule both are about:
`recommended_randomized` and `ClientCapacity.recommended_sound` show the
engine's default strategy meets both.
-/

namespace DhcpEngineSpec.Before

open DhcpEngineSpec

/-- `recommendedBackoff` as it was. -/
def recommendedBackoff (attempt : Nat) (draw : Fin 2001) : Nat :=
  retryCenter attempt - 1000 + draw.val

end DhcpEngineSpec.Before

namespace DhcpEngineSpec.TimerEquivalence

open DhcpEngineSpec

theorem recommendedBackoff_eq (attempt : Nat) (draw : Fin 2001) :
    Before.recommendedBackoff attempt draw = recommendedBackoff attempt draw :=
  (DhcpEngineSpec.recommendedBackoff_eq attempt draw).symm

/-- The engine's recommended strategy as a shared retransmission strategy:
retransmission `k` uses the latest draw. -/
def recommendedStrategy : TimersSpec.RetransmissionStrategy (Fin 2001)
  | [] => 0
  | draw :: earlier => recommendedBackoff earlier.length draw

theorem recommendedStrategy_eq :
    recommendedStrategy = TimersSpec.Dhcp.retransmitStrategy TimersSpec.TickRate.millisecond
      TimersSpec.Dhcp.ethernetFirstDelayMs := by
  funext history
  cases history <;> rfl

/-- Bridge: the engine's default strategy meets the shared randomized
exponential backoff profile (it meets `BackoffSound` by `ClientCapacity.recommended_sound`). -/
theorem recommended_randomized : TimersSpec.RandomizedExponentialBackoff recommendedStrategy := by
  rw [recommendedStrategy_eq]
  exact TimersSpec.Dhcp.retransmitStrategy_randomized _ (by decide) (by decide)

/-- Both readings hold for the engine's default strategy. -/
theorem recommended_both :
    BackoffSound recommendedBackoff ∧ TimersSpec.RandomizedExponentialBackoff recommendedStrategy :=
  ⟨ClientCapacity.recommended_sound, recommended_randomized⟩

end DhcpEngineSpec.TimerEquivalence
