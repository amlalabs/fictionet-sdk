import TimersSpec.Table
import TimersSpec.Backoff
import TimersSpec.Nd
import TimersSpec.Dns
import TimersSpec.Obligations

/-!
# Examples and inputs the rules reject

The RFCs' own numbers, run through the definitions, and runs a rule must
refuse. Every check is decided by the kernel.
-/

namespace TimersSpec.Examples

open TimersSpec TimerTable

/-! ## The table -/

/-- Two slots: key 7 and key 3 at 100 ticks. -/
def two : TimerTable Nat :=
  (arm compare (arm compare (empty 2) 7 100).1 3 100).1

example : (arm compare (empty 2) 7 100).2 = .armed := by decide
example : two.timers = [⟨3, 100⟩, ⟨7, 100⟩] := by decide
example : nextDeadline two = some 100 := by decide

/-- A third key in a full table is refused and the table is unchanged. -/
example : arm compare two 5 50 = (two, .full) := by decide

/-- A key already in a full table can always be rearmed. -/
example : (arm compare two 7 10).2 = .armed := by decide
example : nextDeadline (arm compare two 7 10).1 = some 10 := by decide

/-- Nothing is due before the earliest deadline. -/
example : popDue two 99 = (two, none) := by decide

/-- Equal deadlines come out in ascending key order, whatever the arming
order was. -/
example : (popDue two 100).2 = some ⟨3, 100⟩ := by decide
example : (popDue (popDue two 100).1 100).2 = some ⟨7, 100⟩ := by decide

/-- RFC 9002 section 6.2.2.1: "If the PTO timer is then set to a time in the
past, it is executed immediately." -/
example : (popDue (arm compare (empty 1) 1 5).1 10).2 = some ⟨1, 5⟩ := by decide

/-- The clock may go back: an earlier `now` finds nothing due. -/
example : (popDue two 50).2 = none := by decide

/-- Cancelling removes the key; cancelling an absent key changes nothing. -/
example : deadline (cancel two 3) 3 = none := by decide
example : cancel two 9 = two := by decide

/-- A table with capacity zero refuses every key. -/
example : (arm compare (empty 0) 1 1).2 = .full := by decide

/-! ## RFC 2131 section 4.1: 4 s, 8 s, ... 64 s, each within one second -/

example : Dhcp.retransmitDelay .millisecond Dhcp.ethernetFirstDelayMs 0 ⟨0, by decide⟩ = 3000 := by decide
example : Dhcp.retransmitDelay .millisecond Dhcp.ethernetFirstDelayMs 0 ⟨1000, by decide⟩ = 4000 := by decide
example : Dhcp.retransmitDelay .millisecond Dhcp.ethernetFirstDelayMs 0 ⟨2000, by decide⟩ = 5000 := by decide
example : Dhcp.retransmitDelay .millisecond Dhcp.ethernetFirstDelayMs 1 ⟨1000, by decide⟩ = 8000 := by decide
example : Dhcp.retransmitDelay .millisecond Dhcp.ethernetFirstDelayMs 4 ⟨1000, by decide⟩ = 64000 := by decide
example : Dhcp.retransmitDelay .millisecond Dhcp.ethernetFirstDelayMs 5 ⟨1000, by decide⟩ = 64000 := by decide
example : Dhcp.retransmitDelay .millisecond Dhcp.ethernetFirstDelayMs 9 ⟨2000, by decide⟩ = 65000 := by decide

/-- A fixed delay is not a randomized exponential backoff. -/
example : ¬ RandomizedExponentialBackoff (fun _ _ => 4000 : RetransmissionStrategy 2001) := by
  intro ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr⟩
  obtain ⟨a, b, h⟩ := hr 0
  exact h rfl

/-- RFC 2131 section 4.4.5: half the time to T2, at least 60 s. -/
example : Dhcp.renewWait .millisecond 0 1000000 = 500000 := by decide
example : Dhcp.renewWait .millisecond 0 100000 = 60000 := by decide

/-! ## RFC 8415 section 15 and RFC 7559 section 2 -/

/-- The first Router Solicitation interval is 4 s within ten percent. -/
example : rtFirst (Nd.rsIrt .millisecond) ⟨0, by decide⟩ = 3600 := by decide
example : rtFirst (Nd.rsIrt .millisecond) ⟨100, by decide⟩ = 4000 := by decide
example : rtFirst (Nd.rsIrt .millisecond) ⟨200, by decide⟩ = 4400 := by decide

/-- Doubling: 4 s becomes 8 s within ten percent of 4 s. -/
example : rtNext (Nd.rsMrt .millisecond) 4000 ⟨100, by decide⟩ ⟨100, by decide⟩ = 8000 := by decide
example : rtNext (Nd.rsMrt .millisecond) 4000 ⟨0, by decide⟩ ⟨100, by decide⟩ = 7600 := by decide

/-- Past MRT the interval is MRT within ten percent: 3240 s to 3960 s. -/
example : rtNext (Nd.rsMrt .millisecond) 2000000 ⟨100, by decide⟩ ⟨0, by decide⟩ = 3240000 := by decide
example : rtNext (Nd.rsMrt .millisecond) 2000000 ⟨100, by decide⟩ ⟨200, by decide⟩ = 3960000 := by decide

/-- With MRC and MRD zero, a Router Solicitation never gives up. -/
example : exchangeFails 0 0 1000000 1000000000 = false := by decide
/-- With MRC 4 the exchange fails after the fourth transmission. -/
example : exchangeFails 4 0 4 0 = true := by decide

/-! ## RFC 4861 and RFC 4862 -/

example : Nd.retransTimer .millisecond = 1000 := by decide
example : Nd.reachableTime .millisecond = 30000 := by decide

/-- Section 7.2.2: solicitations to one neighbor one RetransTimer apart are
allowed; two half a RetransTimer apart are refused. -/
example : Nd.NsRateLimited (Nd.retransTimer .millisecond) [0, 1000, 2000] := by decide
example : ¬ Nd.NsRateLimited (Nd.retransTimer .millisecond) [0, 500] := by decide

/-- Section 6.3.2: ReachableTime for a 30 s base lies between 15 s and 45 s. -/
example : Nd.ReachableTimeOk 30000 15000 ∧ Nd.ReachableTimeOk 30000 45000 := by decide
example : ¬ Nd.ReachableTimeOk 30000 14000 ∧ ¬ Nd.ReachableTimeOk 30000 46000 := by decide

/-! ## RFC 1035 and RFC 1123 -/

/-- Section 7.2: with a predicted 5 s, the timeout is 7.5 s to 10 s. -/
example : Dns.TimeoutOk 2000 5000 7500 ∧ Dns.TimeoutOk 2000 5000 10000 := by decide
example : ¬ Dns.TimeoutOk 2000 5000 7000 ∧ ¬ Dns.TimeoutOk 2000 5000 10001 := by decide

/-- Section 4.2.1: a 1 s minimum interval is too short. -/
example : ¬ Dns.MinIntervalOk .millisecond 1000 := by decide

/-- RFC 1123: a 4 minute limit does not exceed twice the MSL. -/
example : ¬ Dns.UpperBoundOk .millisecond 0 240000 := by decide

/-- RFC 1123 section 6.1.3.3 item 5: 2 s doubling to a 60 s cap is an
exponential backoff. -/
example : Dns.BackoffOk 2 1 2000 60000 (fun k => min (2000 * 2 ^ k) 60000) := by
  refine ⟨by decide, by decide, by decide, by decide, fun k => ?_⟩
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  simp only [h2]
  omega

/-- A constant interval is not an exponential backoff, whether it sits at the
upper bound or below it. -/
example : ¬ Dns.BackoffOk 2 1 5000 5000 (fun _ => 5000) := fun h => absurd h.2.2.2.1 (by decide)
example : ¬ Dns.BackoffOk 2 1 2000 5000 (fun _ => 2000) := by
  intro h
  have := (h.2.2.2.2 0).2.2
  revert this
  decide

/-- A zero interval cannot meet a positive lower bound, and a zero lower
bound is refused. -/
example : ¬ Dns.BackoffOk 2 1 0 5000 (fun _ => 0) := fun h => absurd h.2.2.1 (by decide)

/-! ## RFC 2131 sections 3.1 and 4.4.1 -/

/-- The startup delay is one to ten seconds. -/
example : Dhcp.startupDelay .millisecond ⟨0, by decide⟩ = 1000 := by decide
example : Dhcp.startupDelay .millisecond ⟨9000, by decide⟩ = 10000 := by decide
example : Dhcp.StartupDelayOk .millisecond 1000 ∧ Dhcp.StartupDelayOk .millisecond 10000 := by decide
example : ¬ Dhcp.StartupDelayOk .millisecond 999 ∧ ¬ Dhcp.StartupDelayOk .millisecond 10001 := by decide

/-- After a DHCPDECLINE the client waits at least ten seconds. -/
example : Dhcp.DeclineWaitOk .millisecond 10000 := by decide
example : ¬ Dhcp.DeclineWaitOk .millisecond 9999 := by decide

/-! ## RFC 4861 section 6.3.7 and RFC 4862 section 5.4.2 -/

/-- Three Router Solicitations four seconds apart are allowed; a fourth, or
two three seconds apart, are not. -/
example : Nd.RsLimited .millisecond [0, 4000, 8000] := by decide
example : ¬ Nd.RsLimited .millisecond [0, 4000, 8000, 12000] := by decide
example : ¬ Nd.RsLimited .millisecond [0, 3000] := by decide

/-- DAD probes one RetransTimer apart are allowed; probes ten RetransTimers
or half a RetransTimer apart are not. -/
example : Nd.DadSpaced (Nd.retransTimer .millisecond) [0, 1000, 2000] := by decide
example : ¬ Nd.DadSpaced (Nd.retransTimer .millisecond) [0, 10000] := by decide
example : ¬ Nd.DadSpaced (Nd.retransTimer .millisecond) [0, 500] := by decide

/-! ## RFC 7559 sections 2.1 and 3 -/

example : Nd.rsRetransmitEnabledDefault = true := by decide

/-- On a multicast link a host stops once an RA gives a default route; it
goes on after an RA with a Router Lifetime of zero, and on a non-multicast
link it goes on in every case. -/
example : Nd.rsContinues true .defaultRoute = false := by decide
example : Nd.rsContinues true .noDefaultRoute = true := by decide
example : Nd.rsContinues true .noRa = true := by decide
example : Nd.rsContinues false .defaultRoute = true := by decide

/-- Stopping after an RA with a Router Lifetime of zero, or after a default
route on a non-multicast link, breaks the MUST. -/
example : ¬ Nd.RsContinuesOk true true .noDefaultRoute false := by decide
example : ¬ Nd.RsContinuesOk true false .defaultRoute false := by decide

/-- With retransmission turned off, the MUSTs of section 2.1 do not apply. -/
example : Nd.RsContinuesOk false true .noRa false := by decide

/-! ## Implementations the obligations reject -/

/-- A table that holds nothing: every arm reports `full`. -/
def alwaysFull : Implementation Nat where
  State := Unit
  Time := Nat
  ticks := id
  new := some ()
  arm := fun _ _ _ => some ((), .full)
  cancel := fun _ _ => some ()
  len := fun _ => some 0
  deadline := fun _ _ => some none
  nextDeadline := fun _ => some none
  popDue := fun _ _ => some ((), none)
  view := fun _ => empty 0
  Inv := fun _ => True

/-- It is not the table of any positive capacity the caller asks for. -/
theorem alwaysFull_rejected : ¬ RequiredRefinementAtEveryCapacity compare (fun _ => alwaysFull) := by
  intro h
  have r : RequiredRefinement compare 1 alwaysFull := h 1 (by decide)
  obtain ⟨s, _, hinv, hview⟩ := r.new_refines
  obtain ⟨t, ht⟩ := (r.ticks_range 0).mp (by decide)
  obtain ⟨s', o, harm, _, heq⟩ := r.arm_refines s 0 t hinv
  have ho : o = .full := (congrArg Prod.snd (Option.some.inj harm)).symm
  rw [hview, ht, ho] at heq
  have h2 : ArmOutcome.full = (arm compare (empty 1) (0 : Nat) 0).2 := congrArg Prod.snd heq
  exact absurd h2 (by decide)

/-- A table whose times cannot tell deadlines apart: every time is tick 0,
so every timer would be due at once. -/
def stoppedClock : Implementation Nat where
  State := TimerTable Nat
  Time := Unit
  ticks := fun _ => 0
  new := some (empty 1)
  arm := fun s k _ => some (arm compare s k 0)
  cancel := fun s k => some (cancel s k)
  len := fun s => some (len s)
  deadline := fun s k => some ((deadline s k).map (fun _ => ()))
  nextDeadline := fun s => some ((nextDeadline s).map (fun _ => ()))
  popDue := fun s _ => some ((popDue s 0).1, (popDue s 0).2.map (fun e => (e.key, ())))
  view := id
  Inv := fun s => s.Valid compare

/-- It fails the clock obligation at every capacity. -/
theorem stoppedClock_rejected (capacity : Nat) : ¬ RequiredRefinement compare capacity stoppedClock := by
  intro r
  obtain ⟨_, h⟩ := (r.ticks_range 1).mp (by decide)
  simp [stoppedClock] at h

end TimersSpec.Examples

