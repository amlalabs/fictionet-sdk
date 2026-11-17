module

public import TimersSpec.Table
public import TimersSpec.Backoff
public import TimersSpec.Nd
public import TimersSpec.Dns
public import TimersSpec.Obligations

@[expose] public section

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

/-- The recommended schedule with a 4 s first delay meets the MUST. -/
example : RandomizedExponentialBackoff
    (Dhcp.retransmitStrategy .millisecond Dhcp.ethernetFirstDelayMs) :=
  Dhcp.retransmitStrategy_randomized .millisecond (by decide) (by decide)

/-- Proportional jitter also meets it: min(4 s * 2^k, 64 s) times 0.75 to
1.25, so at the cap the delay is anywhere from 48 s to 80 s. -/
def proportionalJitter : RetransmissionStrategy (Fin 51)
  | [] => 0
  | w :: earlier => min (4000 * 2 ^ earlier.length) 64000 * (75 + w.val) / 100

theorem proportionalJitter_randomized : RandomizedExponentialBackoff proportionalJitter := by
  refine ⟨⟨3000, 2, 1, 48000, fun w => ?_, fun w earlier => ?_⟩,
    [⟨0, by decide⟩], [⟨50, by decide⟩], rfl, by decide⟩
  · have := w.isLt
    simp only [GrowthProfileOk, proportionalJitter, List.length_nil, Nat.pow_zero, Nat.mul_one,
      Nat.min_eq_left (show 4000 ≤ 64000 by decide)]
    omega
  · have := w.isLt
    have hk : 1 ≤ 2 ^ earlier.length := Nat.one_le_two_pow
    simp only [AboveEnvelope, proportionalJitter, Nat.one_pow, Nat.one_mul]
    have low : min (4000 * 2 ^ earlier.length) 64000 * 75 / 100 ≤
        min (4000 * 2 ^ earlier.length) 64000 * (75 + w.val) / 100 :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
    generalize min (4000 * 2 ^ earlier.length) 64000 * (75 + w.val) / 100 = s at *
    generalize 2 ^ earlier.length = p at *
    omega

/-- RFC 8415 section 15, where each RT doubles the randomized RT before it,
meets it too, with RFC 7559's Router Solicitation constants. -/
example : RandomizedExponentialBackoff (rtStrategy (Nd.rsIrt .millisecond) (Nd.rsMrt .millisecond)) :=
  rtStrategy_randomized (by decide) (.inr (by decide))

/-- A fixed delay is not a randomized exponential backoff. -/
example : ¬ RandomizedExponentialBackoff (fun _ => 4000 : RetransmissionStrategy (Fin 2001)) :=
  fun ⟨_, _, _, _, hne⟩ => hne rfl

/-- Randomized but never longer than its first delay: not a backoff. -/
def jitteredFixedDelay : RetransmissionStrategy (Fin 2)
  | [] => 0
  | w :: _ => 4000 + w.val

theorem jitteredFixedDelay_rejected : ¬ RandomizedExponentialBackoff jitteredFixedDelay := by
  intro hs
  obtain ⟨K, hK⟩ := hs.outgrows_first
  have := hK ⟨0, by decide⟩ (List.replicate K ⟨0, by decide⟩) ⟨1, by decide⟩ (by simp)
  simp [jitteredFixedDelay] at this

/-- A two-tick rise followed by a plateau is not exponential backoff. -/
def tinyRise : RetransmissionStrategy (Fin 2)
  | [] => 0
  | [w] => 4000 + w.val
  | _ :: _ :: _ => 4002

theorem tinyRise_rejected : ¬ RandomizedExponentialBackoff tinyRise := by
  intro h
  obtain ⟨K, hK⟩ := h.eventually_double_first ⟨0, by decide⟩
  have hx := hK ⟨0, by decide⟩ (List.replicate (K + 1) ⟨0, by decide⟩) (by simp)
  simp [List.replicate_succ, tinyRise] at hx

example : ¬ Dns.BackoffOk 4000 4002 (fun k => if k = 0 then 4000 else 4002) := by
  intro h
  obtain ⟨K, hK⟩ := h.eventually_double_first
  have := hK (K + 1) (by omega)
  simp at this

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
example : Dns.BackoffOk 2000 60000 (fun k => min (2000 * 2 ^ k) 60000) := by
  refine ⟨by decide, fun k => ?_, 2000, 2, 1, 60000, by decide,
    fun k => ?_⟩
  · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    dsimp only
    omega
  · simp only [AboveEnvelope, Nat.one_pow, Nat.one_mul]
    omega

/-- The same backoff with up to ten percent taken off each interval at
random, so that near the cap the interval jitters below the upper bound. -/
example (j : Nat → Fin 11) :
    Dns.BackoffOk 1800 60000
      (fun k => min (2000 * 2 ^ k) 60000 - min (2000 * 2 ^ k) 60000 * (j k).val / 100) := by
  have cut : ∀ k, min (2000 * 2 ^ k) 60000 * (j k).val / 100 ≤ min (2000 * 2 ^ k) 60000 * 10 / 100 :=
    fun k => Nat.div_le_div_right (Nat.mul_le_mul_left _ (by have := (j k).isLt; omega))
  refine ⟨by decide, fun k => ?_, 1800, 2, 1, 54000, ?_,
    fun k => ?_⟩
  · have := cut k
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    dsimp only
    generalize min (2000 * 2 ^ k) 60000 * (j k).val / 100 = q at *
    omega
  · have := cut 0
    dsimp only [GrowthProfileOk]
    simp only [Nat.pow_zero, Nat.mul_one] at *
    generalize min 2000 60000 * (j 0).val / 100 = q at *
    omega
  · have := cut k
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp only [AboveEnvelope, Nat.one_pow, Nat.one_mul]
    generalize min (2000 * 2 ^ k) 60000 * (j k).val / 100 = q at *
    omega

/-- A constant interval is not an exponential backoff, whether it sits at the
upper bound or below it. -/
example : ¬ Dns.BackoffOk 5000 5000 (fun _ => 5000) := fun h => by
  obtain ⟨K, hK⟩ := h.outgrows_first
  exact Nat.lt_irrefl _ (hK K (Nat.le_refl K))
example : ¬ Dns.BackoffOk 2000 5000 (fun _ => 2000) := fun h => by
  obtain ⟨K, hK⟩ := h.outgrows_first
  exact Nat.lt_irrefl _ (hK K (Nat.le_refl K))

/-- A zero lower bound is refused. -/
example : ¬ Dns.BackoffOk 0 5000 (fun _ => 0) := fun h => absurd h.1 (by decide)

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
example : Nd.rsContinues true true .defaultRoute = false := by decide
example : Nd.rsContinues true true .noDefaultRoute = true := by decide
example : Nd.rsContinues true true .noRa = true := by decide
example : Nd.rsContinues true false .defaultRoute = true := by decide

/-- Stopping after an RA with a Router Lifetime of zero, or after a default
route on a non-multicast link, breaks the MUST. -/
example : ¬ Nd.RsContinuesOk true true .noDefaultRoute false := by decide
example : ¬ Nd.RsContinuesOk true false .defaultRoute false := by decide

/-- With retransmission turned off, the MUSTs of RFC 7559 section 2.1 do not
apply, and RFC 4861 section 6.3.7 does: the host stops once an RA gives a
default route, on every kind of link. -/
example : Nd.RsContinuesOk false true .noRa false := by decide
example : Nd.RsContinuesOk false true .noRa true := by decide
example : Nd.rsContinues false false .defaultRoute = false := by decide
example : ¬ Nd.RsContinuesOk false true .defaultRoute true := by decide
example : ¬ Nd.RsContinuesOk false false .defaultRoute true := by decide

/-- An RA received before the first RS does not trigger the desist MUST. -/
example : Nd.rsMustDesist false .defaultRouteBeforeSolicit = false := by decide
example : Nd.RsContinuesOk false true .defaultRouteBeforeSolicit true := by decide

/-! ## RFC 4861 sections 7.2.2 and 7.3.3 -/

/-- Address resolution retransmits about every RetransTimer: with 100 ms of
slack, 1 s and 1.1 s gaps are allowed; a 2 s gap or a 0.9 s gap is not. -/
example : Nd.NsRetransmitOk (Nd.retransTimer .millisecond) 100 [0, 1000, 2100] := by decide
example : ¬ Nd.NsRetransmitOk (Nd.retransTimer .millisecond) 100 [0, 2000] := by decide
example : ¬ Nd.NsRetransmitOk (Nd.retransTimer .millisecond) 100 [0, 900] := by decide

/-- An entry that entered DELAY at 0 probes at 5 s, 6 s and 7 s, and fails at
8 s. Probing at 1 s, a fourth probe, or probes 2 s apart are refused. -/
example : Nd.delayExpiresAt .millisecond 0 = 5000 := by decide
example : Nd.ProbeScheduleOk .millisecond (Nd.retransTimer .millisecond) 0 [5000, 6000, 7000] := by
  decide
example : Nd.probeFailsAt (Nd.retransTimer .millisecond) 7000 = 8000 := by decide
example : ¬ Nd.ProbeScheduleOk .millisecond (Nd.retransTimer .millisecond) 0 [1000] := by decide
example : ¬ Nd.ProbeScheduleOk .millisecond 1000 0 [] := by decide
example : ¬ Nd.ProbeScheduleOk .millisecond 1000 0 [5000] := by decide
example : Nd.ProbeFailureOk .millisecond 1000 0 [5000, 6000, 7000] 8000 := by decide
example : ¬ Nd.ProbeFailureOk .millisecond 1000 0 [5000, 6000, 7000] 7000 := by decide
example : ¬ Nd.ProbeFailureOk .millisecond 1000 0 [5000] 6000 := by decide
example : ¬ Nd.ProbeScheduleOk .millisecond (Nd.retransTimer .millisecond) 0
    [5000, 6000, 7000, 8000] := by decide
example : ¬ Nd.ProbeScheduleOk .millisecond (Nd.retransTimer .millisecond) 0 [5000, 7000] := by
  decide

/-- Section 7.2.6: unsolicited NAs at least RetransTimer apart, at most
MAX_NEIGHBOR_ADVERTISEMENT of them. At the default RetransTimer of 1000 ms,
1 s spacing passes and 999 ms spacing fails. -/
example : Nd.UnsolicitedNaScheduleOk (Nd.retransTimer .millisecond) [0, 1000, 2000] := by decide
example : Nd.UnsolicitedNaScheduleOk (Nd.retransTimer .millisecond) [0, 1500, 4000] := by decide
example : ¬ Nd.UnsolicitedNaScheduleOk (Nd.retransTimer .millisecond) [0, 999] := by decide
example : ¬ Nd.UnsolicitedNaScheduleOk (Nd.retransTimer .millisecond) [0, 1000, 1999] := by decide
example : ¬ Nd.UnsolicitedNaScheduleOk (Nd.retransTimer .millisecond) [0, 1000, 2000, 3000] := by
  decide
example : Nd.RaResponseDelayOk .millisecond 500 := by decide
example : ¬ Nd.RaResponseDelayOk .millisecond 501 := by decide
example : Nd.RaMulticastScheduleOk .millisecond 10000 [0, 3000, 10000] [0, 10000] := by decide
example : ¬ Nd.RaMulticastScheduleOk .millisecond 10000 [0, 2999, 10000] [0, 10000] := by decide
example : Nd.raResponseAt .millisecond 10000 500 none (some 0) = 10000 := by decide
example : Nd.DadJoinDelayOk .millisecond false true 0 1000 1000 := by decide
example : ¬ Nd.DadJoinDelayOk .millisecond false true 0 1001 1001 := by decide
example : Nd.DadCompletionOk 2 1000 0 [0, 1000] 2000 := by decide
example : ¬ Nd.DadCompletionOk 2 1000 0 [0] 1000 := by decide
example : ¬ Nd.DadCompletionOk 2 1000 0 [0, 1000] 1000 := by decide
example : ¬ Nd.DadCompletionOk 2 1000 0 [0, 1000] 3000 := by decide

/-- Two row names and one timer slot make full reachable for a valid row. -/
example : rowArm 2 (rowArm 2 (empty 1) 0 10).1 1 20 =
    ((rowArm 2 (empty 1) 0 10).1, .full 1) := by decide
example : (rowArm 2 (empty 0) 2 10).2 = .outOfRange 2 := by decide
example : (rowArm 2 (empty 0) 1 10).2 = .full 1 := by decide
example : (rowArm 2 (rowArm 2 (empty 1) 0 10).1 0 20).2 = .armed := by decide
example : rowArm 2 (rowArm 2 (empty 1) 0 10).1 2 20 =
    ((rowArm 2 (empty 1) 0 10).1, .outOfRange 2) := by decide
example : (rowArm 0 (empty 0) 0 10).2 = .outOfRange 0 := by decide

example : Dns.RetryExhaustionOk ⟨128, 3, by decide, by decide⟩ 4 3 false false true := by decide
example : ¬ Dns.RetryExhaustionOk ⟨128, 3, by decide, by decide⟩ 4 3 false true false := by decide
example : ¬ Dns.RetryExhaustionOk ⟨128, 3, by decide, by decide⟩ 4 3 false false false := by decide

/-! ## Implementations the obligations reject -/

/-- A table that holds nothing: every arm reports `full`. -/
def alwaysFull (_capacity : Nat) : Implementation Nat where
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
theorem alwaysFull_rejected : ¬ RequiredRefinementAtEveryCapacity compare alwaysFull := by
  intro h
  have r : RequiredRefinement compare 1 (alwaysFull 1) := h 1 (by decide)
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

