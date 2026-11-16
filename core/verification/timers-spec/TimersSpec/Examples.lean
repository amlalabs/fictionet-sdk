import TimersSpec.Table
import TimersSpec.Backoff
import TimersSpec.Nd
import TimersSpec.Dns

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

end TimersSpec.Examples
