import StackProofs.Acceptance.Late
import StackProofs.Acceptance.Written.Record

/-! # Hosts that an ECN-Echo stops for ever

"TCP should not react to congestion indications more than once every window of data" (RFC 3168 6.1.2). The two wrong hosts
here do, by their record alone: with a window of one segment they take an ECN-Echo, have no reduction on record, and take
every repeated echo for a new one. One then never sends the data that waits, the other never sends a lost segment again. The
peer repeats the echo "until it receives a CWR packet" (6.1.3), which only their next segment can bring it. No theorem
carries this to a whole run of the stack. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.R3Witnesses (sendMore1 recvMore1)

set_option autoImplicit false

namespace StackAccept

open Written
open HeldBack (agreed)

/-- Four octets of data, the largest segment here. -/
def fourAt (t : Nat) (seq : UInt32) (flags : Nat) : Move := .goes t seq 5001 flags (List.replicate 4 0) (ect := true)

/-- An ACK of the peer with ECN-Echo. -/
def echoRx (t : Nat) (ack : UInt32) : Rx := comesRx t 5001 ack 80 65535 [] 5001 65535
def echoAt (t : Nat) (ack : UInt32) : Move := .comes t 5001 ack 80

/-- The window is two segments and an echo halves it. The segment that then goes has CWR: a new window of data. Eight
octets still wait. -/
def halved : List Move :=
  [.opens 1, .goes 1 1000 0 194, .comes 10 5000 1001 82, .rtt 10 9, .window 10 { cwnd := 8, ssthresh := 8, smss := 4 },
    .goes 11 1001 5001 16, .gives 12 (List.replicate 20 0), fourAt 13 1001 16, fourAt 13 1005 16, echoAt 20 1009, .rtt 20 7,
    .window 20 { cwnd := 4, ssthresh := 4, smss := 4 }, .reduced 20, fourAt 21 1009 144]

/-- The ACK of that segment, at 30, has an echo again. -/
def echoedSteps : List Move := halved ++ [echoAt 30 1013, .rtt 30 9]

/-- For ten timeouts an echo that acknowledges up to `ack` comes every half timeout, and the host does nothing. -/
def echoes (ack : UInt32) : List Move := (List.range 20).map fun n => echoAt (530 + 500 * n) ack

def stalledSteps : List Move := echoedSteps ++ echoes 1013
def lostSteps : List Move := halved ++ [echoAt 30 1009] ++ echoes 1009

/-- TCP's rules allow both logs: each can stand in a record (`Stands.now`). -/
theorem stalled_stands : Stands stalledSteps := by stands
theorem lost_stands : Stands lostSteps := by stands

def echoed : TcpEntries := logOf echoedSteps

/-- The host whose data waits. -/
def stalled : TcpEntries := logOf stalledSteps

/-- The host whose segment at 1009 was lost. -/
def lost : TcpEntries := logOf lostSteps

/-- The echo at 30 may stop the host for one timeout. -/
theorem echoed_held (now : Nat) (soon : now < 1032) : EcnHeld agreed echoed now := by
  have last : echoed.length = 16 := rfl
  refine ⟨14, _, _, rfl, ⟨⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, _, rfl, by decide⟩, ?_⟩, ?_, ?_⟩
  · intro j y m came one
    have short : j < 14 := (List.getElem?_eq_some_iff.mp came).1
    have none_ := one.2.2.2.2
    interval_cases j <;> cases came
    · obtain ⟨_, no, -⟩ := none_; cases no
    · obtain ⟨_, is, small⟩ := none_; cases is; exact absurd small (by decide)
  · have rto : wholeRto tcpEndpointConfig.rto agreed (echoed.take (reactionEnd echoed 14)) = 1000 := by decide +kernel
    rw [rto]; change (now : Rat) < (30 : Nat) + 1000 + 2; exact_mod_cast soon
  · intro k t after is
    obtain rfl | past : k = 15 ∨ 16 ≤ k := by omega
    · cases is
    · rw [List.getElem?_eq_none (by omega)] at is; cases is

/-- No echo is a new one while no new data went since an earlier one. -/
theorem repeated {log : TcpEntries} {i j : Nat} {x y : Rx} {m : RecvMore} (came : log[j]? = some (.received y m))
    (one : EchoAtOne agreed (log.take j) y) (later : j < i)
    (none_ : ¬ sentNew agreed (log.take j) < sentNew agreed (log.take i)) : ¬ EchoAtOneSegment agreed (log.take i) x := by
  rintro ⟨-, fresh⟩
  have went := (fresh j y m (by rw [List.getElem?_take_of_lt later]; exact came)
    (by rw [List.take_take, Nat.min_eq_left later.le]; exact one)).1
  rw [List.take_take, Nat.min_eq_left later.le] at went
  exact none_ went

/-- After that nothing holds it, however many echoes come. -/
theorem stalled_free (now : Nat) (over : 1032 ≤ now) : ¬ EcnHeld agreed stalled now := by
  rintro ⟨i, x, m, came, new, soon, -⟩
  have first : EchoAtOne agreed (stalled.take 14) (echoRx 30 1013) :=
    ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, _, rfl, by decide⟩
  by_cases later : 14 < i
  · have short : i < 36 := (List.getElem?_eq_some_iff.mp came).1
    have none_ : ∀ i < 36, 14 < i → ¬ sentNew agreed (stalled.take 14) < sentNew agreed (stalled.take i) := by decide +kernel
    exact repeated rfl first later (none_ i short later) new
  · have small := new.1.2.2.2.2
    interval_cases i <;> cases came
    · obtain ⟨_, no, -⟩ := small; cases no
    · obtain ⟨_, is, small⟩ := small; cases is; exact absurd small (by decide)
    · have rto : wholeRto tcpEndpointConfig.rto agreed (stalled.take (reactionEnd stalled 14)) = 1000 := by decide +kernel
      rw [rto] at soon
      change (now : Rat) < (30 : Nat) + 1000 + 2 at soon
      exact absurd (by exact_mod_cast soon : now < 1032) (by omega)

variable (seen : Nat → TcpEntries → Prop) (c : Inc fictionet_interface_datagrams.IcmpMessage)

/-- **A host that every repeated echo stops again, with data that waits, is refused** from the end of the first timeout on. -/
theorem stopsAtEveryEcho_refuted (is : c.agreed = agreed) (now : Nat) (over : 1032 ≤ now) : TcpLate seen c stalled now := by
  refine .override 30 15 (by decide) ?_ (.inr ⟨_, _, by decide, rfl, le_refl 30⟩) (by omega)
    (by rw [is]; exact stalled_free now over)
  intro j low high
  rw [is]
  have all : ∀ j < 37, 15 ≤ j → Waits agreed (stalled.take j) ∧ 0 < queued agreed (stalled.take j) ∧
      zeroWindowRegime agreed (proj (stalled.take j)) = false := by unfold Waits; decide +kernel
  exact all j (Nat.lt_succ_of_le high) low

/-- **A host that every repeated echo keeps from sending a lost segment again is refused** from the end of the first timeout
on. -/
theorem neverResends_refuted (is : c.agreed = agreed) (now : Nat) (over : 1032 ≤ now) : TcpLate seen c lost now := by
  refine .again 1009 (by rw [is]; decide +kernel) ?_
  rw [is]
  intro k e at_ starts
  have short : k < 35 := (List.getElem?_eq_some_iff.mp at_).1
  have rto : ∀ k < 35, wholeRto tcpEndpointConfig.rto agreed (lost.take (reactionEnd lost k)) = 1000 := by decide +kernel
  rw [rto k short]
  suffices early : e.time ≤ 30 by exact_mod_cast (show e.time + 1000 + 2 ≤ now by omega)
  by_cases later : 14 < k
  · have first : EchoAtOne agreed (lost.take 14) (echoRx 30 1009) :=
      ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, _, rfl, by decide⟩
    have still : ∀ k < 35, 14 < k → ¬ sentNew agreed (lost.take 14) < sentNew agreed (lost.take k) ∧
        earliestOutstanding agreed (proj (lost.take k)) ≠ none ∧
        acksNew agreed (proj (lost.take k)) (echoRx (530 + 500 * (k - 15)) 1009) = false := by decide +kernel
    obtain ⟨none_, flies, old⟩ := still k short later
    have is : lost[k]? = some (echoAt (530 + 500 * (k - 15)) 1009).entry := by interval_cases k <;> rfl
    rw [is] at at_; cases at_
    rcases starts with new | new | ⟨-, -, idle, -⟩
    · exact Bool.noConfusion (old.symm.trans new)
    · exact absurd new (repeated rfl first later none_)
    · exact absurd idle flies
  · have early : ∀ k < 15, ∀ e ∈ lost[k]?, e.time ≤ 30 := by decide +kernel
    exact early k (by omega) e at_

end StackAccept
