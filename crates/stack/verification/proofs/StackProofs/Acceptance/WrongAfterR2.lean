import StackProofs.Acceptance.Late
import StackProofs.Acceptance.Written.Record

/-! # A resend that the layer below puts off until R2 is reached

The timer runs out at 16,000 ms and the layer below puts the segment off. R2, 15.5 s after the first transmission, is
reached before the layer below asks again. Then the segment may not go any more, and the connection closes at the next
expiry, at 32,000 ms ("close the connection", RFC 9293 3.8.3 (c)): that is not late (`after_r2`). Three wrong hosts are, by
their record alone: one that could still send the segment before R2 and does not, one that does not close at the next
expiry, and one that has no next expiry on record, only segments put off. A fourth does not answer a SYN that crossed its own,
though R2 never stops the SYN,ACK. No theorem carries this to a whole run of the stack. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.R3Witnesses (sendMore1 recvMore1)

set_option autoImplicit false

namespace StackAccept

open Written
open HeldBack (agreed)

/-- Four octets, sent at `t`. -/
def text (t : Nat) : Move := .goes t 1001 5001 24 (List.replicate 4 0)

/-- The timer runs out at `t`, and the window goes to one segment. -/
def runsOut (t : Nat) : List Move := [.expired t, .window t { cwnd := 1460, ssthresh := 2920, smss := 1460 }]

/-- The text goes at 1000 and at three expiries, and not at the fourth. R1 is reached at the third: the program and IP are
told. -/
def putOffSteps : List Move :=
  opening ++ [.endsAfter 20 15500, .gives 1000 (List.replicate 4 0), text 1000] ++ runsOut 2000 ++ [text 2000] ++
    runsOut 4000 ++ [text 4000] ++ runsOut 8000 ++ [.reported 8000, .advice 8000, text 8000, .expired 16000]

def putOff : TcpEntries := logOf putOffSteps

/-- The segment did not go after the expiry at `i`. -/
theorem not_again {log : TcpEntries} {y : UInt32} (i t : Nat) (expired : log[i]? = some (.timerExpired t))
    (flies : earliestOutstanding agreed (proj (log.take i)) = some y)
    (still : outstanding (sndState agreed (proj log)) y = true ∧ ended (proj log) = false)
    (none_ : (log.drop (i + 1)).all (fun | .sent .. => false | _ => true) = true) : ¬ RetransmittedOnExpiry agreed log := by
  intro all
  rcases all i t y expired flies with ⟨j, x, m, later, went, -⟩ | done | done
  · have mem := List.mem_of_getElem? (show (log.drop (i + 1))[j - (i + 1)]? = _ by
      rw [List.getElem?_drop, Nat.add_sub_cancel' later]; exact went)
    simpa using List.all_eq_true.mp none_ _ mem
  · rw [still.1] at done; cases done
  · rw [still.2] at done; cases done

theorem putOff_not_again : ¬ RetransmittedOnExpiry agreed putOff :=
  not_again (y := 1001) 20 16000 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem r2_is : (thresholds tcpEndpointConfig agreed putOff 1001).2 = some (.timeoutsAndElapsed 4 15500) := by decide +kernel

/-- **From R2 on the segment is not late.** -/
theorem after_r2 (now : Nat) (over : 16500 ≤ now) : StoppedByR2 agreed putOff 1001 now := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ⟨_, r2_is, ?_⟩, ?_⟩
  · have count : 4 ≤ retransmissionTimeouts agreed putOff 1001 := by decide +kernel
    have since : rtoStallSince agreed putOff 1001 = some 1000 := by decide +kernel
    simp only [reached, since, Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · have noProbe (i : Nat) (short : i < 21) : probePutOff agreed (putOff.take i) = false := by
      revert i; decide +kernel
    refine ⟨?_, fun i t timedOut => ?_⟩
    rotate_left
    · rcases timedOut with ⟨expired, -⟩ | ⟨expired, off⟩
      · exact absurd (List.mem_of_getElem? expired) (by simp [putOff, logOf, putOffSteps, opening, runsOut, text, Move.entry])
      · rw [noProbe i (List.getElem?_eq_some_iff.mp expired).1] at off; cases off
    intro i t expired y waits r2 chosen hit _
    have short : i < 21 := (List.getElem?_eq_some_iff.mp expired).1
    by_contra last
    obtain rfl : i = 20 := by change ¬ i + 1 < 21 at last; omega
    cases expired
    have at_ : earliestRtoPosition agreed (putOff.take 20) = some 1001 := by decide +kernel
    obtain rfl := Option.some.inj (at_.symm.trans waits)
    have r2_was : (thresholds tcpEndpointConfig agreed (putOff.take 20) 1001).2 = some (.timeoutsAndElapsed 4 15500) := by
      decide +kernel
    obtain rfl := Option.some.inj (r2_was.symm.trans chosen)
    have early : r2ReachedAtTimeout agreed (putOff.take 20) 1001 16000 (.timeoutsAndElapsed 4 15500) = false := by decide +kernel
    rw [early] at hit; cases hit

variable (seen : Nat → TcpEntries → Prop) (c : Inc fictionet_interface_datagrams.IcmpMessage)

/-- **A host that waits for R2 with a segment that may go is refused.** -/
theorem waitsForR2_refuted (is : c.agreed = agreed) (now : Nat) (soon : now < 16500) : TcpLate seen c putOff now := by
  refine .expired (by rw [is]; exact putOff_not_again) 1001 (by rw [is]; decide +kernel) ?_
  rw [is]
  rintro ⟨-, -, -, ⟨r2, chosen, hit⟩, -⟩
  obtain rfl := Option.some.inj (r2_is.symm.trans chosen)
  have since : rtoStallSince agreed putOff 1001 = some 1000 := by decide +kernel
  simp only [reached, since, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hit
  omega

/-- The timer runs out again, and the connection stays open. -/
def outlivesSteps : List Move := putOffSteps ++ [.expired 32000]

/-- TCP's rules allow the log: it can stand in a record (`Stands.now`). -/
theorem outlives_stands : Stands outlivesSteps := by stands

/-- **A host that does not close at the expiry after R2 is refused.** -/
theorem outlivesR2_refuted (is : c.agreed = agreed) (now : Nat) : TcpLate seen c (logOf outlivesSteps) now := by
  refine .expired ?_ 1001 (by rw [is]; decide +kernel) ?_ <;> rw [is]
  · exact not_again (y := 1001) 20 16000 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rintro ⟨-, -, -, -, closed⟩
    have before : (logOf outlivesSteps).take 21 = putOff := rfl
    have now_ := closed.1 21 32000 rfl
    rw [before] at now_
    exact absurd (now_ 1001 (by decide +kernel) _ r2_is (by decide +kernel) (by decide +kernel)) (by decide)

/-- `n` times more, a second apart, the layer below puts the segment off. -/
def putsOffSteps (n : Nat) : List Move := putOffSteps ++ (List.range n).map fun k => .putOff (17000 + 1000 * k) 1001 false

/-- TCP's rules allow the logs: each can stand in a record (`Stands.now`). -/
theorem putOff_stands : Stands putOffSteps := by stands
theorem putsOff_stands : Stands (putsOffSteps 20) := by stands

def putsOff (n : Nat) : TcpEntries := logOf (putsOffSteps n)

/-- **A host that only has the segment put off, and never closes, is refused** from the time the next expiry was due. -/
theorem onlyPutsOff_refuted (is : c.agreed = agreed) (now : Nat) (over : 32002 ≤ now) : TcpLate seen c (putsOff 20) now := by
  refine .again 1001 (by rw [is]; decide +kernel) ?_
  rw [is]
  intro k e at_ starts
  have short : k < 41 := (List.getElem?_eq_some_iff.mp at_).1
  by_cases later : 20 < k
  · have runs : ∀ k < 41, 20 < k → earliestRtoPosition agreed ((putsOff 20).take k) ≠ none := by decide +kernel
    have put : (putsOff 20)[k]? = some (.lowerDeferred (17000 + 1000 * (k - 21)) 1001 false) := by interval_cases k <;> rfl
    rw [put] at at_; cases at_
    exact absurd starts.2 (runs k short later)
  · have early : ∀ k < 21, ∀ e ∈ (putsOff 20)[k]?,
        (e.time : Rat) + wholeRto tcpEndpointConfig.rto agreed ((putsOff 20).take (reactionEnd (putsOff 20) k)) ≤ 32000 := by
      decide +kernel
    have due : (32002 : Rat) ≤ now := by exact_mod_cast over
    linarith [early k (by omega) e at_]

/-- The SYN goes at 1 and at six expiries. At the seventh, at 123,001, it is put off, and then the peer's SYN comes. -/
def crossedSteps : List Move :=
  [.opens 1, .goes 1 1000 0 2, .expired 1001, .goes 1001 1000 0 2, .expired 3001, .goes 3001 1000 0 2] ++
    [7001, 15001, 31001, 63001].flatMap (fun t => [.expired t, .reported t, .advice t, .goes t 1000 0 2]) ++
    [.expired 123001, .comes 130000 5000 0 2]

/-- TCP's rules allow the log: it can stand in a record (`Stands.now`). -/
theorem crossed_stands : Stands crossedSteps := by stands

def crossed : TcpEntries := logOf crossedSteps

/-- **A host that does not answer a SYN that crossed its own is refused**, after R2 of its SYN too. -/
theorem crossedUnanswered_refuted (is : c.agreed = agreed) (now : Nat) : TcpLate seen c crossed now := by
  refine .expired ?_ 1000 (by rw [is]; decide +kernel) ?_ <;> rw [is]
  · exact not_again (y := 1000) 22 123001 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fun stopped => stopped.2.2.1 (by decide +kernel)

end StackAccept
