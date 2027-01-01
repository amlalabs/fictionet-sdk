import StackProofs.Acceptance.Late
import StackProofs.Acceptance.Written.Echo
import StackProofs.Acceptance.Written.Record

/-! # A window probe that the layer below puts off until R2 is reached

The peer closes its window at 20 ms and answers no probe. The first probe goes at 1020 ms, and R2 is 123.5 s, so it is reached at
124,520 ms. The probe due at 124,020 ms is put off below. From R2 on it may not go any more, and the connection closes when the
probes' timer next expires, at 125,020 ms: until then that is not late (`probe_after_r2`). Three wrong hosts are, by their record
alone: one that could still send the probe before R2 and does not, one with no next expiry on record, and one whose timer expires
again and that does not close. `WrongAfterR2` has the same for a retransmission. No theorem carries this to a whole run of
the stack. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.R3Witnesses (sendMore1 recvMore1)

set_option autoImplicit false

namespace StackAccept

open Written
open HeldBack (agreed)

/-- Text waits behind the closed window. Seven probes go, and the eighth does not go at its expiry. R1 is reached from the fourth
on: the program and IP are told before each. -/
def probeSteps : List Move :=
  opening ++ [.comes 20 5001 1001 16 (window := 0), .gives 20 (List.replicate 4 0), .endsAfter 20 123500] ++
    [1020, 2020, 4020].flatMap (fun t => [.probeDue t, .goes t 1000 5001 16]) ++
    [8020, 16020, 32020, 64020].flatMap (fun t => [.probeDue t, .reported t, .advice t, .goes t 1000 5001 16]) ++
    [.probeDue 124020]

/-- Then the timer expires once more, and the connection stays open. -/
def againSteps : List Move := probeSteps ++ [.probeDue 125020]

/-- TCP's rules allow both logs: each can stand in a record (`Stands.now`). With one more expiry the rule for R2 refuses the
record itself. -/
theorem probePutOff_stands : Stands probeSteps := by stands
theorem expiresAgain_stands : Stands againSteps := by stands

def probePutOff : TcpEntries := logOf probeSteps
def expiresAgain : TcpEntries := logOf againSteps

theorem probe_r2_is : (windowThresholds tcpEndpointConfig probePutOff).2 = some (.timeoutsAndElapsed 4 123500) := by
  decide +kernel

/-- **From R2 until the next expiry is due the probe is not late.** -/
theorem probe_after_r2 (now : Nat) (over : 124520 ≤ now) (soon : now < 125022) : ProbeStoppedByR2 agreed probePutOff now := by
  refine ⟨by decide +kernel, ⟨_, probe_r2_is, ?_⟩, 31, 124020, .inl rfl, ?_, ?_⟩
  · have count : 4 ≤ (windowProbes agreed probePutOff).2.1 := by decide +kernel
    have since : (windowProbes agreed probePutOff).2.2 = some 1020 := by decide +kernel
    simp only [windowProbesReached, since, Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · have r2_was : (windowThresholds tcpEndpointConfig (probePutOff.take 31)).2 = some (.timeoutsAndElapsed 4 123500) := by
      decide +kernel
    intro r2 chosen
    obtain rfl := Option.some.inj (r2_was.symm.trans chosen)
    decide +kernel
  · have rto : wholeRto tcpEndpointConfig.rto agreed (probePutOff.take (reactionEnd probePutOff 31)) = 1000 := by decide +kernel
    rw [rto]
    exact (show (now : Rat) < 125022 by exact_mod_cast soon).trans_le (by norm_num)

/-- From 125,022 on no expiry excuses the probe: R2 was reached at it, or its timeout is over. -/
theorem not_stopped_by_r2 {log : TcpEntries} {now : Nat} (over : 125022 ≤ now)
    (each : (List.range log.length).all (fun i => match log[i]? with
      | some (.probeExpired t) | some (.timerExpired t) =>
        (windowThresholds tcpEndpointConfig (log.take i)).2.any (windowProbesReached agreed (log.take (i + 1)) t) ||
          decide ((t : Rat) + wholeRto tcpEndpointConfig.rto agreed (log.take (reactionEnd log i)) + 2 ≤ 125022)
      | _ => true) = true) : ¬ ProbeStoppedByR2 agreed log now := by
  rintro ⟨-, -, i, t, at_, early, soon⟩
  have one : (∃ r2, (windowThresholds tcpEndpointConfig (log.take i)).2 = some r2 ∧
      windowProbesReached agreed (log.take (i + 1)) t r2 = true) ∨
      (t : Rat) + wholeRto tcpEndpointConfig.rto agreed (log.take (reactionEnd log i)) + 2 ≤ 125022 := by
    rcases at_ with at_ | ⟨at_, -⟩ <;>
      simpa only [at_, Bool.or_eq_true, Option.any_eq_true, decide_eq_true_eq] using
        List.all_eq_true.mp each i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp at_).1)
  rcases one with ⟨r2, chosen, hit⟩ | done
  · rw [early r2 chosen] at hit; cases hit
  · have : (125022 : Rat) ≤ now := by exact_mod_cast over
    linarith

variable (seen : Nat → TcpEntries → Prop) (c : Inc fictionet_interface_datagrams.IcmpMessage)

/-- Text waits behind the closed window all the time, and the next probe was due at 124,020. -/
theorem probe_late {log : TcpEntries} (is : c.agreed = agreed) (now : Nat) (over : 124022 ≤ now) (long : 9 ≤ log.length)
    (from_ : ∃ e, log[7]? = some e ∧ e.time = 20)
    (stood : ∀ j ≤ log.length, 8 ≤ j → Waits agreed (log.take j) ∧ zeroWindowRegime agreed (proj (log.take j)) = true)
    (times : wholeRto tcpEndpointConfig.rto agreed log = 1000 ∧ spacedProbe agreed log = 124020)
    (plain : log.all (fun | .received x _ => !x.seg.header.flags.ece | _ => true) = true)
    (may : ¬ ProbeStoppedByR2 agreed log now) : TcpLate seen c log now := by
  obtain ⟨e, at_, time⟩ := from_
  have due : (124022 : Rat) ≤ now := by exact_mod_cast over
  refine .probe 20 ⟨8, by omega, fun j low high => by rw [is]; exact stood j high low, e, at_, time.le, by decide⟩
    ?_ ?_ (by rwa [is]) (not_held plain) <;> rw [is]
  · rw [times.1]; push_cast; linarith
  · rw [times.2]; linarith

/-- **A host that waits for R2 with a probe that may go is refused.** -/
theorem waitsForProbeR2_refuted (is : c.agreed = agreed) (now : Nat) (due : 124022 ≤ now) (soon : now < 124520) :
    TcpLate seen c probePutOff now := by
  refine probe_late seen c is now due (by decide) ⟨_, rfl, rfl⟩ (by unfold Waits; decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  · rintro ⟨-, ⟨r2, chosen, hit⟩, -⟩
    obtain rfl := Option.some.inj (probe_r2_is.symm.trans chosen)
    have since : (windowProbes agreed probePutOff).2.2 = some 1020 := by decide +kernel
    simp only [windowProbesReached, since, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hit
    omega

/-- **A host whose probes' timer does not expire again is refused** from the time that expiry was due. -/
theorem neverExpires_refuted (is : c.agreed = agreed) (now : Nat) (over : 125022 ≤ now) : TcpLate seen c probePutOff now :=
  probe_late seen c is now (by omega) (by decide) ⟨_, rfl, rfl⟩ (by unfold Waits; decide +kernel) (by decide +kernel)
    (by decide +kernel) (not_stopped_by_r2 over (by decide +kernel))

/-- **A host whose probes' timer expires again, and that does not close, is refused** from then on. -/
theorem outlivesProbeR2_refuted (is : c.agreed = agreed) (now : Nat) (over : 125022 ≤ now) : TcpLate seen c expiresAgain now :=
  probe_late seen c is now (by omega) (by decide) ⟨_, rfl, rfl⟩ (by unfold Waits; decide +kernel) (by decide +kernel)
    (by decide +kernel) (not_stopped_by_r2 over (by decide +kernel))

end StackAccept
