import TcpProtoSpec.UserTimeoutProbeWitnesses

/-!
# A probe of the closed window that the layer below put off

R1, R2 and the user timeout count such a probe from the time it was first put off (RFC 9293 §3.8.3,
§3.10.8). The user timeout is 5 s, the first probe is put off at 1,015 ms and its timer runs out at
2,015 ms. The connection ends at 6,015 ms, whether the probe then goes at 3,015 ms or never.
-/

namespace TcpProtoSpec.ProbePutOffWitnesses

open TcpProtoSpec TcpProtoSpec.TcpAuditR3Witnesses TcpProtoSpec.UserTimeoutProbeWitnesses

/-- What the layer below puts off at `t`: the position is SND.UNA. -/
def putOff (t : Nat) : Entry Unit := .lowerDeferred t 1001 false

/-- The text waits for the closed window from the start, or it was put off before the window closed. -/
def waits (before : List (Entry Unit)) (last : Entry Unit) : List (Entry Unit) :=
  [.user 0 (.setUserTimeout (some 5000)), .sent openSyn sMore, .received peerSynAck rMore, .sent synAckAck sMore,
    .user 14 (.send [65] false false)] ++ before ++ [closed 15, putOff 1015, .timerExpired 2015, last]

/-- The probe goes, or the link takes nothing and the timer runs out again. -/
def lasts : List (Entry Unit) := [empty 3015, .timerExpired 4015]

theorem expires_after_the_put_off : ∀ before ∈ [[], [putOff 14]], ∀ last ∈ lasts,
    userTimeoutExpiredAt agreed (waits before last) 6014 = false ∧
      userTimeoutExpiredAt agreed (waits before last) 6015 = true := by
  decide +kernel

/-- The timeouts before the probe went count to R1 and R2 with those after it. -/
theorem counts_go_on : ∀ before ∈ [[], [putOff 14]],
    windowProbes agreed (waits before (empty 3015)) = (1, 1, some 1015) ∧
      windowProbes agreed (waits before (empty 3015) ++ [.probeExpired 5015]) = (1, 2, some 1015) := by
  decide +kernel

/-- Once the probe has gone the retransmission timer runs for no probe: the end of the pause after an ECN-Echo is no
timeout of one. -/
theorem pause_is_not_counted : ∀ before ∈ [[], [putOff 14]],
    windowProbes agreed (waits before (empty 3015) ++ [.timerExpired 3500]) = (1, 1, some 1015) := by
  decide +kernel

/-- `cwnd` is one segment, and an ECN-Echo ACK with the window `window` starts the pause of one RTO at 20 ms. The layer
below puts text off at 500 ms. This host takes the end of the pause for a timeout of it. -/
def pauseTaken (window : UInt16) : List (Entry Unit) :=
  r3c8PosTr.take 5 ++ [.received (mkRx 20 5001 1005 fAckEce 5001 (window := window)) rMore,
    .user 100 (.send [1, 2, 3, 4, 5] false false), .lowerDeferred 500 1005 false, .timerExpired 1020]

/-- It would reach R1 and R2 one timeout early, for a probe as for text put off in an open window. -/
theorem pause_would_count :
    (windowProbes agreed (pauseTaken 0)).2.1 = 1 ∧ retransmissionTimeouts agreed (pauseTaken 65535) 1005 = 1 := by
  decide +kernel

/-- It is refused: the timeout comes less than one RTO after the text was put off, and the end of the pause is
`.ecnHoldReleased` then. -/
theorem pause_taken_refused : ∀ window ∈ [0, 65535], ¬ TimerManagedOk rtoStd agreed (pauseTaken window) := by
  intro window among managed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at among
  rcases managed.1 8 1020 rfl with ⟨_, k, e, before, at_, _, last, rto⟩ | ⟨none_, _⟩
  · obtain rfl : k = 7 := by
      by_contra other
      have started := last 7 (by omega) (by decide) _ rfl
      rcases among with rfl | rfl <;> revert started <;> decide +kernel
    cases at_
    rcases among with rfl | rfl <;> revert rto <;> decide +kernel
  · rcases among with rfl | rfl <;> revert none_ <;> decide +kernel

/-- While the link takes no probe the timer of the probes, which also runs, counts nothing. -/
theorem one_timer_counts :
    windowProbes agreed (waits [] (.probeExpired 2500)) = (0, 1, some 1015) := by
  decide +kernel

/-- An ACK of the peer starts the count again (MUST-37). -/
theorem answer_ends_the_count : ∀ before ∈ [[], [putOff 14]], ∀ last ∈ lasts,
    windowProbes agreed (waits before last ++ [closed 5000]) = (0, 0, none) ∧
      userTimeoutExpiredAt agreed (waits before last ++ [closed 5000]) 6015 = false := by
  decide +kernel

/-- R2 is 5 s, and the link takes nothing at all: `next` follows the timeout of 8,015 ms. -/
def stuck (next : Entry Unit) : List (Entry Unit) :=
  waits [] (.timerExpired 4015) ++ [.timerExpired 8015, next]

/-- R1 and R2 as in `stuck`. -/
def r2cfg : EndpointConfig := { ecfg with r1 := .elapsed 3000, r2 := some (.elapsed 5000) }

theorem end_at_r2_accepted : TimeoutCloseOk r2cfg agreed (stuck (.wire (.closed 8015 .timeout))) := by
  intro i t _ _ at_
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => cases at_
  | 10 =>
    cases at_
    exact .inr (.inl ⟨rfl, 9, 8015, _, by decide +kernel, .inr ⟨rfl, by decide +kernel⟩, by decide +kernel,
      by decide +kernel, rfl, by decide +kernel⟩)
  | _ + 11 => cases at_

/-- A host that goes on past R2 is refused. -/
theorem no_end_at_r2_refused : ¬ R2Ok r2cfg agreed (stuck (.timerExpired 16015)) := by
  intro ok
  obtain ⟨k, _, _, closed⟩ := ok.2.2.2.2 9 8015 (.inr ⟨rfl, by decide +kernel⟩) (by decide) _ rfl (by decide +kernel)
    (by decide +kernel)
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => cases closed
  | _ + 11 => cases closed

end TcpProtoSpec.ProbePutOffWitnesses
