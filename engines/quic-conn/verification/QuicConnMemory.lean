import QuicConnProgress

/-!
# QUIC connection completion records

An acknowledged control frame can occur in several packets, and a recovery
notification can be repeated. Neither circumstance may retain another copy
of the same completion record (RFC 9000 section 13.3).

These lemmas cover completion records only. They are not a memory bound for
the whole connection: address accounting, packet histories, and pending
responses still require their own admission and retirement policies.

The token bound below covers an accepted Retry token. Trusted setup can
provide an arbitrary token from an earlier connection; later peer input can
only replace it with a token fitting the configured UDP receive limit.
-/

namespace QuicConnSpec

open QuicSpec

private theorem insert_nodup {frames : List Frame} (h : frames.Nodup) (f : Frame) :
    (frames.insert f).Nodup := by
  by_cases present : f ∈ frames
  · simpa [List.insert_of_mem present] using h
  · simpa [List.insert_of_not_mem present] using (List.nodup_cons.mpr ⟨present, h⟩)

/-- A control completion is retained once, even when another copy is acknowledged. -/
theorem acknowledgeFrame_control_nodup (s : Machine) (space : Space) (f : Frame)
    (h : s.controlAcked.Nodup) : (acknowledgeFrame s space f).controlAcked.Nodup := by
  cases f <;> first
    | exact h
    | exact insert_nodup h _

/-- Processing a packet acknowledgment does not duplicate completion records. -/
theorem acknowledge_control_nodup (s : Machine) (space : Space) (frames : List Frame)
    (h : s.controlAcked.Nodup) : (acknowledge s space frames).controlAcked.Nodup := by
  induction frames generalizing s with
  | nil => exact h
  | cons f frames ih =>
    exact ih (acknowledgeFrame s space f) (acknowledgeFrame_control_nodup s space f h)

/-- A previously completed frame cannot enlarge the completion record list. -/
theorem acknowledgeFrame_completed (s : Machine) (space : Space) (f : Frame)
    (completed : f ∈ s.controlAcked) :
    (acknowledgeFrame s space f).controlAcked = s.controlAcked := by
  cases f <;> first
    | rfl
    | exact List.insert_of_mem completed

/-- The first acknowledgment records the frame; every following one retains that list. -/
theorem acknowledgeFrame_control_idempotent (s : Machine) (space : Space) (f : Frame) :
    (acknowledgeFrame (acknowledgeFrame s space f) space f).controlAcked =
      (acknowledgeFrame s space f).controlAcked := by
  cases f <;> first
    | rfl
    | exact List.insert_of_mem List.mem_insert_self

private theorem frame_control_same {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (step : FrameStep s p f out t) : t.controlAcked = s.controlAcked := by
  cases step <;> rfl

private theorem frames_control_same {s t : Machine} {p : Packet} {frames : List Frame}
    {out : List Effect} (steps : Frames s p frames (.ok out t)) :
    t.controlAcked = s.controlAcked := by
  generalize result : Outcome.ok out t = outcome at steps
  induction steps generalizing out t with
  | nil => cases result; rfl
  | stop => cases result; rfl
  | cons _ step _ ih =>
    cases result
    exact (ih rfl).trans (frame_control_same step)
  | later => cases result
  | fail => cases result

private theorem lose_control_same (s : Machine) (record : Sent) :
    (lose s record).controlAcked = s.controlAcked := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => rfl
  | cons f frames ih =>
    have same := ih (loseFrame s f)
    cases f <;> exact same

private theorem send_control_same (address : Address) (s : Machine) (frames : List Frame) :
    (frames.foldl (sendFrameState address) s).controlAcked = s.controlAcked := by
  induction frames generalizing s with
  | nil => rfl
  | cons f frames ih =>
    have same := ih (sendFrameState address s f)
    cases f <;> exact same

private theorem record_send_control_same (s : Machine) (space : Space) (number bytes : Nat)
    (header : Header) (frames : List Frame) :
    (recordSend s space number bytes header frames).controlAcked = s.controlAcked := by
  simp only [recordSend]
  split <;> exact send_control_same _ _ _

private theorem apply_generation_control_same (s : Machine) (p : Packet) :
    (applyGeneration s p).controlAcked = s.controlAcked := by
  unfold applyGeneration
  split
  · rfl
  · split <;> rfl

/-- Every connection transition keeps the completion records free of duplicates. -/
theorem step_control_nodup {s t : Machine} {event : Event} {out : List Effect}
    (step : Step s event out t) (h : s.controlAcked.Nodup) : t.controlAcked.Nodup := by
  cases step <;> try exact h
  case receive frames _ _ =>
    have same := (frames_control_same frames).trans (apply_generation_control_same _ _)
    simp only [creditNew, observePath]
    split <;> simpa only [recordReceive, discard, same] using h
  case send =>
    rw [record_send_control_same]
    exact h
  case acked => exact acknowledge_control_nodup _ _ _ h
  case lost =>
    rw [lose_control_same]
    exact h

/-- From a valid start, no input sequence can retain duplicate completion records. -/
theorem reachable_control_nodup {s : Machine} (reachable : Reachable s) : s.controlAcked.Nodup := by
  induction reachable with
  | start => exact List.nodup_nil
  | step _ step ih => exact step_control_nodup step ih

/-- A fixed control frame occupies at most one completion entry in every reachable state. -/
theorem reachable_control_count {s : Machine} (reachable : Reachable s) (f : Frame) :
    s.controlAcked.count f ≤ 1 :=
  List.nodup_iff_count.mp (reachable_control_nodup reachable) f

/-- A successfully processed peer connection ID cannot exceed the local retirement backlog. -/
theorem newConnectionId_retire_bound {s t : Machine} {p : Packet} {out : List Effect}
    {sequence retire : Nat} {cid token : List UInt8}
    (step : FrameStep s p (.newConnectionId sequence retire cid token) out t) :
    RetireBacklog t ≤ 2 * s.config.activeIdLimit := by
  cases step with
  | newConnectionId _ _ backlog => exact backlog
  | stream kind _ => cases kind

/-- A local retirement is enabled only with space for its unacknowledged obligation. -/
theorem retire_bound {s t : Machine} {out : List Effect} {sequence : Nat}
    (step : Step s (.retire sequence) out t) :
    RetireBacklog t ≤ 2 * s.config.activeIdLimit := by
  cases step with
  | retire _ _ _ _ room => exact room

private theorem frame_token_same {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (step : FrameStep s p f out t) : t.token = s.token := by
  cases step <;> rfl

private theorem frames_token_same {s t : Machine} {p : Packet} {frames : List Frame}
    {out : List Effect} (steps : Frames s p frames (.ok out t)) : t.token = s.token := by
  generalize result : Outcome.ok out t = outcome at steps
  induction steps generalizing out t with
  | nil => cases result; rfl
  | stop => cases result; rfl
  | cons _ step _ ih =>
    cases result
    exact (ih rfl).trans (frame_token_same step)
  | later => cases result
  | fail => cases result

private theorem acknowledge_token_same (s : Machine) (space : Space) (frames : List Frame) :
    (acknowledge s space frames).token = s.token := by
  induction frames generalizing s with
  | nil => rfl
  | cons f frames ih =>
    have same := ih (acknowledgeFrame s space f)
    cases f <;> exact same

private theorem lose_token_same (s : Machine) (record : Sent) : (lose s record).token = s.token := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => rfl
  | cons f frames ih =>
    have same := ih (loseFrame s f)
    cases f <;> exact same

private theorem send_token_same (address : Address) (s : Machine) (frames : List Frame) :
    (frames.foldl (sendFrameState address) s).token = s.token := by
  induction frames generalizing s with
  | nil => rfl
  | cons f frames ih =>
    have same := ih (sendFrameState address s f)
    cases f <;> exact same

private theorem record_send_token_same (s : Machine) (space : Space) (number bytes : Nat)
    (header : Header) (frames : List Frame) :
    (recordSend s space number bytes header frames).token = s.token := by
  simp only [recordSend]
  split <;> exact send_token_same _ _ _

private theorem apply_generation_token_same (s : Machine) (p : Packet) :
    (applyGeneration s p).token = s.token := by
  unfold applyGeneration
  split
  · rfl
  · split <;> rfl

/-- A step retains the prior token or replaces it with one inside the receive limit. -/
theorem step_token_bound {s t : Machine} {event : Event} {out : List Effect}
    (step : Step s event out t) : t.token.length ≤ max s.token.length s.config.maxUdpPayload := by
  cases step <;> try exact Nat.le_max_left _ _
  case receive frames _ _ =>
    have same := (frames_token_same frames).trans (apply_generation_token_same _ _)
    simp only [creditNew, observePath]
    split <;> simpa only [recordReceive, discard, same] using
      (Nat.le_max_left s.token.length s.config.maxUdpPayload)
  case send =>
    rw [record_send_token_same]
    exact Nat.le_max_left _ _
  case acked =>
    rw [acknowledge_token_same]
    exact Nat.le_max_left _ _
  case lost =>
    rw [lose_token_same]
    exact Nat.le_max_left _ _
  case retry => exact Nat.le_trans (by assumption : _ ≤ s.config.maxUdpPayload) (Nat.le_max_right _ _)

/-- Across every input sequence, token storage stays inside trusted setup or the initial
configuration's UDP receive limit. -/
theorem run_token_bound (run : Run) (n : Nat) :
    (run.state n).token.length ≤
      max (run.state 0).token.length (run.state 0).config.maxUdpPayload := by
  induction n with
  | zero => exact Nat.le_max_left _ _
  | succ n ih =>
    rcases run.valid n with step | ⟨_, same, _⟩
    · have bounded := step_token_bound step
      rw [run_config run n] at bounded
      exact Nat.le_trans bounded (Nat.max_le_of_le_of_le ih (Nat.le_max_right _ _))
    · rw [same]
      exact ih

#print axioms acknowledge_control_nodup
#print axioms acknowledgeFrame_completed
#print axioms acknowledgeFrame_control_idempotent
#print axioms reachable_control_nodup
#print axioms reachable_control_count
#print axioms newConnectionId_retire_bound
#print axioms retire_bound
#print axioms run_token_bound

end QuicConnSpec
