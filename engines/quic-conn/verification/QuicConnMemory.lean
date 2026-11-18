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
only replace it with a token an Initial packet carries (`InitialTokenFits`).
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

/-- A step retains the prior token or replaces it with one an Initial packet carries
(`InitialTokenFits`, at most 1200 bytes). -/
theorem step_token_bound {s t : Machine} {event : Event} {out : List Effect}
    (step : Step s event out t) : t.token.length ≤ max s.token.length 1200 := by
  cases step <;> try exact Nat.le_max_left _ _
  case receive frames _ _ =>
    have same := (frames_token_same frames).trans (apply_generation_token_same _ _)
    simp only [creditNew, observePath]
    split <;> simpa only [recordReceive, discard, same] using
      (Nat.le_max_left s.token.length 1200)
  case send =>
    rw [record_send_token_same]
    exact Nat.le_max_left _ _
  case acked =>
    rw [acknowledge_token_same]
    exact Nat.le_max_left _ _
  case lost =>
    rw [lose_token_same]
    exact Nat.le_max_left _ _
  case retry =>
    have := (initial_token_fits_iff _ _).1 ‹InitialTokenFits _ _›
    exact Nat.le_trans (show _ ≤ 1200 by dsimp only; omega) (Nat.le_max_right _ _)

/-- Across every input sequence, token storage stays inside trusted setup or
1200 bytes (`InitialTokenFits`). -/
theorem run_token_bound (run : Run) (n : Nat) :
    (run.state n).token.length ≤
      max (run.state 0).token.length 1200 := by
  induction n with
  | zero => exact Nat.le_max_left _ _
  | succ n ih =>
    rcases run.valid n with step | ⟨_, same, _⟩
    · have bounded := step_token_bound step
      exact Nat.le_trans bounded (Nat.max_le_of_le_of_le ih (Nat.le_max_right _ _))
    · rw [same]
      exact ih

/-! ## Fields only the start, a Retry and a processed packet write

The local connection ID, the role and the ECN counts. -/

/-- The fields `token_fits` and `ecn_counts_fit` read. -/
private def Kept (s t : Machine) : Prop :=
  t.localId = s.localId ∧ t.role = s.role ∧ t.ecnCounts = s.ecnCounts ∧ t.token = s.token

private theorem Kept.trans {a b c : Machine} (h : Kept b c) (g : Kept a b) : Kept a c :=
  ⟨h.1.trans g.1, h.2.1.trans g.2.1, h.2.2.1.trans g.2.2.1, h.2.2.2.trans g.2.2.2⟩

private theorem frame_kept {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (step : FrameStep s p f out t) : Kept s t := by
  cases step <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem frames_kept {s t : Machine} {p : Packet} {frames : List Frame}
    {out : List Effect} (steps : Frames s p frames (.ok out t)) : Kept s t := by
  generalize result : Outcome.ok out t = outcome at steps
  induction steps generalizing out t with
  | nil => cases result; exact ⟨rfl, rfl, rfl, rfl⟩
  | stop => cases result; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons _ step _ ih =>
    cases result
    exact (ih rfl).trans (frame_kept step)
  | later => cases result
  | fail => cases result

private theorem acknowledge_kept (s : Machine) (space : Space) (frames : List Frame) :
    Kept s (acknowledge s space frames) := by
  unfold acknowledge
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons f frames ih =>
    have same := ih (acknowledgeFrame s space f)
    refine same.trans ?_
    cases f <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem lose_kept (s : Machine) (record : Sent) : Kept s (lose s record) := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons f frames ih =>
    have same := ih (loseFrame s f)
    refine same.trans ?_
    cases f <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem record_send_kept (s : Machine) (space : Space) (number bytes : Nat)
    (header : Header) (frames : List Frame) :
    Kept s (recordSend s space number bytes header frames) := by
  have base : ∀ (address : Address) (s : Machine),
      Kept s (frames.foldl (sendFrameState address) s) := by
    intro address
    induction frames with
    | nil => intro s; exact ⟨rfl, rfl, rfl, rfl⟩
    | cons f frames ih =>
      intro s
      refine (ih (sendFrameState address s f)).trans ?_
      cases f <;> exact ⟨rfl, rfl, rfl, rfl⟩
  simp only [recordSend]
  split <;> exact base _ _

private theorem apply_generation_kept (s : Machine) (p : Packet) : Kept s (applyGeneration s p) := by
  unfold applyGeneration
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every step keeps the four fields, except that a Retry replaces the token
(`Step.retry`) and a processed packet raises an ECN count (`Step.receive`). -/
private theorem step_kept {s t : Machine} {ev : Event} {out : List Effect}
    (h : Step s ev out t) :
    Kept s t ∨
    (t.localId = s.localId ∧ t.role = s.role ∧ t.ecnCounts = s.ecnCounts ∧
      InitialTokenFits s.localId t.token) ∨
    (t.localId = s.localId ∧ t.role = s.role ∧ t.token = s.token ∧
      ∃ p, ¬ EcnFull s p ∧
        t.ecnCounts = setAt s.ecnCounts p.space (countEcn (s.ecnCounts p.space) p.ecn)) := by
  cases h
  case receive =>
    have frames := ‹Frames (applyGeneration s _) _ _ (.ok _ _)›
    have capacity := ‹¬ ReceiveFull s _›
    have k := (frames_kept frames).trans (apply_generation_kept s _)
    refine .inr (.inr ⟨?_, ?_, ?_, _, fun full => capacity (.inl full), ?_⟩) <;>
      simp only [creditNew, observePath] <;> split <;>
      simp [recordReceive, discard, k.1, k.2.1, k.2.2.1, k.2.2.2]
  case send => exact .inl (record_send_kept _ _ _ _ _ _)
  case acked => exact .inl (acknowledge_kept _ _ _ |>.trans ⟨rfl, rfl, rfl, rfl⟩)
  case lost => exact .inl (lose_kept _ _ |>.trans ⟨rfl, rfl, rfl, rfl⟩)
  case retry => exact .inr (.inl ⟨rfl, rfl, rfl, ‹InitialTokenFits _ _›⟩)
  all_goals exact .inl ⟨rfl, rfl, rfl, rfl⟩

/-- RFC 9000 sections 8.1.2 and 14.1, engine choice `InitialTokenFits`: a client
can always fit its token in an Initial packet. -/
theorem token_fits {s : Machine} (r : Reachable s) (client : s.role = .client) :
    InitialTokenFits s.localId s.token := by
  induction r with
  | start _ _ fits =>
      simp only [initial] at client ⊢
      simpa [client] using fits client
  | step _ h ih =>
      rcases step_kept h with k | ⟨id, role, -, fits⟩ | ⟨id, role, token, -⟩
      · rw [k.1, k.2.2.2]; exact ih (k.2.1 ▸ client)
      · rw [id]; exact fits
      · rw [id, token]; exact ih (role ▸ client)

/-- RFC 9000 sections 16 and 19.3.2: the ECN counts of every space fit their
variable-length integers. -/
def EcnFit (s : Machine) : Prop :=
  ∀ space, (s.ecnCounts space).ect0 < 2^62 ∧ (s.ecnCounts space).ect1 < 2^62 ∧
    (s.ecnCounts space).ce < 2^62

/-- RFC 9000 section 19.3.2: every ECN count the connection holds fits its field. -/
theorem ecn_counts_fit {s : Machine} (r : Reachable s) : EcnFit s := by
  induction r with
  | start => intro space; simp [initial]
  | step _ h ih =>
      rcases step_kept h with k | ⟨-, -, counts, -⟩ | ⟨-, -, -, p, room, counts⟩
      · rw [EcnFit, k.2.2.1]; exact ih
      · rw [EcnFit, counts]; exact ih
      · intro space
        rw [counts]
        by_cases same : space = p.space
        · subst same
          have old := ih p.space
          simp only [setAt_same]
          unfold EcnFull at room
          unfold countEcn
          split <;> simp_all <;> omega
        · rw [setAt_other _ _ _ _ same]
          exact ih space

#print axioms token_fits
#print axioms ecn_counts_fit
#print axioms acknowledge_control_nodup
#print axioms acknowledgeFrame_completed
#print axioms acknowledgeFrame_control_idempotent
#print axioms reachable_control_nodup
#print axioms reachable_control_count
#print axioms newConnectionId_retire_bound
#print axioms retire_bound
#print axioms run_token_bound

end QuicConnSpec
