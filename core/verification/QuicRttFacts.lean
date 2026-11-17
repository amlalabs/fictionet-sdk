module

public import RttSpec

@[expose] public section

namespace QuicRttFacts

theorem adjusted_eq (sample minimum delay : Nat) (floor : minimum ≤ sample) :
    RttSpec.Quic.adjusted sample minimum delay =
      if delay ≤ sample - minimum then sample - delay else sample := by
  unfold RttSpec.Quic.adjusted
  have condition : minimum + delay ≤ sample ↔ delay ≤ sample - minimum := by omega
  simp only [condition]

theorem undercut_eq (sample minimum delay : Nat) (floor : minimum ≤ sample) :
    (sample < minimum + delay) = (sample - minimum < delay) := by
  apply propext
  omega

theorem update_count (before : RttSpec.Quic.State) (policies : RttSpec.Quic.Choice)
    (numberSpace : RttSpec.Quic.Space) (confirmed : Bool) (sample delay cap : Nat) :
    (RttSpec.Quic.update before policies numberSpace confirmed sample delay cap).count = before.count := by
  unfold RttSpec.Quic.update
  split
  · rfl
  · dsimp only
    split <;> rfl

theorem count_form (before : RttSpec.Quic.State) (ack : RttSpec.Quic.Ack) :
    RttSpec.Quic.acknowledgedCount before ack =
      if !(RttSpec.Quic.newlyAcknowledged ack).isEmpty && (!ack.client || ack.peerValidated)
      then 0 else before.count := by
  unfold RttSpec.Quic.acknowledgedCount
  cases he : (RttSpec.Quic.newlyAcknowledged ack).isEmpty <;>
    cases hc : ack.client <;> cases hv : ack.peerValidated <;> simp_all

/-- The fields of a sent record that the sample reads. -/
def timing (record : RttSpec.Quic.Packet) : Nat × Nat × Nat :=
  (record.number, record.path, record.sentAt)

def highestStep (best : Option RttSpec.Quic.Packet) (record : RttSpec.Quic.Packet) :
    Option RttSpec.Quic.Packet :=
  match best with
  | some kept => if record.number ≤ kept.number then best else some record
  | none => some record

theorem highest_fold (packets : List RttSpec.Quic.Packet) :
    RttSpec.Quic.highest packets = packets.foldl highestStep none := by
  unfold RttSpec.Quic.highest highestStep
  rfl

/-- The pass over newly acknowledged packets, seen through `timing`. -/
def statsStep (acc : Bool × Option (Nat × Nat × Nat)) (record : RttSpec.Quic.Packet) :
    Bool × Option (Nat × Nat × Nat) :=
  (acc.1 || record.eliciting,
    match acc.2 with
    | some kept => if record.number ≤ kept.1 then acc.2 else some (timing record)
    | none => some (timing record))

theorem stats_fold (packets : List RttSpec.Quic.Packet) (eliciting : Bool)
    (best : Option RttSpec.Quic.Packet) :
    packets.foldl statsStep (eliciting, best.map timing) =
      (eliciting || packets.any (·.eliciting), (packets.foldl highestStep best).map timing) := by
  induction packets generalizing eliciting best with
  | nil => simp
  | cons record rest ih =>
    have step : statsStep (eliciting, best.map timing) record =
        (eliciting || record.eliciting, (highestStep best record).map timing) := by
      cases best with
      | none => rfl
      | some kept =>
        simp only [statsStep, highestStep, Option.map_some, timing]
        split <;> rfl
    simp only [List.foldl_cons, step, ih, List.any_cons, Bool.or_assoc]

theorem highest_isSome (packets : List RttSpec.Quic.Packet) (best : Option RttSpec.Quic.Packet) :
    (packets.foldl highestStep best).isSome = (best.isSome || !packets.isEmpty) := by
  induction packets generalizing best with
  | nil => simp
  | cons record rest ih =>
    have some : (highestStep best record).isSome = true := by
      cases best with
      | none => rfl
      | some kept => simp only [highestStep]; split <;> rfl
    simp [List.foldl_cons, ih, some]

theorem sample_form (ack : RttSpec.Quic.Ack) :
    RttSpec.Quic.sample ack =
      if ack.receivedAt > ack.processedAt then none else
      if !ack.newly.any (·.eliciting) then none else
      match (ack.newly.foldl highestStep none).map timing with
      | none => none
      | some (number, path, sentAt) =>
        if number != ack.largest then none else
        if path != ack.path then none else
        if ack.receivedAt < sentAt then none else
        if !ack.confirmed && ack.delayedForKeys then some (ack.receivedAt - sentAt)
        else some (ack.processedAt - sentAt) := by
  unfold RttSpec.Quic.sample RttSpec.Quic.newlyAcknowledged
  rw [highest_fold]
  cases (ack.newly.foldl highestStep none) <;> rfl

def base (cfg : RttSpec.Quic.Config) (before : RttSpec.Quic.State)
    (space : RttSpec.Quic.Space) (confirmed : Bool) (delay : Nat) : Nat :=
  before.smoothed + max (4 * before.variation) cfg.granularity +
    if space = .application ∧ confirmed = true then delay else 0

theorem pto_form (cfg : RttSpec.Quic.Config) (before : RttSpec.Quic.State)
    (space : RttSpec.Quic.Space) (confirmed : Bool) (delay idle start : Nat) :
    RttSpec.Quic.ptoWithin cfg before space confirmed delay idle start =
      if start + base cfg before space confirmed delay * 2^before.count < idle then
        .deadline (start + base cfg before space confirmed delay * 2^before.count)
      else .lifetime idle := by rfl

theorem fits_deadline (duration count idle start : Nat) (clock : idle < 2^64) :
    start + duration * 2^count < idle ↔
      start < idle ∧ (duration = 0 ∨
        count < 64 ∧ duration ≤ (idle - start - 1) / 2^count) := by
  have positive : 0 < 2^count := Nat.two_pow_pos count
  constructor
  · intro h
    refine ⟨by omega, ?_⟩
    by_cases zero : duration = 0
    · exact Or.inl zero
    · right
      have power : duration * 2^count < 2^64 := by omega
      have lo : 2^count ≤ duration * 2^count := Nat.le_mul_of_pos_left _ (by omega)
      have bound : count < 64 := by
        by_cases hcount : count < 64
        · exact hcount
        · have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 64 ≤ count)
          omega
      refine ⟨bound, (Nat.le_div_iff_mul_le positive).mpr ?_⟩
      omega
  · rintro ⟨startFits, zero | ⟨_, fits⟩⟩
    · simp [zero, startFits]
    · have := (Nat.le_div_iff_mul_le positive).mp fits
      omega

def clip (idle : Nat) (selected : Option (RttSpec.Quic.Space × Nat)) :
    Option RttSpec.Quic.ArmOutcome :=
  selected.map fun (space, time) =>
    if time < idle then .deadline space time else .lifetime idle

def insert (idle : Nat) (space : RttSpec.Quic.Space) (time : Nat)
    (selected : Option RttSpec.Quic.ArmOutcome) : Option RttSpec.Quic.ArmOutcome :=
  if time < idle then
    match selected with
    | some (.deadline _ earlier) =>
      if earlier ≤ time then selected else some (.deadline space time)
    | _ => some (.deadline space time)
  else
    match selected with
    | none => some (.lifetime idle)
    | some _ => selected

def choose (space : RttSpec.Quic.Space) (next : RttSpec.TimerOutcome)
    (selected : Option RttSpec.Quic.ArmOutcome) : Option RttSpec.Quic.ArmOutcome :=
  match next with
  | .lifetime time =>
    match selected with
    | none => some (.lifetime time)
    | some _ => selected
  | .deadline time =>
    match selected with
    | some (.deadline _ earlier) =>
      if earlier ≤ time then selected else some (.deadline space time)
    | _ => some (.deadline space time)

theorem insert_via_timer (idle start duration : Nat) (space : RttSpec.Quic.Space)
    (selected : Option RttSpec.Quic.ArmOutcome) :
    insert idle space (start + duration) selected =
      choose space (RttSpec.withinLifetime idle start duration) selected := by
  unfold insert RttSpec.withinLifetime
  split <;> rfl

theorem clip_insert (idle : Nat) (space : RttSpec.Quic.Space) (time : Nat)
    (selected : Option (RttSpec.Quic.Space × Nat)) :
    clip idle (match selected with
      | none => some (space, time)
      | some (_, earlier) => if time < earlier then some (space, time) else selected) =
      insert idle space time (clip idle selected) := by
  cases selected with
  | none => simp [clip, insert]; split <;> rfl
  | some old =>
    rcases old with ⟨oldSpace, earlier⟩
    by_cases timeFits : time < idle <;> by_cases oldFits : earlier < idle <;>
      by_cases earlierTime : time < earlier <;> by_cases oldLe : earlier ≤ time
    all_goals first | omega | simp only [clip, insert, timeFits, oldFits, earlierTime, oldLe,
      Option.map_some, ↓reduceIte]

def armStep (cfg : RttSpec.Quic.Config) (before : RttSpec.Quic.State)
    (confirmed : Bool) (delay idle : Nat) (selected : Option RttSpec.Quic.ArmOutcome)
    (candidate : RttSpec.Quic.TimerCandidate) : Option RttSpec.Quic.ArmOutcome :=
  if !RttSpec.Quic.eligibleTimer confirmed candidate then selected else
    insert idle candidate.space
      (candidate.lastSent + RttSpec.Quic.pto cfg before candidate.space confirmed delay) selected

theorem armStep_timer (cfg : RttSpec.Quic.Config) (before : RttSpec.Quic.State)
    (confirmed : Bool) (delay idle : Nat) (selected : Option RttSpec.Quic.ArmOutcome)
    (candidate : RttSpec.Quic.TimerCandidate) :
    armStep cfg before confirmed delay idle selected candidate =
      if !RttSpec.Quic.eligibleTimer confirmed candidate then selected else
        choose candidate.space
          (RttSpec.Quic.ptoWithin cfg before candidate.space confirmed delay idle candidate.lastSent)
          selected := by
  unfold armStep
  rw [insert_via_timer]
  rfl

theorem arm_fold (cfg : RttSpec.Quic.Config) (before : RttSpec.Quic.State)
    (confirmed : Bool) (delay idle : Nat) (candidates : List RttSpec.Quic.TimerCandidate)
    (selected : Option (RttSpec.Quic.Space × Nat)) :
    clip idle (candidates.foldl (fun selected candidate =>
      if !RttSpec.Quic.eligibleTimer confirmed candidate then selected else
      let time := candidate.lastSent + RttSpec.Quic.pto cfg before candidate.space confirmed delay
      match selected with
      | none => some (candidate.space, time)
      | some (_, earlier) => if time < earlier then some (candidate.space, time) else selected)
      selected) =
    candidates.foldl (armStep cfg before confirmed delay idle) (clip idle selected) := by
  induction candidates generalizing selected with
  | nil => rfl
  | cons candidate rest ih =>
    simp only [List.foldl_cons, ih, armStep]
    split
    · rfl
    · rw [clip_insert]

theorem arm_form (cfg : RttSpec.Quic.Config) (before : RttSpec.Quic.State)
    (confirmed : Bool) (delay idle : Nat) (loss : Option Nat)
    (candidates : List RttSpec.Quic.TimerCandidate) :
    RttSpec.Quic.armWithin cfg before confirmed delay loss candidates idle =
      if loss.isSome then none else
        candidates.foldl (armStep cfg before confirmed delay idle) none := by
  unfold RttSpec.Quic.armWithin RttSpec.Quic.arm
  split
  · rfl
  · exact arm_fold cfg before confirmed delay idle candidates none

#print axioms fits_deadline
#print axioms stats_fold
#print axioms highest_isSome
#print axioms sample_form
#print axioms arm_form

end QuicRttFacts
