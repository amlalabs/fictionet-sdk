import Http2EngineSpec

namespace Http2Spec.HighWater

/-- Neither initiator's established identifier can move backwards. -/
def Mono (before after : Connection) : Prop :=
  before.localHigh ≤ after.localHigh ∧ before.remoteHigh ≤ after.remoteHigh

theorem Mono.refl (c : Connection) : Mono c c := ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem Mono.trans {a b c : Connection} (first : Mono a b) (next : Mono b c) : Mono a c :=
  ⟨first.1.trans next.1, first.2.trans next.2⟩

theorem Mono.maximum {before after : Connection} (mono : Mono before after) :
    max before.localHigh before.remoteHigh ≤ max after.localHigh after.remoteHigh :=
  Nat.max_le.mpr ⟨mono.1.trans (Nat.le_max_left _ _), mono.2.trans (Nat.le_max_right _ _)⟩

theorem Mono.same {a b c : Connection} (first : Mono a b)
    (localHigh : c.localHigh = b.localHigh) (remoteHigh : c.remoteHigh = b.remoteHigh) :
    Mono a c := ⟨localHigh ▸ first.1, remoteHigh ▸ first.2⟩

theorem Mono.put {a b : Connection} (mono : Mono a b) (id : Nat) (stream : Stream) :
    Mono a (Put b id stream) := mono.same rfl rfl

theorem Mono.establish {a b : Connection} (mono : Mono a b) (id : Nat) (stream : Stream) :
    Mono a (Establish b id stream) := by
  unfold Establish
  split <;> exact ⟨by have := mono.1; simp only [Put]; omega,
    by have := mono.2; simp only [Put]; omega⟩

/-- RFC 9113 section 5.1.1: an identifier at or below an initiator's mark is never
fresh again, since the marks only rise (core's `Admission.not_unused_of_le`). A
stream record erased at retirement therefore cannot be reopened. -/
theorem Mono.not_fresh {before after : Connection} (mono : Mono before after) (d : Direction)
    {id : Nat} (used : id ≤ (if d = .send then before.localHigh else before.remoteHigh)) :
    Fresh after d id = false := by
  cases d
  · have stale : ¬ Admission.Unused (after.localHigh + 1) id :=
      Admission.not_unused_of_le (Nat.succ_le_succ mono.1)
        (by simp only [Admission.unused_iff, ↓reduceIte] at used ⊢; omega)
    simp [Fresh, stale]
  · have stale : ¬ Admission.Unused (after.remoteHigh + 1) id :=
      Admission.not_unused_of_le (Nat.succ_le_succ mono.2)
        (by simp only [Admission.unused_iff, reduceCtorEq, ↓reduceIte] at used ⊢; omega)
    simp [Fresh, stale]

theorem Mono.fail {a b : Connection} (mono : Mono a b) (code : ErrorCode) :
    Mono a (Fail b code).2 := mono.same rfl rfl

theorem Mono.debit {a b : Connection} (mono : Mono a b) (direction : Direction) (message : Message) :
    Mono a (DebitConnection b direction message) := by
  unfold DebitConnection
  split
  · split <;> exact mono.same rfl rfl
  · exact mono

theorem Mono.discard {a b : Connection} (mono : Mono a b) (message : Message) :
    Mono a (DiscardData b message) := by
  unfold DiscardData
  split
  · exact mono.same rfl rfl
  · exact mono

theorem Mono.reset {a b : Connection} (mono : Mono a b) (id : Nat)
    (code : ErrorCode) (send : Bool) : Mono a (Reset b id code send).2 := by
  unfold Reset
  dsimp only
  apply Mono.establish
  exact mono.same rfl rfl

theorem applySetting_highs (c next : Connection) (setting : Http2Spec.Setting)
    (applied : ApplySetting c setting = .ok next) :
    next.localHigh = c.localHigh ∧ next.remoteHigh = c.remoteHigh := by
  cases setting <;> simp only [ApplySetting] at applied
  all_goals repeat' split at applied
  all_goals cases applied
  all_goals exact ⟨rfl, rfl⟩

theorem applySettings_highs (c next : Connection) (settings : List Http2Spec.Setting)
    (applied : ApplySettings c settings = .ok next) :
    next.localHigh = c.localHigh ∧ next.remoteHigh = c.remoteHigh := by
  induction settings generalizing c with
  | nil => cases applied; exact ⟨rfl, rfl⟩
  | cons setting settings ih =>
    simp only [ApplySettings] at applied
    cases single : ApplySetting c setting with
    | error code => simp [single] at applied
    | ok mid =>
      simp only [single] at applied
      have first := applySetting_highs c mid setting single
      have rest := ih mid applied
      exact ⟨rest.1.trans first.1, rest.2.trans first.2⟩

theorem receiveSettings (c : Connection) (settings : List Http2Spec.Setting) :
    Mono c (ReceiveSettings c settings).2 := by
  unfold ReceiveSettings
  split
  · rename_i next applied
    have same := applySettings_highs c next settings applied
    exact (Mono.refl c).same same.1 same.2
  · exact (Mono.refl c).fail _

theorem receiveAck (c : Connection) : Mono c (ReceiveAck c).2 := by
  unfold ReceiveAck
  split
  · exact Mono.refl c
  · split <;> exact (Mono.refl c).same rfl rfl

theorem branch {condition : Prop} [Decidable condition] {before : Connection}
    {left right : Output × Connection}
    (yes : condition → Mono before left.2) (no : ¬condition → Mono before right.2) :
    Mono before (if condition then left else right).2 := by
  split <;> first | apply yes; assumption | apply no; assumption

macro "high_split" : tactic => `(tactic| repeat' (apply branch <;> intro _))

theorem connection_branch {condition : Prop} [Decidable condition] {before left right : Connection}
    (yes : condition → Mono before left) (no : ¬condition → Mono before right) :
    Mono before (if condition then left else right) := by
  split <;> first | apply yes; assumption | apply no; assumption

set_option maxHeartbeats 4000000 in

theorem acceptFrame (c : Connection) (direction : Direction) (id : Nat) (message : Message) :
    Mono c (AcceptFrame c direction id message).2 := by
  have mono := Mono.refl c
  unfold AcceptFrame
  dsimp only [Id.run, Pure.pure]
  apply branch <;> intro zero
  · cases message <;> dsimp only <;> high_split
    all_goals first
      | exact mono
      | exact receiveSettings c _
      | exact receiveAck c
      | (apply connection_branch <;> intro _ <;> exact mono.same rfl rfl)
  · cases message <;> dsimp only <;> high_split
    all_goals first
      | exact mono
      | exact mono.reset _ _ _
      | exact mono.establish _ _
      | exact (mono.debit direction _).discard _
      | exact (mono.debit direction _).establish _ _

theorem closed (choice : Choice) (c : Connection) (id : Nat) (message : Message) :
    Mono c (Closed choice c id message).2 := by
  unfold Closed
  split
  · exact acceptFrame c _ id message
  · exact (((Mono.refl c).debit _ message).discard message).put id _
  · exact (Mono.refl c).fail _
  · exact (Mono.refl c).fail _

theorem handleFrame (choice : Choice) (c : Connection) (direction : Direction)
    (id : Nat) (message : Message) : Mono c (HandleFrame choice c direction id message).2 := by
  have mono := Mono.refl c
  unfold HandleFrame
  apply branch
  · intro _; exact mono.fail _
  · intro _
    apply branch
    · intro _; exact (mono.debit direction message).discard message
    · intro _
      split
      · apply branch
        · intro _; exact closed choice c id message
        · intro _; exact acceptFrame c direction id message
      · exact mono
      · exact mono.fail _
      · split
        · exact mono.fail _
        · apply branch
          · intro _; exact mono.fail _
          · intro _
            exact ((mono.debit direction message).discard message).reset id _ true

theorem protocolFault (choice : Choice) (c : Connection) (id : Nat) (last : Bool) :
    Mono c (ProtocolFault choice c id last).2 := by
  have mono := Mono.refl c
  unfold ProtocolFault
  dsimp only
  high_split
  all_goals first
    | exact closed choice c id (.headers last)
    | exact mono.fail _
    | exact mono.reset _ _ _
    | (apply Mono.reset; exact mono.establish id _)

theorem malformedHeaders (choice : Choice) (c : Connection) (id : Nat) (last : Bool) :
    Mono c (MalformedHeaders choice c id last).2 := by
  unfold MalformedHeaders
  apply branch
  · intro _; exact Mono.refl c
  · intro _
    split
    · exact handleFrame choice c .receive id (.headers last)
    · exact protocolFault choice c id last

theorem malformedPromise (choice : Choice) (c : Connection) (id promised : Nat) :
    Mono c (MalformedPromise choice c id promised).2 := by
  have base := handleFrame choice c .receive id (.pushPromise promised)
  unfold MalformedPromise
  generalize result : HandleFrame choice c .receive id (.pushPromise promised) = pair at base ⊢
  obtain ⟨out, next⟩ := pair
  dsimp only
  high_split
  all_goals first
    | exact base
    | exact base.reset _ _ _

theorem informational (choice : Choice) (c : Connection) (id : Nat) (last : Bool)
    (status : Nat) : Mono c (Informational choice c id last status).2 := by
  unfold Informational
  dsimp only
  apply branch
  · intro _; exact Mono.refl c
  · intro _
    apply branch
    · intro _; exact malformedHeaders choice c id last
    · intro _
      split
      · exact handleFrame choice c .receive id (.headers false)
      · apply branch
        · intro _; exact closed choice c id (.headers false)
        · intro _; exact (Mono.refl c).put id _

theorem sized (choice : Choice) (c : Connection) (id : Nat) (last : Bool) (length : Nat) :
    Mono c (Sized choice c id last length).2 := by
  have base := handleFrame choice c .receive id (.headers last)
  unfold Sized
  apply branch
  · intro _; exact base
  · intro _
    apply branch
    · intro _; exact malformedHeaders choice c id last
    · intro _
      generalize result : HandleFrame choice c .receive id (.headers last) = pair at base ⊢
      obtain ⟨out, next⟩ := pair
      dsimp only
      apply branch
      · intro _; exact base.put id _
      · intro _; exact base

#print axioms acceptFrame
#print axioms handleFrame
#print axioms sized

end Http2Spec.HighWater
