import Http3EngineSpec.LinkedPermission

namespace Http3Engine.Refinement

/-- Once a push has completed, its retained delivery flag cannot disappear
inside the epoch. Actual retirement is recorded by the permission complement. -/
def DeliveryPersistence (before after : Connection) : Prop :=
  before.epoch = after.epoch → ∀ push previous,
    before.pushes push = some previous → previous.delivered = true →
    DiscardedPush after push ∨ ∃ current, after.pushes push = some current ∧ current.delivered = true

theorem DeliveryPersistence.refl (state : Connection) : DeliveryPersistence state state := by
  intro _ push previous found delivered
  exact Or.inr ⟨previous, found, delivered⟩

theorem DeliveryPersistence.keep {before after : Connection} (pushes : after.pushes = before.pushes) :
    DeliveryPersistence before after := by
  intro _ push previous found delivered
  exact Or.inr ⟨previous, pushes ▸ found, delivered⟩

theorem DeliveryPersistence.trans {first middle last : Connection}
    (front : DeliveryPersistence first middle) (back : DeliveryPersistence middle last)
    (frontEpoch : first.epoch ≤ middle.epoch) (backEpoch : middle.epoch ≤ last.epoch)
    (discarded : middle.epoch = last.epoch → ∀ push, DiscardedPush middle push → DiscardedPush last push) :
    DeliveryPersistence first last := by
  intro epoch push previous found delivered
  have firstMiddle : first.epoch = middle.epoch := by omega
  have middleLast : middle.epoch = last.epoch := by omega
  rcases front firstMiddle push previous found delivered with forgotten | ⟨current, present, complete⟩
  · exact Or.inl (discarded middleLast push forgotten)
  · exact back middleLast push current present complete

theorem DeliveryPersistence.putPush (state : Connection) (push : Nat) (next : Push)
    (preserved : ((state.pushes push).getD { firstSeen := state.now }).delivered = true → next.delivered = true) :
    DeliveryPersistence state (Http3Engine.putPush state push next) := by
  intro _ other previous found delivered
  by_cases same : other = push
  · subst other
    exact Or.inr ⟨next, by simp [Http3Engine.putPush], preserved (by simpa [found] using delivered)⟩
  · exact Or.inr ⟨previous, by simpa [Http3Engine.putPush, same] using found, delivered⟩

theorem DeliveryPersistence.retirePush {c : Config} {state : Connection}
    (bounded : PushBound c state) (client : c.role = .client) (push : Nat)
    (retirable : PushRetirable c state push) : DeliveryPersistence state (Http3Engine.retirePush state push) := by
  intro _ other previous found delivered
  by_cases same : other = push
  · subst other
    obtain ⟨original, present, ready, _⟩ := retirable
    rw [found] at present
    cases present
    simp only [client, ite_true] at ready
    obtain ⟨_, id, linked, _, _⟩ := ready
    exact Or.inl ⟨bounded client push previous found (by simp [linked]), by simp [Http3Engine.retirePush]⟩
  · exact Or.inr ⟨previous, by simpa [Http3Engine.retirePush, same] using found, delivered⟩

theorem DeliveryPersistence.earlyRestarted (c : Config) (state : Connection) (epoch : Nat)
    (newer : state.epoch < epoch) : DeliveryPersistence state (Http3Engine.earlyRestarted c state epoch) := by
  intro same
  have : state.epoch = epoch := same
  omega

#print axioms DeliveryPersistence.trans
#print axioms DeliveryPersistence.putPush
#print axioms DeliveryPersistence.retirePush

end Http3Engine.Refinement
