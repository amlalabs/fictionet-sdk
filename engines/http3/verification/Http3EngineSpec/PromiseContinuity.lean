import Http3EngineSpec.CompletedPushHistory
import Http3EngineSpec.PushHistory
import Http3EngineSpec.LinkedPermission
import Http3EngineSpec.DeliveryPersistence

namespace Http3Engine.Refinement

/-- A declared push already attached to a stream keeps its declaration
and backlink until actual consumption/retirement, or the connection epoch
changes. The comparison ignores QPACK's representation-only N annotation. -/
structure PromiseContinuity (before after : Connection) : Prop where
  epoch : before.epoch ≤ after.epoch
  discarded : before.epoch = after.epoch → ∀ push, DiscardedPush before push → DiscardedPush after push
  declared : before.epoch = after.epoch → ∀ push previous,
    before.pushes push = some previous → previous.fields.map protocolFields ≠ none → previous.stream ≠ none →
    DiscardedPush after push ∨ ∃ current, after.pushes push = some current ∧
      current.fields.map protocolFields = previous.fields.map protocolFields ∧ current.stream = previous.stream
  permissions : LinkedPermission before → LinkedPermission after
  delivery : DeliveryPersistence before after

theorem PromiseContinuity.refl (state : Connection) : PromiseContinuity state state := by
  refine ⟨le_refl _, fun _ _ valid => valid, ?_, fun valid => valid, .refl state⟩
  intro _ push previous found _ _
  exact Or.inr ⟨previous, found, rfl, rfl⟩

theorem PromiseContinuity.keep {before after : Connection}
    (epoch : after.epoch = before.epoch) (pushes : after.pushes = before.pushes)
    (maximum : after.sentMaximumPush = before.sentMaximumPush)
    (permissions : after.pushPermissions = before.pushPermissions) : PromiseContinuity before after := by
  refine ⟨by omega, ?_, ?_, ?_, .keep pushes⟩
  · intro _ push discarded
    simpa only [DiscardedPush, grantedPushes, maximum, permissions] using discarded
  · intro _ push previous found _ _
    exact Or.inr ⟨previous, pushes ▸ found, rfl, rfl⟩
  · simpa only [LinkedPermission, pushes, permissions] using (fun proof : LinkedPermission before => proof)

theorem PromiseContinuity.trans {first middle last : Connection}
    (front : PromiseContinuity first middle) (back : PromiseContinuity middle last) :
    PromiseContinuity first last := by
  refine ⟨front.epoch.trans back.epoch, ?_, ?_, fun valid => back.permissions (front.permissions valid),
    front.delivery.trans back.delivery front.epoch back.epoch back.discarded⟩
  · intro epoch push discarded
    have firstMiddle : first.epoch = middle.epoch := by have := front.epoch; have := back.epoch; omega
    have middleLast : middle.epoch = last.epoch := by omega
    exact back.discarded middleLast push (front.discarded firstMiddle push discarded)
  · intro epoch push previous found known attached
    have firstMiddle : first.epoch = middle.epoch := by have := front.epoch; have := back.epoch; omega
    have middleLast : middle.epoch = last.epoch := by omega
    rcases front.declared firstMiddle push previous found known attached with discarded | ⟨current, present, fields, stream⟩
    · exact Or.inl (back.discarded middleLast push discarded)
    · rcases back.declared middleLast push current present (fields ▸ known) (stream ▸ attached) with
        discarded | ⟨final, finalFound, finalFields, finalStream⟩
      · exact Or.inl discarded
      · exact Or.inr ⟨final, finalFound, finalFields.trans fields, finalStream.trans stream⟩

theorem PromiseContinuity.putStream (state : Connection) (id : Nat) (row : Stream) :
    PromiseContinuity state (Http3Engine.putStream state id row) := .keep rfl rfl rfl rfl

theorem PromiseContinuity.emit (state : Connection) (lower : List Lower := []) (upper : List Upper := []) :
    PromiseContinuity state (Http3Engine.emit state lower upper) := .keep rfl rfl rfl rfl

theorem PromiseContinuity.connectionError (state : Connection) (error : Error) :
    PromiseContinuity state (Http3Engine.connectionError state error) := .keep rfl rfl rfl rfl

theorem PromiseContinuity.emitControl (state : Connection) (frame : Frame) :
    PromiseContinuity state (Http3Engine.emitControl state frame) := by
  unfold Http3Engine.emitControl
  split <;> exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.putPush (state : Connection) (id : Nat) (next : Push)
    (fields : next.fields.map protocolFields = ((state.pushes id).getD { firstSeen := state.now }).fields.map protocolFields)
    (stream : next.stream = ((state.pushes id).getD { firstSeen := state.now }).stream)
    (delivered : ((state.pushes id).getD { firstSeen := state.now }).delivered = true → next.delivered = true) :
    PromiseContinuity state (Http3Engine.putPush state id next) := by
  refine ⟨le_refl _, fun _ _ valid => valid, ?_, fun valid => valid.putPushSame id next stream,
    .putPush state id next delivered⟩
  intro _ push previous found _ _
  by_cases equal : push = id
  · subst push
    exact Or.inr ⟨next, by simp [Http3Engine.putPush], by simpa [found] using fields, by simpa [found] using stream⟩
  · exact Or.inr ⟨previous, by simpa [Http3Engine.putPush, equal] using found, rfl, rfl⟩

theorem PromiseContinuity.putPushCompatible (state : Connection) (id : Nat) (next : Push)
    (fields : ((state.pushes id).getD { firstSeen := state.now }).fields.map protocolFields = none ∨
      next.fields.map protocolFields = ((state.pushes id).getD { firstSeen := state.now }).fields.map protocolFields)
    (stream : ((state.pushes id).getD { firstSeen := state.now }).stream = none ∨
      next.stream = ((state.pushes id).getD { firstSeen := state.now }).stream)
    (fresh : ((state.pushes id).getD { firstSeen := state.now }).stream = none →
      next.stream ≠ none → id ∈ state.pushPermissions)
    (delivered : ((state.pushes id).getD { firstSeen := state.now }).delivered = true → next.delivered = true) :
    PromiseContinuity state (Http3Engine.putPush state id next) := by
  refine ⟨le_refl _, fun _ _ valid => valid, ?_, fun valid => valid.putPushCompatible id next stream fresh,
    .putPush state id next delivered⟩
  intro _ push previous found known attached
  by_cases equal : push = id
  · subst push
    have sameFields : next.fields.map protocolFields = previous.fields.map protocolFields := by
      rcases fields with missing | same
      · exact False.elim (known (by simpa [found] using missing))
      · simpa [found] using same
    have sameStream : next.stream = previous.stream := by
      rcases stream with missing | same
      · exact False.elim (attached (by simpa [found] using missing))
      · simpa [found] using same
    exact Or.inr ⟨next, by simp [Http3Engine.putPush], sameFields, sameStream⟩
  · exact Or.inr ⟨previous, by simpa [Http3Engine.putPush, equal] using found, rfl, rfl⟩

theorem PromiseContinuity.abandon (c : Config) (state : Connection) (id : Nat) :
    PromiseContinuity state (Http3Engine.abandon c state id) := by
  unfold Http3Engine.abandon
  repeat' split
  all_goals exact .keep rfl rfl rfl rfl

theorem PromiseContinuity.cancelStream (c : Config) (state : Connection) (id : Nat)
    (error : Error) (known : Bool := false) :
    PromiseContinuity state (Http3Engine.cancelStream c state id error known) := by
  unfold Http3Engine.cancelStream
  split
  · exact .refl state
  · rename_i row found
    dsimp only
    apply PromiseContinuity.trans ?_ (.emit _ _ _)
    split
    · split
      · exact (PromiseContinuity.putStream state id _).trans (PromiseContinuity.abandon c _ id)
      · rename_i previous present
        apply ((PromiseContinuity.putStream state id _).trans (PromiseContinuity.abandon c _ id)).trans
        apply PromiseContinuity.putPush
        · simp [present]
        · simp [present]
        · simp [present]
    all_goals exact (PromiseContinuity.putStream state id _).trans (PromiseContinuity.abandon c _ id)

theorem PromiseContinuity.retirePush {c : Config} {state : Connection}
    (bounded : PushBound c state) (client : c.role = .client) (id : Nat)
    (retirable : PushRetirable c state id) : PromiseContinuity state (Http3Engine.retirePush state id) := by
  refine ⟨le_refl _, ?_, ?_, fun valid => valid.retirePush id, .retirePush bounded client id retirable⟩
  · intro _ push discarded
    exact ⟨discarded.1, by simpa only [Http3Engine.retirePush, List.mem_filter, not_and] using fun member _ => discarded.2 member⟩
  · intro _ push previous found known attached
    by_cases equal : push = id
    · subst push
      exact Or.inl ⟨bounded client id previous found attached, by simp [Http3Engine.retirePush]⟩
    · exact Or.inr ⟨previous, by simpa [Http3Engine.retirePush, equal] using found, rfl, rfl⟩

#print axioms PromiseContinuity.trans
#print axioms PromiseContinuity.cancelStream
#print axioms PromiseContinuity.retirePush

end Http3Engine.Refinement
