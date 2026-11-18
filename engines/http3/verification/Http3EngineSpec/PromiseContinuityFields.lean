import Http3EngineSpec.PromiseContinuity

namespace Http3Engine.Refinement

open Classical

theorem PromiseContinuity.promiseFields (c : Config) (state : Connection) (parent push : Nat)
    (raw : List FieldLine) (repair : Bool) :
    PromiseContinuity state (Http3Engine.promiseFields c state parent push raw repair) := by
  unfold Http3Engine.promiseFields
  dsimp only
  generalize preparation : (if repair then repairFields (normalize raw) else normalize raw) = fields
  split
  · exact .refl state
  · split
    · exact .connectionError state .general
    · rename_i same
      split
      · exact .cancelStream c state parent .message
      · split
        · exact .cancelStream c state parent .message
        · let previous := (state.pushes push).getD { firstSeen := state.now }
          let fs := fields
          let usable := decide (PushRequest c fs ∧
            (∀ maximum, (settingsValues c.localSettings).fields = some maximum → fieldSize raw ≤ maximum) ∧
            ∀ bound, state.sentGoaway = some bound → push < bound)
          let promise : Push := { previous with
            fields := some raw
            repaired := repair
            usable := usable
            cancelled := previous.cancelled || !usable }
          let inserted := Http3Engine.putPush state push promise
          have insertedValid : PromiseContinuity state inserted := by
            apply PromiseContinuity.putPushCompatible
            · cases present : previous.fields with
              | none => exact Or.inl (by simp only [Option.map_none])
              | some old =>
                right
                have equal : protocolFields old = protocolFields raw := by
                  by_contra different
                  exact same ⟨old, present, different⟩
                simp only [promise, Option.map_some, equal]
            · exact Or.inr rfl
            · intro empty linked
              exact False.elim (linked empty)
            · exact fun delivered => delivered
          let counted := { inserted with pushCount := state.pushCount +
            if previous.fields = none ∧ previous.stream = none then 1 else 0 }
          have countedValid : PromiseContinuity state counted :=
            insertedValid.trans (.keep rfl rfl rfl rfl)
          let attached := match promise.stream with
            | none => counted
            | some sid => match counted.streams sid with
              | none => counted
              | some row => Http3Engine.putStream counted sid { row with requestFields := fs }
          have attachedValid : PromiseContinuity state attached := by
            unfold attached
            split
            · exact countedValid
            · split
              · exact countedValid
              · exact countedValid.trans (PromiseContinuity.putStream _ _ _)
          change PromiseContinuity state (if usable && !previous.cancelled then
            Http3Engine.emit attached [] [.promised parent push (applicationFields fs)] else
              match promise.stream with
              | none => Http3Engine.emitControl attached (.cancelPush push)
              | some sid => Http3Engine.cancelStream c attached sid .requestCancelled)
          split
          · exact attachedValid.trans (PromiseContinuity.emit _ _ _)
          · split
            · exact attachedValid.trans (PromiseContinuity.emitControl _ _)
            · exact attachedValid.trans (PromiseContinuity.cancelStream c _ _ _)

theorem PromiseContinuity.peerPushId (c : Config) (state : Connection) (id push : Nat) :
    PromiseContinuity state (Http3Engine.peerPushId c state id push) := by
  unfold Http3Engine.peerPushId
  split
  · exact .connectionError state .streamCreation
  · split
    · exact .connectionError state .streamCreation
    · split
      · exact .connectionError state .id
      · rename_i admitted
        have permitted : push ∈ state.pushPermissions := by
          have limits := not_or.mp admitted
          have actual := not_or.mp limits.2
          obtain ⟨maximum, found, bounded⟩ := Classical.not_not.mp actual.1
          have granted : push < grantedPushes state := by simp [grantedPushes, found]; omega
          by_contra missing
          exact actual.2 ⟨granted, missing⟩
        dsimp only
        split
        · exact .connectionError state .id
        · rename_i vacant
          have empty : ((state.pushes push).getD { firstSeen := state.now }).stream = none :=
            Classical.not_not.mp vacant
          have inserted := PromiseContinuity.putPushCompatible state push
            { (state.pushes push).getD { firstSeen := state.now } with stream := some id }
            (Or.inr rfl) (Or.inl empty)
            (fun _ _ => permitted)
            (fun delivered => delivered)
          split
          · apply PromiseContinuity.trans ?_ (PromiseContinuity.cancelStream c _ _ _)
            exact inserted.trans (.keep rfl rfl rfl rfl)
          · exact inserted.trans (.keep rfl rfl rfl rfl)

theorem PromiseContinuity.faultResult (c : Config) (state : Connection) (id : Nat)
    (fault : Fault) (escalate : Bool) :
    PromiseContinuity state (Http3Engine.faultResult c state id fault escalate) := by
  unfold Http3Engine.faultResult
  split
  · exact .connectionError state _
  · exact .cancelStream c state id _

#print axioms PromiseContinuity.promiseFields
#print axioms PromiseContinuity.peerPushId
#print axioms PromiseContinuity.faultResult

end Http3Engine.Refinement
