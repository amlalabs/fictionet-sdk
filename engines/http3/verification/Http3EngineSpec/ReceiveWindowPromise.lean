import Http3EngineSpec.ReceiveWindowFields

namespace Http3Engine.Refinement

theorem ReceiveWindow.promiseFields {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state)
    (parent push : Nat) (raw : List FieldLine) (repair : Bool) :
    ReceiveWindow c (Http3Engine.promiseFields c state parent push raw repair) := by
  classical
  unfold Http3Engine.promiseFields
  dsimp only
  generalize preparedEq : (if repair then repairFields (normalize raw) else normalize raw) = fields
  generalize previousEq : (state.pushes push).getD { firstSeen := state.now } = previous
  split
  · exact valid
  · split
    · exact valid
    · split
      · exact valid.cancelStream context parent .message
      · split
        · exact valid.cancelStream context parent .message
        · generalize decide (PushRequest c fields ∧
            (∀ maximum, (settingsValues c.localSettings).fields = some maximum → fieldSize raw ≤ maximum) ∧
            ∀ bound, state.sentGoaway = some bound → push < bound) = usable
          let promise : Push := { previous with
            fields := some raw
            repaired := repair
            usable := usable
            cancelled := previous.cancelled || !usable }
          let counted := { Http3Engine.putPush state push promise with
            pushCount := state.pushCount + if previous.fields = none ∧ previous.stream = none then 1 else 0 }
          let attached := match promise.stream with
            | none => counted
            | some sid => match counted.streams sid with
              | none => counted
              | some current => Http3Engine.putStream counted sid { current with requestFields := fields }
          have attachedContext : PushContext c attached := by
            have prepared : preparedPromise promise = fields := by
              simpa only [preparedPromise, promise, Option.getD_some] using preparedEq
            have replaced := context.attachDeclaration push promise (by simp [promise, ← previousEq])
            rw [prepared] at replaced
            cases linked : promise.stream with
            | none => simpa only [attached, PushContext, counted, linked] using replaced
            | some sid =>
              cases located : state.streams sid <;>
                simpa only [attached, PushContext, counted, Http3Engine.putPush, Http3Engine.putStream,
                  linked, located] using replaced
          split
          · rename_i delivers
            have active : previous.cancelled = false ∧ usable = true := by
              simp only [Bool.and_eq_true] at delivers
              simpa using delivers.symm
            have numbered : ReceiveWindow c counted := by
              apply valid.putPushSame context push promise
              intro old found _
              simp [promise, active.1, active.2]
            exact numbered.attachFields promise fields
          · cases linked : previous.stream with
            | none =>
              have numbered : ReceiveWindow c counted :=
                valid.putPushUnlinked context push promise (by simpa [previousEq] using linked)
              have ready := numbered.emitControl (.cancelPush push)
              simpa only [promise, counted, linked] using ready
            | some sid =>
              have outside : WindowOutside c counted sid := by
                cases found : state.pushes push with
                | none => simp [found] at previousEq; subst previous; cases linked
                | some old =>
                  have equal : old = previous := by simpa [found] using previousEq
                  subst old
                  exact valid.putPushOutside context push promise found linked
              have waiting := outside.attachFields fields
              have restored := waiting.cancelStream (by
                cases located : state.streams sid <;>
                  simpa only [attached, PushContext, promise, counted, Http3Engine.putPush,
                    Http3Engine.putStream, linked, located] using attachedContext) .requestCancelled
              cases located : state.streams sid <;>
                simpa only [promise, counted, Http3Engine.putPush, linked, located] using restored

theorem ReceiveWindow.decodeFrameSection {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (frame : Frame) (sec : Section) (excess repair : Bool) :
    ReceiveWindow c (Http3Engine.decodeFrameSection c state id row frame sec excess repair) := by
  classical
  unfold Http3Engine.decodeFrameSection
  split
  · exact valid
  · exact valid.oversizedHeaders context found
  · split
    · exact valid
    · dsimp only
      split
      · apply ReceiveWindow.messageHeaders
        · split <;> exact valid
        · split <;> exact context
        · split <;> exact found
      · apply ReceiveWindow.promiseFields
        · split <;> exact valid
        · split <;> exact context
      · exact valid

#print axioms ReceiveWindow.promiseFields
#print axioms ReceiveWindow.decodeFrameSection

end Http3Engine.Refinement
