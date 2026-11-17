import Http3EngineSpec.PendingSections

namespace Http3Engine.Refinement

variable {c : Config}

theorem PendingState.processFinish {state : Connection} (valid : PendingState state)
    (id : Nat) (row : Stream) (empty : row.pending = []) :
    PendingState (Http3Engine.processFinish c state id row) := by
  classical
  unfold Http3Engine.processFinish
  cases kind : row.kind
  case control | encoder | decoder => exact valid
  case «prefix» | pushPrefix | ignored =>
    apply valid.putStream
    exact PendingRow.empty _ empty
  case request | push =>
    dsimp only
    split
    · exact valid
    · split
      · apply PendingState.cancelStream
        apply valid.putStream
        exact PendingRow.empty _ empty
      · split
        · apply PendingState.cancelStream
          apply valid.putStream
          exact PendingRow.empty _ empty
        · apply PendingState.emit
          first
          | (apply valid.putStream; exact PendingRow.empty _ empty)
          | (split <;> apply valid.putStream <;> exact PendingRow.empty _ empty)

theorem PendingOrder.appendFinish {items : List Pending} (order : PendingOrder items)
    (complete : ¬ items.any (fun item => match item with | .started _ | .required _ => true | _ => false) = true)
    (occupied : items ≠ []) (notEnded : Pending.finish ∉ items) :
    PendingOrder (items ++ [.finish]) := by
  cases order with
  | empty => exact False.elim (occupied rfl)
  | required count wire => simp at complete
  | started head wire => simp at complete
  | frame frame field => exact .frameFinish frame field
  | frameFinish frame field => simp at notEnded
  | finish => simp at notEnded

theorem PendingState.receiveFinish {state : Connection} (valid : PendingState state)
    (id : Nat) : PendingState (Http3Engine.receiveFinish c state id) := by
  unfold Http3Engine.receiveFinish
  split
  · exact valid
  · rename_i row found
    have routing := valid id row found
    split
    · exact valid
    · split
      · exact valid.putStream id _ (PendingRow.empty _ rfl)
      · rename_i complete
        split
        · rename_i empty
          have cleared : row.pending = [] := by cases held : row.pending <;> simp_all
          exact valid.processFinish id row cleared
        · rename_i occupied
          have nonempty : row.pending ≠ [] := by intro empty; simp [empty] at occupied
          split
          · exact valid
          · rename_i notEnded
            have source := routing.2 nonempty
            exact valid.putStream id _ (PendingRow.install row _
              (routing.1.appendFinish complete nonempty notEnded) source.1 source.2)

theorem PendingState.resume {state : Connection} (valid : PendingState state)
    (id : Nat) (duplicates excess repair : Bool) :
    PendingState (Http3Engine.resume c state id duplicates excess repair) := by
  unfold Http3Engine.resume
  split
  · exact valid
  · rename_i row found
    have routing := valid id row found
    split
    · exact valid
    · split
      · exact valid
      · rename_i first rest held
        have restValid := routing.tail held
        have advanced := valid.putStream id { row with pending := rest } restValid
        cases first with
        | frame frame => exact advanced.processFrame id _ frame duplicates excess repair restValid
        | finish => exact advanced.processFinish id _ ((held ▸ routing.1).finish_last)
        | started _ | required _ => exact valid

theorem PendingState.receiveReset {state : Connection} (valid : PendingState state)
    (id : Nat) (error : Error) : PendingState (Http3Engine.receiveReset c state id error) := by
  unfold Http3Engine.receiveReset
  split
  · exact valid
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder => exact valid
    case «prefix» | pushPrefix | ignored =>
      apply valid.putStream
      exact PendingRow.empty _ ((valid id row found).nonmessage_empty (by simp [kind]))
    case request | push =>
      dsimp only
      split
      · exact valid
      · generalize peerCode c row error = code
        split
        · apply PendingState.cancelStream
          apply PendingState.abandon
          apply valid.putStream
          exact PendingRow.empty _ rfl
        · split
          · apply PendingState.emit
            apply PendingState.abandon
            apply valid.putStream
            exact PendingRow.empty _ rfl
          · split
            · apply PendingState.abandon
              apply valid.putStream
              exact PendingRow.empty _ rfl
            · split
              · apply PendingState.emit
                apply PendingState.cancelStream
                apply PendingState.abandon
                apply valid.putStream
                exact PendingRow.empty _ rfl
              · apply PendingState.cancelStream
                apply PendingState.abandon
                apply valid.putStream
                exact PendingRow.empty _ rfl

theorem PendingState.receiveStop {state : Connection} (valid : PendingState state)
    (id : Nat) (error : Error) : PendingState (Http3Engine.receiveStop c state id error) := by
  classical
  unfold Http3Engine.receiveStop
  split
  · exact valid
  · rename_i row found
    have routing := valid id row found
    cases kind : row.kind
    case control | encoder | decoder => exact valid
    case «prefix» | pushPrefix | ignored => exact valid
    case request | push =>
      dsimp only
      let code := peerCode c row error
      let changed := Http3Engine.putStream state id
        { row with sendingOpen := false, peerAskedRejected := row.peerAskedRejected || code == .requestRejected }
      have sent : PendingState (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) := by
        apply valid.putStream
        exact routing
      split
      · apply PendingState.cancelStream
        simpa only [changed, code, kind] using sent
      · split
        · apply PendingState.cancelStream
          simpa only [changed, code, kind] using sent
        · first
          | simpa only [changed, code, kind] using sent
          | (split
             · apply PendingState.rejectPush
               simpa only [changed, code, kind] using sent
             · simpa only [changed, code, kind] using sent)

#print axioms PendingState.processFinish
#print axioms PendingState.receiveFinish
#print axioms PendingState.resume
#print axioms PendingState.receiveReset
#print axioms PendingState.receiveStop

end Http3Engine.Refinement
