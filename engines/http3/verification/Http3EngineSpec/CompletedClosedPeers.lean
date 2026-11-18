import Http3EngineSpec.CompletedClosedInput
import Http3EngineSpec.CompletedClosedLifecycle

namespace Http3Engine.Refinement

theorem CompletedClosed.peerOpen {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id : Nat) (fresh : ProviderFreshStream state id) :
    CompletedClosed c (Http3Engine.peerOpen c state id) := by
  classical
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = parity
  split
  · exact valid
  · split
    · exact valid
    · split
      · have opened := valid.putOther id { kind := .request, isLocal := false } (fun _ => fresh.2)
        split
        · exact opened.cancelStream id .requestRejected true
        · exact opened
      · exact valid.putOther id _ (fun _ => fresh.2)

theorem CompletedClosed.peerPrefix {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id kind : Nat) (stop : Bool) : CompletedClosed c (Http3Engine.peerPrefix c state id kind stop) := by
  unfold Http3Engine.peerPrefix
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · split
        · exact valid
        · exact valid.keep found _ (fun opened => opened)
      · split
        · exact valid
        · exact valid.keep found _ (fun opened => opened)
      · split
        · exact valid
        · exact valid.keep found _ (fun opened => opened)
      · split
        · exact valid
        · exact valid.keep found _ (fun opened => opened)
      · exact valid.keep found _ (fun opened => opened)

theorem CompletedClosed.peerPushId {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id push : Nat) : CompletedClosed c (Http3Engine.peerPushId c state id push) := by
  classical
  unfold Http3Engine.peerPushId
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · dsimp only
        generalize previousEq : (state.pushes push).getD { firstSeen := state.now } = previous
        split
        · exact valid
        · rename_i unusedPush
          have noStream : previous.stream = none := Classical.not_not.mp unusedPush
          have changed : CompletedClosed c (Http3Engine.putPush state push { previous with stream := some id }) := by
            apply valid.putPush
            intro client delivered
            have previousDelivered : previous.delivered = true := delivered
            cases present : state.pushes push with
            | none => simp [present] at previousEq; subst previous; cases previousDelivered
            | some stored =>
              simp only [present, Option.getD_some] at previousEq
              subst previous
              exact False.elim ((valid.linked client present previousDelivered) noStream)
          have located : (Http3Engine.putPush state push { previous with stream := some id }).streams id = some row := found
          have attached := changed.keep located
            { row with kind := .push push, requestFields := preparedPromise previous } (fun opened => opened)
          have counted : CompletedClosed c
              { Http3Engine.putStream (Http3Engine.putPush state push { previous with stream := some id }) id
                { row with kind := .push push, requestFields := if previous.repaired then
                    repairFields (normalize ((previous.fields.getD []).map fun field => field))
                  else normalize ((previous.fields.getD []).map fun field => field) }
                with pushCount := state.pushCount + if previous.fields = none then 1 else 0 } := by
            simpa only [CompletedClosed, Http3Engine.putStream, Http3Engine.putPush,
              preparedPromise, List.map_id_fun', _root_.id] using attached
          split
          · exact counted.cancelStream id .requestCancelled
          · exact counted

theorem CompletedClosed.receiveReset {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id : Nat) (error : Error) : CompletedClosed c (Http3Engine.receiveReset c state id error) := by
  unfold Http3Engine.receiveReset
  split
  · exact valid
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder => exact valid
    case «prefix» | pushPrefix | ignored => exact valid.putStreamClosed id _ rfl
    case request | push =>
      dsimp only
      split
      · exact valid
      · generalize peerCode c row error = code
        split
        · exact ((valid.putStreamClosed id _ rfl).abandon id).cancelStream id _ _
        · split
          · exact ((valid.putStreamClosed id _ rfl).abandon id).emit _ _
          · split
            · exact (valid.putStreamClosed id _ rfl).abandon id
            · split
              · exact (((valid.putStreamClosed id _ rfl).abandon id).cancelStream id _ _).emit _ _
              · exact ((valid.putStreamClosed id _ rfl).abandon id).cancelStream id _ _

theorem CompletedClosed.receiveStop {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id : Nat) (error : Error) : CompletedClosed c (Http3Engine.receiveStop c state id error) := by
  classical
  unfold Http3Engine.receiveStop
  split
  · exact valid
  · rename_i row found
    cases kind : row.kind
    case control | encoder | decoder | «prefix» | pushPrefix | ignored => exact valid
    case request | push =>
      dsimp only
      let code := peerCode c row error
      let changed := Http3Engine.putStream state id
        { row with sendingOpen := false, peerAskedRejected := row.peerAskedRejected || code == .requestRejected }
      have sent : CompletedClosed c (Http3Engine.emit changed (if row.sendingOpen then [.reset id code] else []) []) := by
        apply CompletedClosed.emit
        exact valid.keep found _ (fun opened => opened)
      split
      · apply CompletedClosed.cancelStream
        simpa only [changed, code, kind] using sent
      · split
        · apply CompletedClosed.cancelStream
          simpa only [changed, code, kind] using sent
        · first
          | simpa only [changed, code, kind] using sent
          | (split
             · apply CompletedClosed.rejectPush
               simpa only [changed, code, kind] using sent
             · simpa only [changed, code, kind] using sent)

#print axioms CompletedClosed.peerPushId
#print axioms CompletedClosed.receiveReset
#print axioms CompletedClosed.receiveStop

end Http3Engine.Refinement
