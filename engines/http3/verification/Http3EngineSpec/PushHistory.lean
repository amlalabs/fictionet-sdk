import Http3EngineSpec.PushBoundRun

namespace Http3Engine.Refinement

theorem used_putStream (state : Connection) (id : Nat) (row : Stream) (push : Nat) :
    PushStreamUsed (putStream state id row) push ↔ PushStreamUsed state push := Iff.rfl

theorem used_emit (state : Connection) (lower : List Lower) (upper : List Upper) (push : Nat) :
    PushStreamUsed (emit state lower upper) push ↔ PushStreamUsed state push := Iff.rfl

theorem used_putPush_same (state : Connection) (id : Nat) (row : Push)
    (same : row.stream = ((state.pushes id).getD { firstSeen := state.now }).stream)
    (push : Nat) : PushStreamUsed (putPush state id row) push ↔ PushStreamUsed state push := by
  by_cases equal : push = id
  · subst push
    simp [PushStreamUsed, DiscardedPush, grantedPushes, putPush, same]
  · simp [PushStreamUsed, DiscardedPush, grantedPushes, putPush, equal]

theorem used_abandon (c : Config) (state : Connection) (id push : Nat) :
    PushStreamUsed (abandon c state id) push ↔ PushStreamUsed state push := by
  unfold abandon
  repeat' split
  all_goals rfl

theorem used_cancelStream (c : Config) (state : Connection) (id : Nat) (error : Error)
    (known : Bool) (push : Nat) :
    PushStreamUsed (cancelStream c state id error known) push ↔ PushStreamUsed state push := by
  classical
  unfold cancelStream
  split
  · rfl
  · rename_i row _
    dsimp only
    rw [used_emit]
    split
    · split
      · rw [used_abandon, used_putStream]
      · rename_i previous found
        rw [used_putPush_same _ _ _ (by simp [found]), used_abandon, used_putStream]
    all_goals rw [used_abandon, used_putStream]

theorem used_increasePush (state : Connection) (maximum push : Nat)
    (monotone : ∀ old, state.sentMaximumPush = some old → old ≤ maximum) :
    PushStreamUsed (increasePush state maximum) push ↔ PushStreamUsed state push := by
  have grants : grantedPushes state ≤ maximum + 1 := by
    cases old : state.sentMaximumPush with
    | none => simp [grantedPushes, old]
    | some value => have := monotone value old; simp [grantedPushes, old]; omega
  have discarded : DiscardedPush (increasePush state maximum) push ↔ DiscardedPush state push := by
    have range : push ∈ List.range' (grantedPushes state) (maximum + 1 - grantedPushes state) ↔
        grantedPushes state ≤ push ∧ push < maximum + 1 := by
      rw [List.mem_range']
      constructor
      · rintro ⟨index, below, same⟩
        omega
      · rintro ⟨lower, upper⟩
        exact ⟨push - grantedPushes state, by omega, by omega⟩
    change (push < maximum + 1 ∧ push ∉ state.pushPermissions ++
      List.range' (grantedPushes state) (maximum + 1 - grantedPushes state)) ↔
      (push < grantedPushes state ∧ push ∉ state.pushPermissions)
    simp only [List.mem_append, range, not_or]
    constructor
    · rintro ⟨upper, absent, outside⟩
      exact ⟨by omega, absent⟩
    · rintro ⟨below, absent⟩
      exact ⟨by omega, absent, by omega⟩
  exact or_congr discarded Iff.rfl

/-- Retiring a consumed client push changes its representation, but cannot
make its stream identity available for reuse. -/
theorem used_retirePush {c : Config} {state : Connection} (valid : PushBound c state)
    (client : c.role = .client) (id : Nat) (retirable : PushRetirable c state id) (push : Nat) :
    PushStreamUsed (retirePush state id) push ↔ PushStreamUsed state push := by
  classical
  by_cases equal : push = id
  · subst push
    obtain ⟨previous, found, consumed, _⟩ := retirable
    simp only [client, ite_true] at consumed
    obtain ⟨_, stream, linked, _, _⟩ := consumed
    have live : previous.stream ≠ none := by simp [linked]
    have below := valid client id previous found live
    have old : PushStreamUsed state id := Or.inr (by simpa [found] using live)
    have next : PushStreamUsed (retirePush state id) id :=
      Or.inl ⟨by simpa [grantedPushes, retirePush] using below, by simp [retirePush]⟩
    exact iff_of_true next old
  · simp [PushStreamUsed, DiscardedPush, grantedPushes, retirePush, equal]

theorem used_attachedPush (state : Connection) (id push other : Nat) (row : Stream) :
    PushStreamUsed (attachedPush state id push row) other ↔ other = push ∨ PushStreamUsed state other := by
  classical
  by_cases equal : other = push
  · subst other
    simp [PushStreamUsed, attachedPush, putStream, putPush]
  · simp [PushStreamUsed, attachedPush, putStream, putPush, DiscardedPush,
      grantedPushes, equal]

theorem history_retirePush {c : Config} {state : Connection} (valid : PushBound c state)
    (client : c.role = .client) (connection : Http3Spec.ConnState)
    (history : PushStreamHistory state connection) (id : Nat) (retirable : PushRetirable c state id) :
    PushStreamHistory (retirePush state id) connection := by
  intro push
  exact (history push).trans (used_retirePush valid client id retirable push).symm

theorem history_increasePush (state : Connection) (connection : Http3Spec.ConnState)
    (history : PushStreamHistory state connection) (maximum : Nat)
    (monotone : ∀ old, state.sentMaximumPush = some old → old ≤ maximum) :
    PushStreamHistory (increasePush state maximum) connection := by
  intro push
  exact (history push).trans (used_increasePush state maximum push monotone).symm

theorem history_peerPushId (c : Config) (state : Connection) (id push : Nat) (row : Stream)
    (connection : Http3Spec.ConnState) (found : state.streams id = some row)
    (kindPrefix : row.kind = .pushPrefix) (client : c.role = .client)
    (wire : VarInt push) (maximum : connection.maxPushId = state.sentMaximumPush)
    (granted : ∃ bound, state.sentMaximumPush = some bound ∧ push ≤ bound)
    (history : PushStreamHistory state connection) (fresh : ¬ PushStreamUsed state push) :
    PushStreamHistory (peerPushId c state id push)
      { connection with pushStreamIds := connection.pushStreamIds ++ [push] } := by
  have output := (peerPushId_fresh c state id push row connection found kindPrefix client
    wire maximum granted history fresh).1
  intro other
  rw [output]
  simp only [List.mem_append, List.mem_singleton, history other]
  split
  · rw [used_cancelStream, used_attachedPush]
    exact or_comm
  · rw [used_attachedPush]
    exact or_comm

#print axioms used_cancelStream
#print axioms used_increasePush
#print axioms used_retirePush
#print axioms history_retirePush
#print axioms history_increasePush
#print axioms history_peerPushId

end Http3Engine.Refinement
