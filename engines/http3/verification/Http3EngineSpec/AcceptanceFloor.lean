import Http3EngineSpec

namespace Http3Engine.Refinement

/-- These notifications expose a request or a final pushed response for
application processing. Their identity remains available in a trace even
after the notification is drained and the stream/push rows are retired. -/
inductive AcceptedNotification : Upper → Nat → Prop where
  | request (id : Nat) (fields : List FieldLine) :
      AcceptedNotification (.request id fields) id
  | push (id push status : Nat) (fields : List FieldLine) (cacheable : Bool) :
      AcceptedNotification (.pushedResponse id push status fields cacheable) push

theorem accepted_notification_identifier (state : Connection) {out : Upper} {id : Nat}
    (accepted : AcceptedNotification out id) : acceptedIdentifier state out = some id := by
  cases accepted <;> rfl

theorem max_fold_initial (values : List Nat) (floor : Nat) :
    floor ≤ values.foldl max floor := by
  induction values generalizing floor with
  | nil => exact Nat.le_refl _
  | cons value rest ih => exact (Nat.le_max_left _ _).trans (ih _)

theorem max_fold_member (values : List Nat) (floor value : Nat) (present : value ∈ values) :
    value ≤ values.foldl max floor := by
  induction values generalizing floor with
  | nil => cases present
  | cons first rest ih =>
    rcases List.mem_cons.mp present with rfl | tail
    · exact (Nat.le_max_right _ _).trans (max_fold_initial rest _)
    · exact ih _ tail

theorem accepted_floor_initial (state : Connection) (upper : List Upper) :
    state.goawayFloor ≤ acceptedFloor state upper := by
  simpa only [acceptedFloor, List.foldl_map, Function.comp_def] using
    max_fold_initial ((upper.filterMap (acceptedIdentifier state)).map (· + 1)) state.goawayFloor

theorem accepted_floor_member (state : Connection) (upper : List Upper) {out : Upper} {id : Nat}
    (member : out ∈ upper) (accepted : acceptedIdentifier state out = some id) :
    id < acceptedFloor state upper := by
  have present : id + 1 ∈ (upper.filterMap (acceptedIdentifier state)).map (· + 1) :=
    List.mem_map.mpr ⟨id, List.mem_filterMap.mpr ⟨out, member, accepted⟩, rfl⟩
  have bounded := max_fold_member _ state.goawayFloor (id + 1) present
  simpa only [List.foldl_map, Function.comp_def, acceptedFloor, Nat.lt_iff_add_one_le] using bounded

/-- A lower bound on already accepted work, plus the actual queued
acceptance notifications. Neither clause assumes a protocol verdict. -/
def AcceptanceState (floor : Nat) (state : Connection) : Prop :=
  floor ≤ state.goawayFloor ∧
  ∀ out ∈ state.upper, ∀ id, AcceptedNotification out id → id < state.goawayFloor

theorem AcceptanceState.lower {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) : floor ≤ state.goawayFloor := valid.1

theorem AcceptanceState.queued {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) :
    ∀ out ∈ state.upper, ∀ id, AcceptedNotification out id → id < state.goawayFloor := valid.2

theorem initial_acceptance_state (c : Config) (negotiated : Negotiated) :
    AcceptanceState 0 (initial c negotiated) :=
  ⟨Nat.le_refl _, by intros out member; cases member⟩

theorem AcceptanceState.weaken {first second : Nat} {state : Connection}
    (valid : AcceptanceState first state) (smaller : second ≤ first) : AcceptanceState second state :=
  ⟨smaller.trans valid.lower, valid.queued⟩

theorem AcceptanceState.current {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) : AcceptanceState state.goawayFloor state :=
  ⟨Nat.le_refl _, valid.queued⟩

theorem AcceptanceState.keep {floor : Nat} {state next : Connection}
    (valid : AcceptanceState floor state) (monotone : state.goawayFloor ≤ next.goawayFloor)
    (retained : ∀ out ∈ next.upper, out ∈ state.upper) : AcceptanceState floor next :=
  ⟨valid.lower.trans monotone,
    fun out member id accepted => (valid.queued out (retained out member) id accepted).trans_le monotone⟩

theorem AcceptanceState.emit {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (lower : List Lower := []) (upper : List Upper := []) : AcceptanceState floor (Http3Engine.emit state lower upper) := by
  refine ⟨valid.lower.trans (accepted_floor_initial state upper), ?_⟩
  intro out member id accepted
  rcases List.mem_append.mp member with old | fresh
  · exact (valid.queued out old id accepted).trans_le (accepted_floor_initial state upper)
  · exact accepted_floor_member state upper fresh (accepted_notification_identifier state accepted)

theorem AcceptanceState.putStream {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (id : Nat) (row : Stream) : AcceptanceState floor (Http3Engine.putStream state id row) := valid

theorem AcceptanceState.putPush {floor : Nat} {state : Connection} (valid : AcceptanceState floor state)
    (id : Nat) (row : Push) : AcceptanceState floor (Http3Engine.putPush state id row) := valid

theorem AcceptanceState.connectionError {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (error : Error) :
    AcceptanceState floor (Http3Engine.connectionError state error) :=
  (show AcceptanceState floor { state with closed := true } from valid).emit _ _

theorem AcceptanceState.emitControl {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (frame : Frame) :
    AcceptanceState floor (Http3Engine.emitControl state frame) := by
  unfold Http3Engine.emitControl
  split
  · exact valid.emit _ _
  · exact valid

theorem AcceptanceState.abandon {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (c : Config) (id : Nat) :
    AcceptanceState floor (Http3Engine.abandon c state id) := by
  unfold Http3Engine.abandon
  repeat' split
  all_goals exact valid

theorem AcceptanceState.cancelStream {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (c : Config) (id : Nat) (error : Error) (known : Bool := false) :
    AcceptanceState floor (Http3Engine.cancelStream c state id error known) := by
  unfold Http3Engine.cancelStream
  split
  · exact valid
  · apply AcceptanceState.emit
    split
    · split
      · exact (valid.putStream _ _).abandon c id
      · exact ((valid.putStream _ _).abandon c id).putPush _ _
    all_goals exact (valid.putStream _ _).abandon c id

theorem AcceptanceState.fold {floor : Nat} {state : Connection} {α : Type}
    (valid : AcceptanceState floor state) (operation : Connection → α → Connection) (values : List α)
    (preserved : ∀ next value, AcceptanceState floor next → AcceptanceState floor (operation next value)) :
    AcceptanceState floor (values.foldl operation state) := by
  induction values generalizing state with
  | nil => exact valid
  | cons value rest ih => exact ih (preserved state value valid)

theorem AcceptanceState.drain {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (lower upper : Nat) :
    AcceptanceState floor { state with lower := state.lower.drop lower, upper := state.upper.drop upper } :=
  valid.keep (Nat.le_refl _) (fun _ member => List.mem_of_mem_drop member)

#print axioms accepted_floor_initial
#print axioms accepted_floor_member
#print axioms AcceptanceState.emit
#print axioms AcceptanceState.cancelStream
#print axioms AcceptanceState.drain

end Http3Engine.Refinement
