import Http3EngineSpec.ResponseOutputRefinement
import Http3EngineSpec.DetectedErrorRefinement

namespace Http3Engine.Refinement

open Classical

def Promotable (error : Error) : Prop :=
  error ∈ [.message, .requestIncomplete, .decompression, .connect, .internal]

def abortCount (id : Nat) (error : Error) (queue : List Lower) : Nat :=
  queue.count (.reset id error) + queue.count (.stop id error)

/-- Count preservation also covers startup's stable reordering. An old
abort moved within the queue cannot become a newly detected stream error. -/
def NoNewPromotable (before after : Connection) : Prop :=
  ∀ id error, Promotable error → abortCount id error after.lower ≤ abortCount id error before.lower

theorem abort_count_append (id : Nat) (error : Error) (left right : List Lower) :
    abortCount id error (left ++ right) = abortCount id error left + abortCount id error right := by
  simp only [abortCount, List.count_append]
  omega

theorem NoNewPromotable.refl (state : Connection) : NoNewPromotable state state :=
  fun _ _ _ => Nat.le_refl _

theorem NoNewPromotable.trans {before middle after : Connection}
    (first : NoNewPromotable before middle) (second : NoNewPromotable middle after) :
    NoNewPromotable before after := fun id error kind => Nat.le_trans (second id error kind) (first id error kind)

theorem NoNewPromotable.lower {before after : Connection} (same : after.lower = before.lower) :
    NoNewPromotable before after := by intro id error kind; rw [same]

theorem NoNewPromotable.not_detected {before after : Connection}
    (quiet : NoNewPromotable before after) {id : Nat} {error : Error} (kind : Promotable error) :
    ¬ DetectedStreamError before after id error := by
  rintro ⟨fresh, produced, member⟩
  have bounded := quiet id error kind
  rw [produced, abort_count_append] at bounded
  have zero : abortCount id error fresh = 0 := by omega
  simp only [abortCount, Nat.add_eq_zero_iff, List.count_eq_zero] at zero
  rcases member with reset | stop
  · exact zero.1 reset
  · exact zero.2 stop

theorem NoNewPromotable.emit (state : Connection) (lower : List Lower) (upper : List Upper)
    (safe : ∀ id error, Promotable error → abortCount id error lower = 0) :
    NoNewPromotable state (emit state lower upper) := by
  intro id error kind
  simp only [Http3Engine.emit, abort_count_append, safe id error kind, Nat.add_zero, Nat.le_refl]

theorem NoNewPromotable.cancel (c : Config) (state : Connection) (id : Nat) (required : Error)
    (known : Bool) (ordinary : ¬ Promotable required) :
    NoNewPromotable state (cancelStream c state id required known) := by
  intro target error kind
  rw [cancel_stream_lower, abort_count_append]
  have different : error ≠ required := fun same => ordinary (same ▸ kind)
  have cancelled : error ≠ .requestCancelled := by
    intro same
    simp [Promotable, same] at kind
  have different' := Ne.symm different
  have cancelled' := Ne.symm cancelled
  cases found : state.streams id with
  | none => simp [abortCount]
  | some row =>
    by_cases normalized : c.role = .client ∧ required = .requestRejected ∧ row.peerAskedRejected = false
    · simp only [ite_eq_left normalized]
      cases hs : row.sendingOpen <;> cases hr : row.receivingOpen <;>
        simp_all [abortCount]
    · simp only [ite_eq_right normalized]
      cases hs : row.sendingOpen <;> cases hr : row.receivingOpen <;>
        simp_all [abortCount]

theorem NoNewPromotable.control (state : Connection) (frame : Frame) :
    NoNewPromotable state (emitControl state frame) := by
  unfold emitControl
  split
  · apply NoNewPromotable.emit
    intros
    simp [abortCount]
  · exact NoNewPromotable.lower rfl

theorem NoNewPromotable.connection (state : Connection) (error : Error) :
    NoNewPromotable state (connectionError state error) := by
  intro id code kind
  simp [connectionError, Http3Engine.emit, abortCount]

theorem NoNewPromotable.rejectPush (c : Config) (state : Connection) (push : Nat) :
    NoNewPromotable state (rejectPush c state push) := by
  unfold Http3Engine.rejectPush
  split
  · exact .refl _
  · split
    · exact .refl _
    · rename_i promise _ _
      have installed : NoNewPromotable state (putPush state push { promise with cancelled := true }) :=
        .lower rfl
      have notified : NoNewPromotable state
          (if c.role = .server ∨ promise.stream = none then
            emitControl (putPush state push { promise with cancelled := true }) (.cancelPush push)
           else putPush state push { promise with cancelled := true }) := by
        split
        · exact installed.trans (.control _ _)
        · exact installed
      cases linked : promise.stream with
      | none => simpa only [linked] using notified
      | some id =>
        have finished := notified.trans (.cancel c _ id .requestCancelled false (by simp [Promotable]))
        simpa only [linked] using finished

theorem NoNewPromotable.fold {α : Type} (values : List α) (operation : Connection → α → Connection)
    (safe : ∀ state value, NoNewPromotable state (operation state value)) (state : Connection) :
    NoNewPromotable state (values.foldl operation state) := by
  induction values generalizing state with
  | nil => exact .refl _
  | cons value rest ih => exact (safe state value).trans (ih _)

theorem abort_count_partition (id : Nat) (error : Error) (queue : List Lower) :
    abortCount id error (queue.filter Lower.epochBarrier) +
      abortCount id error (queue.filter (fun out => !out.epochBarrier)) = abortCount id error queue := by
  induction queue with
  | nil => simp [abortCount]
  | cons out rest ih =>
    cases barrier : out.epochBarrier <;> simp [barrier, abortCount, List.count_cons] at * <;> omega

theorem NoNewPromotable.critical (state : Connection) (kind : Critical) :
    NoNewPromotable state (requestCritical state kind) := by
  intro id error ordinary
  simp only [requestCritical, abort_count_append]
  have partition := abort_count_partition id error state.lower
  have empty : abortCount id error [.requestOpen (criticalRequest state kind)] = 0 := by simp [abortCount]
  rw [empty]
  omega

theorem NoNewPromotable.requestStartup (state : Connection) :
    NoNewPromotable state (requestStartup state) := by
  unfold Http3Engine.requestStartup
  split
  · exact .refl _
  · split
    · exact .refl _
    · exact .critical _ _

theorem NoNewPromotable.flush (state : Connection) :
    NoNewPromotable state (flushFeedback state) := by
  unfold flushFeedback
  split
  · exact .refl _
  · split
    · dsimp only
      split
      · exact .refl _
      · intro id error kind; simp [Http3Engine.emit, abortCount]
    · rename_i stream _ _
      intro id error kind
      have clean : abortCount id error (state.qpack.feedback.map (fun item => .decoder stream item.1)) = 0 := by
        simp [abortCount, List.count_eq_zero]
      simp only [Http3Engine.emit, abort_count_append, clean, Nat.add_zero, Nat.le_refl]

#print axioms NoNewPromotable.not_detected
#print axioms NoNewPromotable.cancel
#print axioms NoNewPromotable.rejectPush
#print axioms NoNewPromotable.critical
#print axioms NoNewPromotable.flush

end Http3Engine.Refinement
