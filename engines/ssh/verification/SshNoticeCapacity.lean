import SshReadyCapacity

/-! Application notices reserve one ordinary entry, one additional
process-result entry and one terminal-failure entry. Drains never need room. -/

namespace SshSpec.Memory

open Ssh SshSpec

def NoticeBounded (c : Config) (s : State) : Prop :=
  s.notices.length ≤ c.noticeLimit + if s.closed then 2 else 1

theorem notice_small {c : Config} {s : State} (bound : s.notices.length ≤ c.noticeLimit + 1) :
    NoticeBounded c s := by
  unfold NoticeBounded
  split <;> omega

theorem notice_terminal {c : Config} {s t : State} (bounded : NoticeBounded c s)
    (live : s.closed = false) (closed : t.closed = true)
    (growth : t.notices.length ≤ s.notices.length + 1) : NoticeBounded c t := by
  unfold NoticeBounded at bounded ⊢
  simp only [live, Bool.false_eq_true, ite_false] at bounded
  simp only [closed, ite_true]
  omega

theorem notice_disconnect {c : Config} {s : State} (bounded : NoticeBounded c s)
    (live : s.closed = false) (reason : UInt32) : NoticeBounded c (disconnect s reason) :=
  notice_terminal bounded live (disconnect_closed s reason) (grow_disconnect s reason).notices

theorem sent_notices (c : Config) (s : State) (m : Message) :
    (sentEffects c s m).notices.length ≤ s.notices.length + 1 := by
  cases m <;> simp only [sentEffects]
  all_goals repeat' first
    | exact Nat.le_add_right _ _
    | exact Capacity.receiveDh_notices c _ _
    | (simp only [disconnect_notices, stop_notices, finishExchange_notices,
        putChannel_notices, List.length_append, List.length_cons, List.length_nil];
        first | exact Nat.le_refl _ | exact Nat.le_add_right _ _)
    | split

theorem forward_notices (c : Config) (s : State) (q : PendingGlobal) (accepted : Bool)
    (allocated : UInt32) : (forwardResult c s q accepted allocated).1.notices = s.notices := by
  unfold forwardResult
  repeat' (split <;> try dsimp only)

theorem answerGlobal_notices (c : Config) (s : State) (accepted : Bool) (allocated : UInt32) :
    (answerGlobal c s accepted allocated).notices = s.notices := by
  unfold answerGlobal
  split
  · rfl
  · exact forward_notices c _ _ _ _

theorem answerRequest_notices (c : Config) (s : State) (ch : Channel) (accepted : Bool) :
    (answerRequest c s ch accepted).notices.length ≤ s.notices.length + 1 := by
  unfold answerRequest
  split
  · omega
  · dsimp only
    split
    · exact (grow_applyRequest c _ ch _).notices
    · exact Nat.le_add_right _ _

theorem step_notice_bound {c : Config} {s t : State} {i : Input}
    (step : EngineStep c s i t) (bounded : NoticeBounded c s)
    (requests : Capacity.Requests.Bounded c s) : NoticeBounded c t := by
  have ordinary {t : State} (room : noticeRoom c s)
      (growth : t.notices.length ≤ s.notices.length + 2) : NoticeBounded c t := by
    apply notice_small
    unfold noticeRoom at room
    omega
  have one {t : State} (room : noticeRoom c s)
      (growth : t.notices.length ≤ s.notices.length + 1) : NoticeBounded c t :=
    ordinary room (by omega)
  cases step
  case receive room =>
    exact notice_small ((Capacity.receive_notice_bound c s _ room).trans (Nat.le_add_right _ _))
  case process room _ _ => exact ordinary room (grow_process c s requests).notices
  case flushTransport m tail _ _ room _ head _ _ _ _ =>
    simp only [flushTransport, head]
    exact one room (sent_notices c _ m)
  case flushService m tail _ _ room _ head _ _ _ _ =>
    simp only [flushService, head]
    exact one room (sent_notices c _ m)
  case answerRequest room _ _ _ => exact one room (answerRequest_notices c s _ _)
  case channelRequest =>
    apply one (by assumption)
    unfold localRequest
    dsimp only
    split <;> simp
  case read =>
    apply one (by assumption)
    unfold readData
    split <;> simp
  case deliverEof => apply one (by assumption); simp
  case retire => apply one (by assumption); simp
  case drainNotice out tail head =>
    unfold NoticeBounded at bounded ⊢
    rw [head, List.length_cons] at bounded
    change tail.length ≤ c.noticeLimit + if s.closed then 2 else 1
    omega
  case answerGlobal accepted allocated _ _ _ =>
    unfold answerGlobal
    split
    · exact bounded
    · rename_i q tail _
      have same := forward_notices c { s with globalIn := tail } q accepted allocated
      have closed : (forwardResult c { s with globalIn := tail } q accepted allocated).1.closed = s.closed := by
        unfold forwardResult
        repeat' (split <;> try dsimp only)
      unfold NoticeBounded at bounded ⊢
      dsimp only
      rw [closed, same]
      exact bounded
  case answerOpen =>
    unfold answerOpen
    split
    · exact bounded
    · dsimp only
      split <;> exact bounded
  case openLocal => unfold openLocal; split <;> exact bounded
  case tick elapsed live =>
    unfold tick
    dsimp only
    split
    · apply notice_disconnect
      · exact bounded
      · exact live
    · split <;> exact bounded
  case transmitted =>
    unfold transmitted
    dsimp only
    repeat' first | exact bounded | split
  case transportLost live =>
    exact notice_terminal bounded live rfl (by simp [stop])
  all_goals first
    | exact bounded
    | (apply notice_disconnect; exact bounded; assumption)

theorem transition_notice_bound {c : Config} {s t : State} {i : Input} {o : Observation}
    (step : Transition c s i o t) (bounded : NoticeBounded c s)
    (requests : Capacity.Requests.Bounded c s) : NoticeBounded c t := by
  cases step with
  | step _ _ _ hs => exact step_notice_bound hs bounded requests
  | refused | emptyTransport | emptyNotice => exact bounded
  | silentFailure _ _ _ _ _ _ _ hs => simpa only [NoticeBounded] using step_notice_bound hs bounded requests

theorem reachable_notice_bound {c : Config} {s : State}
    (reachable : Capacity.Steps c (initial c) s) : NoticeBounded c s := by
  induction reachable with
  | refl => exact Nat.zero_le _
  | tail before edge ih =>
    obtain ⟨i, o, step⟩ := edge
    exact transition_notice_bound step ih (Capacity.Requests.reachable_bound c _ before)

#print axioms reachable_notice_bound

end SshSpec.Memory

namespace SshSpec.Capacity.Notices

open Ssh SshSpec

theorem full_read_refused (c : Config) (valid : c.Valid) (s : State) (id : UInt32) (n : Nat)
    (full : c.noticeLimit ≤ s.notices.length) :
    Transition c s (.read id n) .refused s := by
  apply Transition.refused _ _ valid rfl
  rintro ⟨t, step⟩
  cases step
  have room : noticeRoom c s := by assumption
  unfold noticeRoom at room
  omega

/-- EOF delivery waits for application notice space; it is not silently
marked delivered or discarded while that space is full. -/
theorem full_eof_waits (c : Config) (s : State) (id : UInt32)
    (full : c.noticeLimit ≤ s.notices.length) :
    ¬ ∃ o t, Transition c s (.deliverEof id) o t := by
  have disabled : ¬ ∃ t, EngineStep c s (.deliverEof id) t := by
    rintro ⟨t, step⟩
    cases step
    have room : noticeRoom c s := by assumption
    unfold noticeRoom at room
    omega
  rintro ⟨o, t, step⟩
  cases step with
  | step _ _ _ actual => exact disabled ⟨_, actual⟩
  | refused _ _ application _ => simp [applicationCommand] at application
  | silentFailure _ _ _ _ _ _ _ actual => exact disabled ⟨_, actual⟩

/-- Exhausting ordinary notice room never disables the terminal notice. -/
theorem failure_at_reserve (c : Config) (valid : c.Valid) (s : State)
    (live : s.closed = false) (full : s.notices.length = c.noticeLimit + 1) :
    Transition c s (.disconnect SSH_DISCONNECT_BY_APPLICATION) .none
      (disconnect s SSH_DISCONNECT_BY_APPLICATION) ∧
    (disconnect s SSH_DISCONNECT_BY_APPLICATION).notices.length = c.noticeLimit + 2 := by
  constructor
  · exact Transition.step _ _ _ valid (.disconnect _ _ live (fun _ => by decide))
  · simp [Memory.disconnect_notices, full]

theorem drain_resumes (c : Config) (valid : c.Valid) (s : State)
    (full : s.notices.length = c.noticeLimit) :
    ∃ notice tail, s.notices = notice :: tail ∧
      Transition c s .drainNotice (.notice (some notice)) { s with notices := tail } ∧
      noticeRoom c { s with notices := tail } := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, positive, _⟩ := id valid
  cases head : s.notices with
  | nil => simp [head] at full; omega
  | cons notice tail =>
    refine ⟨notice, tail, rfl, ?_, ?_⟩
    · simpa only [observe, head, List.head?_cons] using
        Transition.step _ _ _ valid (EngineStep.drainNotice s notice tail head)
    · unfold noticeRoom
      simp only [head, List.length_cons] at full
      change tail.length < c.noticeLimit
      omega

#print axioms full_read_refused
#print axioms full_eof_waits
#print axioms failure_at_reserve
#print axioms drain_resumes

end SshSpec.Capacity.Notices
