import SshOutputCapacity

/-! Service send admission reserves a complete channel-close reply batch. -/

namespace SshSpec.Memory

open Ssh SshSpec

theorem dh_ready (c : Config) (s : State) (e : Int) :
    (receiveDh c s e).ready.length ≤ s.ready.length := by
  unfold receiveDh
  repeat' first
    | exact Nat.le_refl _
    | (simp only [disconnect_ready]; exact Nat.zero_le _)
    | split
    | dsimp only

theorem kexinit_ready (c : Config) (s : State) (k : KexInit) (payload : Bytes) :
    (receiveKexinit c s k payload).ready.length ≤ s.ready.length := by
  have same : (if s.exchange.isNone then beginExchange c s else s).ready = s.ready := by
    split <;> rfl
  unfold receiveKexinit
  dsimp only
  generalize (if s.exchange.isNone then beginExchange c s else s) = u at same ⊢
  repeat' first
    | (simp only [disconnect_ready]; exact Nat.zero_le _)
    | (apply Nat.le_of_eq; simpa using congrArg List.length same)
    | split

theorem newkeys_ready (s : State) : (receiveNewkeys s).ready.length ≤ s.ready.length := by
  unfold receiveNewkeys
  repeat' split
  all_goals simp

section
attribute [local irreducible] SshSpec.receiveKexinit SshSpec.receiveDh SshSpec.receiveNewkeys
  SshSpec.stop

theorem receiveMessage_ready (c : Config) (s : State) (p : Received) (seq : UInt32)
    (e : ExtInfo) : (receiveMessage c s p seq e).ready.length ≤ s.ready.length := by
  rcases p with ⟨m, payload⟩
  cases m <;> simp only [receiveMessage]
  all_goals first
    | exact Nat.le_refl _
    | (rw [stop_ready]; exact Nat.zero_le _)
    | exact kexinit_ready c _ _ _
    | exact dh_ready c _ _
    | exact newkeys_ready _
    | (split <;> exact Nat.le_refl _)

theorem receive_ready (c : Config) (s : State) (p : Received) :
    (SshSpec.receive c s p).ready.length ≤ s.ready.length := by
  rw [SshSpec.receive, rekeyOnReceipt_ready]
  apply receivePacket_cases c s p (fun t => t.ready.length ≤ s.ready.length)
  · simp only [disconnect_ready]; exact Nat.zero_le _
  · intro _ _ _; exact Nat.le_refl _
  · exact receiveMessage_ready _ _ _ _ _


end

theorem sent_ready (c : Config) (s : State) (m : Message) :
    (sentEffects c s m).ready.length ≤ s.ready.length := by
  cases m <;> simp only [sentEffects]
  all_goals repeat' first
    | exact Nat.le_refl _
    | exact dh_ready c _ _
    | (simp only [disconnect_ready, stop_ready, finishExchange_ready];
        first | exact Nat.zero_le _ | exact Nat.le_refl _)
    | split

theorem tick_ready (c : Config) (s : State) (elapsed : Nat) :
    (tick c s elapsed).ready.length ≤ s.ready.length := by
  unfold tick
  dsimp only
  repeat' first | exact Nat.le_refl _ | (rw [disconnect_ready]; exact Nat.zero_le _) | split

theorem transmitted_ready (c : Config) (s : State) (epoch bytes : Nat) :
    (transmitted c s epoch bytes).ready.length ≤ s.ready.length := by
  unfold transmitted
  dsimp only
  repeat' first | exact Nat.le_refl _ | split

theorem forward_ready (c : Config) (s : State) (q : PendingGlobal) (accepted : Bool)
    (allocated : UInt32) : (forwardResult c s q accepted allocated).1.ready = s.ready := by
  unfold forwardResult
  repeat' (split <;> try dsimp only)

theorem answerGlobal_ready (c : Config) (s : State) (accepted : Bool) (allocated : UInt32) :
    (answerGlobal c s accepted allocated).ready.length ≤ s.ready.length + 1 := by
  unfold answerGlobal
  split
  · omega
  · rename_i q tail _
    dsimp only
    have same := forward_ready c { s with globalIn := tail } q accepted allocated
    generalize forwardResult c { s with globalIn := tail } q accepted allocated = result at same ⊢
    obtain ⟨u, ok, data⟩ := result
    change u.ready = s.ready at same
    simp only [List.length_append, same]
    split
    · split <;> simp
    · simp

theorem answerRequest_ready (c : Config) (s : State) (ch : Channel) (accepted : Bool) :
    (answerRequest c s ch accepted).ready.length ≤ s.ready.length + 1 := by
  unfold answerRequest
  split
  · omega
  · rename_i q tail _
    dsimp only
    have count := requestReply_length ch.peer q.wantReply
      (accepted && requestAllowed c ch q.request && c.authorizeRequest s.auth.user q.request)
    simp only [List.length_append]
    split
    · have same := (grow_applyRequest c { s with requestsIn := fun id =>
          if id = ch.localId then tail else s.requestsIn id } ch q.request).ready
      dsimp only at same ⊢
      omega
    · dsimp only
      omega

theorem step_ready_bound {c : Config} {s t : State} {i : Input}
    (step : EngineStep c s i t) (bounded : s.ready.length ≤ c.readyLimit)
    (requests : Capacity.Requests.Bounded c s) : t.ready.length ≤ c.readyLimit := by
  have single {t : State} (room : readyRoom c s) (grow : t.ready.length ≤ s.ready.length + 1) :
      t.ready.length ≤ c.readyLimit := by unfold readyRoom at room; omega
  cases step
  case receive => exact (receive_ready c s _).trans bounded
  case process room _ _ _ => exact (grow_process c s requests).ready.trans room
  case flushTransport m tail _ _ _ _ head _ _ _ _ =>
    simp only [flushTransport, head]
    exact (sent_ready c _ m).trans bounded
  case flushService m tail _ _ _ _ head _ _ _ _ =>
    simp only [flushService, head]
    apply (sent_ready c _ m).trans
    rw [head, List.length_cons] at bounded
    change tail.length ≤ c.readyLimit
    omega
  case tick => exact (tick_ready c s _).trans bounded
  case transmitted => exact (transmitted_ready c s _ _).trans bounded
  case answerGlobal room _ => exact single room (answerGlobal_ready c s _ _)
  case answerRequest room _ _ _ _ => exact single room (answerRequest_ready c s _ _)
  case closeChannel ch _ room _ _ =>
    have growth := (grow_closeChannel s ch).ready
    have req := requests ch.localId
    unfold readyBatchRoom at room
    omega
  case closeAfterExit ch _ room _ _ _ =>
    have growth := (grow_closeChannel s ch).ready
    have req := requests ch.localId
    unfold readyBatchRoom at room
    omega
  case answerOpen =>
    apply single (by assumption)
    unfold answerOpen
    split
    · omega
    · dsimp only
      split <;> simp
  case openLocal =>
    apply single (by assumption)
    unfold openLocal
    split <;> simp
  case channelRequest =>
    apply single (by assumption)
    unfold localRequest
    dsimp only
    split <;> simp
  case read => unfold readData; split <;> exact bounded
  case splitData peer bytes tail kind _ _ _ _ head _ _ _ _ _ _ =>
    rw [head, List.length_cons] at bounded
    simpa only [emit, List.length_cons] using bounded
  all_goals first
    | exact bounded
    | (rw [disconnect_ready]; exact Nat.zero_le _)
    | exact Nat.zero_le _
    | (apply single (by assumption); simp [sendData, reportExit])

theorem transition_ready_bound {c : Config} {s t : State} {i : Input} {o : Observation}
    (step : Transition c s i o t) (bounded : s.ready.length ≤ c.readyLimit)
    (requests : Capacity.Requests.Bounded c s) : t.ready.length ≤ c.readyLimit := by
  cases step with
  | step _ _ _ hs => exact step_ready_bound hs bounded requests
  | refused | emptyTransport | emptyNotice => exact bounded
  | silentFailure _ _ _ _ _ _ _ hs => simpa only using step_ready_bound hs bounded requests

theorem reachable_ready_bound {c : Config} {s : State}
    (reachable : Capacity.Steps c (initial c) s) : s.ready.length ≤ c.readyLimit := by
  induction reachable with
  | refl => exact Nat.zero_le _
  | tail before edge ih =>
    obtain ⟨i, o, step⟩ := edge
    exact transition_ready_bound step ih (Capacity.Requests.reachable_bound c _ before)

/-- Moving messages between the three send stages cannot hide an
unbounded backlog. Field bytes and the writer's current packet are separate. -/
theorem reachable_send_entries {c : Config} {s : State}
    (reachable : Capacity.Steps c (initial c) s) :
    s.ready.length + s.transportReady.length + s.output.length ≤
      c.readyLimit + c.transportLimit + c.outputLimit + 5 := by
  have service := reachable_ready_bound reachable
  have transport := reachable_transport_length reachable
  have output := reachable_output_bound reachable
  unfold OutputBounded at output
  split at output <;> omega

#print axioms reachable_ready_bound
#print axioms reachable_send_entries

end SshSpec.Memory

namespace SshSpec.Capacity.Ready

open Ssh SshSpec

/-- The largest channel-close reply batch is attainable: every pending
request may require a response, followed by the channel close. -/
theorem close_batch_exact (s : State) (ch : Channel) (n : Nat)
    (pending : s.requestsIn ch.localId = List.replicate n ⟨true, .shell⟩)
    (notClosing : ch.closing = false) :
    (closeChannel s ch).ready.length = s.ready.length + n + 1 := by
  have replies : (((List.replicate n (⟨true, .shell⟩ : PendingRequest)).map
      (fun r => requestReply ch.peer r.wantReply false)).flatten).length = n := by
    simp [requestReply]
  simp only [closeChannel, Memory.putChannel_ready, Memory.putChannel_requestsIn,
    pending, notClosing, Bool.false_eq_true, ite_false, List.length_append,
    List.length_cons, List.length_nil, replies]

theorem empty_batch_room (c : Config) (valid : c.Valid) (s : State) (empty : s.ready = []) :
    readyBatchRoom c s := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, batch, _⟩ := valid
  simpa only [readyBatchRoom, empty, List.length_nil, Nat.zero_add] using batch

/-- Even a zero-length application write spends a queue entry; a zero
byte charge is not permission to grow a full queue indefinitely. -/
theorem full_empty_write_refused (c : Config) (valid : c.Valid) (s : State) (id : UInt32)
    (full : c.readyLimit ≤ s.ready.length) :
    Transition c s (.sendData id none []) .refused s := by
  apply Transition.refused _ _ valid rfl
  rintro ⟨t, step⟩
  cases step
  have room : readyRoom c s := by assumption
  unfold readyRoom at room
  omega

theorem full_banner_refused (c : Config) (valid : c.Valid) (s : State) (text lang : Bytes)
    (full : c.readyLimit ≤ s.ready.length) :
    Transition c s (.banner text lang) .refused s := by
  apply Transition.refused _ _ valid rfl
  rintro ⟨t, step⟩
  cases step
  have room : readyRoom c s := by assumption
  unfold readyRoom at room
  omega

/-- Sending a service head strictly reduces the queue, including sends
whose post-send effects close the connection. -/
theorem flush_reduces (c : Config) (s : State) (m : Message) (tail : List Message)
    (head : s.ready = m :: tail) : (flushService c s).ready.length < s.ready.length := by
  have bound := Memory.sent_ready c (emit { s with ready := tail } m) m
  simp only [flushService, head]
  change (sentEffects c (emit { s with ready := tail } m) m).ready.length < tail.length + 1
  exact Nat.lt_succ_of_le bound

#print axioms close_batch_exact
#print axioms empty_batch_room
#print axioms full_empty_write_refused
#print axioms full_banner_refused
#print axioms flush_reduces

end SshSpec.Capacity.Ready
