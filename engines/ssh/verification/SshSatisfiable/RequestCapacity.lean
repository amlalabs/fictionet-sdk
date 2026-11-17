import SshCapacity

namespace SshSpec.Capacity.Requests

open Ssh SshSpec

def Bounded (c : Config) (s : State) : Prop :=
  ∀ id, (s.requestsIn id).length ≤ c.requestLimit

def legacyRequest (s : State) (id : UInt32) : State :=
  { s with requestsIn := fun other => if other = id then
      s.requestsIn other ++ [⟨true, .shell⟩] else s.requestsIn other }

def legacyFlood (s : State) (id : UInt32) : Nat → State
  | 0 => s
  | n + 1 => legacyRequest (legacyFlood s id n) id

theorem legacy_request_unbounded (s : State) (id : UInt32) (bound : Nat) :
    bound < ((legacyFlood s id (bound + 1)).requestsIn id).length := by
  have count : ∀ n, ((legacyFlood s id n).requestsIn id).length = (s.requestsIn id).length + n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [legacyFlood, legacyRequest, ih, Nat.add_assoc]
  rw [count]
  omega

theorem queue_bound (c : Config) (s : State) (ch : Channel) (reply : Bool) (r : ChanReq)
    (bounded : Bounded c s) : Bounded c (queueChannelRequest c s ch reply r) := by
  intro id
  unfold queueChannelRequest
  dsimp only
  split
  · exact bounded id
  · split
    · rename_i room
      simp only
      split
      · rename_i same
        subst id
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · exact bounded id
    · split
      · exact bounded id
      · rename_i oldest tail head
        simp only
        split
        · rename_i same
          subst id
          have old := bounded ch.localId
          rw [head] at old
          simp only [List.length_cons] at old
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        · exact bounded id

theorem former_request_flood_rejected (c : Config) (s : State) (ch : Channel)
    (bounded : Bounded c s) (full : (s.requestsIn ch.localId).length = c.requestLimit) :
    queueChannelRequest c s ch true .shell ≠ legacyRequest s ch.localId := by
  intro eq
  have bound := queue_bound c s ch true .shell bounded ch.localId
  rw [eq] at bound
  simp [legacyRequest] at bound
  omega

theorem full_refuses_oldest (c : Config) (s : State) (ch : Channel) (reply : Bool) (r : ChanReq)
    (oldest : PendingRequest) (tail : List PendingRequest)
    (head : s.requestsIn ch.localId = oldest :: tail)
    (full : c.requestLimit ≤ (s.requestsIn ch.localId).length)
    (positive : c.requestLimit ≠ 0) :
    (queueChannelRequest c s ch reply r).requestsIn ch.localId = tail ++ [⟨reply, r⟩] ∧
    (queueChannelRequest c s ch reply r).ready = s.ready ++ requestReply ch.peer oldest.wantReply false ∧
    (queueChannelRequest c s ch reply r).channels = s.channels := by
  have noRoom : ¬tail.length + 1 < c.requestLimit := by
    simp only [head, List.length_cons] at full
    omega
  simp [queueChannelRequest, positive, noRoom, head]

@[simp] private theorem disconnect_requests (s : State) (r : UInt32) :
    (disconnect s r).requestsIn = s.requestsIn := by
  unfold disconnect
  split <;> rfl

@[simp] private theorem finishExchange_requests (s : State) :
    (finishExchange s).requestsIn = s.requestsIn := by
  unfold finishExchange
  split
  · split <;> rfl
  · rfl

@[simp] private theorem putChannel_requests (s : State) (ch : Channel) :
    (putChannel s ch).requestsIn = s.requestsIn := rfl

@[simp] private theorem applyRequest_requests (c : Config) (s : State) (ch : Channel) (r : ChanReq) :
    (applyRequest c s ch r).requestsIn = s.requestsIn := by
  cases r <;> rfl

@[simp] private theorem receiveDh_requests (c : Config) (s : State) (e : Int) :
    (receiveDh c s e).requestsIn = s.requestsIn := by
  unfold receiveDh
  repeat' (split <;> try dsimp only)
  all_goals simp

@[simp] private theorem receiveNewkeys_requests (s : State) :
    (receiveNewkeys s).requestsIn = s.requestsIn := by
  unfold receiveNewkeys
  repeat' split
  all_goals simp

@[simp] private theorem receiveKexinit_requests (c : Config) (s : State) (k : KexInit) (b : Bytes) :
    (receiveKexinit c s k b).requestsIn = s.requestsIn := by
  unfold receiveKexinit
  repeat' (split <;> try dsimp only)
  all_goals simp [beginExchange]

private theorem receive_requests (c : Config) (s : State) (p : Received) :
    (SshSpec.receive c s p).requestsIn = s.requestsIn := by
  rcases p with ⟨m, payload⟩
  cases hx : s.exchange with
  | none =>
    cases m <;> simp [SshSpec.receive, hx, stop]
    split <;> rfl
  | some x =>
    cases skip : x.skipNext
    · cases m <;> simp [SshSpec.receive, hx, skip, stop]
      split <;> rfl
    · simp [SshSpec.receive, hx, skip]

private theorem authResult_requests (c : Config) (s : State) (method : Bytes) (ok : Bool) :
    (authResult c s method ok).requestsIn = s.requestsIn := by
  unfold authResult
  split <;> dsimp only <;> split <;> rfl

private theorem authenticate_requests (c : Config) (s : State) (u service : Bytes) (m : AuthMethod) :
    (authenticate c s u service m).requestsIn = s.requestsIn := by
  simp only [authenticate]
  repeat' split
  all_goals simp only [authResult_requests, authReply]

private theorem closeChannel_bound (c : Config) (s : State) (ch : Channel)
    (bounded : Bounded c s) : Bounded c (closeChannel s ch) := by
  intro id
  simp only [closeChannel, putChannel_requests]
  split
  · exact Nat.zero_le _
  · exact bounded id

private theorem receiveChannel_bound (c : Config) (s : State) (ch : Channel) (m : Message)
    (bounded : Bounded c s) : Bounded c (receiveChannel c s ch m) := by
  unfold receiveChannel
  repeat' (split <;> try dsimp only)
  all_goals try first
    | exact queue_bound c s ch _ _ bounded
    | exact closeChannel_bound c _ _ bounded
    | simpa only [Bounded, disconnect_requests, putChannel_requests] using bounded
  all_goals simp only [Bounded, receiveData, receiveRequestReply, applyRequest]
  all_goals repeat' (split <;> try dsimp only)
  all_goals simpa only [Bounded, putChannel_requests, disconnect_requests] using bounded

private theorem connectionMessage_bound (c : Config) (s : State) (m : Message)
    (bounded : Bounded c s) : Bounded c (connectionMessage c s m) := by
  unfold connectionMessage
  repeat' split
  all_goals try first
    | exact receiveChannel_bound c _ _ _ bounded
    | simpa only [Bounded, disconnect_requests] using bounded
  all_goals simp only [Bounded, queueGlobal, receiveGlobalReply, receiveOpen, receiveConfirmation, receiveOpenFailure]
  all_goals repeat' (split <;> try dsimp only)
  all_goals simpa only [Bounded, disconnect_requests, putChannel_requests] using bounded

private theorem process_bound (c : Config) (s : State) (bounded : Bounded c s) :
    Bounded c (process c s) := by
  unfold process
  repeat' (split <;> try dsimp only)
  all_goals first
    | exact connectionMessage_bound c _ _ bounded
    | simpa only [Bounded, disconnect_requests, authenticate_requests] using bounded

private theorem answerRequest_bound (c : Config) (s : State) (ch : Channel) (accepted : Bool)
    (bounded : Bounded c s) : Bounded c (answerRequest c s ch accepted) := by
  unfold answerRequest
  split
  · exact bounded
  · rename_i q tail head
    simp only
    have next : Bounded c { s with requestsIn := fun id => if id = ch.localId then tail else s.requestsIn id } := by
      intro id
      change (if id = ch.localId then tail else s.requestsIn id).length ≤ c.requestLimit
      split
      · have old := bounded ch.localId
        rw [head] at old
        simp only [List.length_cons] at old
        omega
      · exact bounded id
    split
    · simpa only [Bounded, applyRequest_requests] using next
    · exact next

theorem step_bound (c : Config) (s : State) (i : Input) (t : State)
    (step : EngineStep c s i t) (bounded : Bounded c s) : Bounded c t := by
  cases step
  all_goals try first
    | exact process_bound c _ bounded
    | exact answerRequest_bound c _ _ _ bounded
    | exact closeChannel_bound c _ _ bounded
    | simpa only [Bounded, disconnect_requests, receive_requests] using bounded
  all_goals simp only [Bounded, flushTransport, flushService, sentEffects, answerOpen, answerGlobal,
    forwardResult, openLocal, localRequest, sendData, readData, reportExit, tick, transmitted,
    beginExchange, emit]
  all_goals repeat' (split <;> try dsimp only)
  all_goals simpa only [Bounded, putChannel_requests, disconnect_requests, receiveDh_requests,
    finishExchange_requests, applyRequest_requests, stop] using bounded

theorem transition_bound (c : Config) (s : State) (i : Input) (o : Observation) (t : State)
    (transition : Transition c s i o t) (bounded : Bounded c s) : Bounded c t := by
  cases transition with
  | step _ _ _ step => exact step_bound c _ _ _ step bounded
  | refused => exact bounded
  | emptyTransport => exact bounded
  | emptyNotice => exact bounded
  | silentFailure _ _ _ _ _ _ _ step =>
    have bound := step_bound c _ _ _ step bounded
    exact bound

theorem reachable_bound (c : Config) (s : State) (reachable : Capacity.Steps c (initial c) s) :
    Bounded c s := by
  induction reachable with
  | refl => intro id; exact Nat.zero_le _
  | tail _ transition ih =>
    obtain ⟨i, o, step⟩ := transition
    exact transition_bound c _ i o _ step ih

#print axioms legacy_request_unbounded
#print axioms former_request_flood_rejected
#print axioms full_refuses_oldest
#print axioms queue_bound
#print axioms step_bound
#print axioms transition_bound
#print axioms reachable_bound

end SshSpec.Capacity.Requests
