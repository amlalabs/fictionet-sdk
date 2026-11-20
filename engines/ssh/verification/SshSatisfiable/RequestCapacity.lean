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
    · exact bounded id

theorem former_request_flood_rejected (c : Config) (s : State) (ch : Channel)
    (bounded : Bounded c s) (full : (s.requestsIn ch.localId).length = c.requestLimit) :
    queueChannelRequest c s ch true .shell ≠ legacyRequest s ch.localId := by
  intro eq
  have bound := queue_bound c s ch true .shell bounded ch.localId
  rw [eq] at bound
  simp [legacyRequest] at bound
  omega

/-! ## `process` never meets a full request queue

RFC 4254 sections 4 and 5.4. When the oldest packet is a request `process`
would queue for the application, `EngineStep.process` requires
`requestFull c s = false`. The two theorems below show that `process` then
takes the zero-limit branch or the branch with room: no request the
application was shown is ever replaced. The hypotheses are exactly the
conditions under which `process` reaches `queueGlobal` or
`queueChannelRequest`. -/

/-- A GLOBAL_REQUEST that `process` queues finds the zero limit or room. -/
theorem process_never_evicts_global (c : Config) (s : State) (p : Inbound) (tail : List Inbound)
    (reply : Bool) (r : GlobalReq)
    (head : s.inbox = p :: tail) (message : p.packet.message = .globalRequest reply r)
    (admitted : p.serviceAllowed = true) (active : connectionActive s = true)
    (notFull : requestFull c s = false) :
    (c.globalLimit = 0 ∨ s.globalIn.length < c.globalLimit) ∧
    process c s =
      if c.globalLimit = 0 then
        { s with inbox := tail, ready := s.ready ++ (if reply then [.requestFailure] else []) }
      else
        { s with
          inbox := tail
          globalIn := s.globalIn ++ [⟨reply, r⟩]
          notices := s.notices ++ [.global r] } := by
  have room : c.globalLimit = 0 ∨ s.globalIn.length < c.globalLimit := by
    simp only [requestFull, head, message, admitted, active, Bool.true_and,
      decide_eq_false_iff_not, not_and, Nat.not_le] at notFull
    by_cases zero : c.globalLimit = 0
    · exact Or.inl zero
    · exact Or.inr (notFull (Nat.pos_of_ne_zero zero))
  have active0 : activeService s = some («name» "ssh-connection") := by
    simpa [connectionActive] using active
  have active' : activeService { s with inbox := tail } = some («name» "ssh-connection") := active0
  refine ⟨room, ?_⟩
  unfold process
  simp only [head, message, Message.number, Ssh.msgNum, Ssh.encodeMsg, active', admitted, connectionActive,
    connectionMessage, queueGlobal]
  rcases room with zero | less
  · simp [zero]
  · have nz : c.globalLimit ≠ 0 := by omega
    simp [nz, less]

/-- A CHANNEL_REQUEST that `process` queues (one that is not a notice, for a
confirmed channel that has neither received nor sent CLOSE) finds the zero
limit or room. -/
theorem process_never_evicts_channel (c : Config) (s : State) (p : Inbound) (tail : List Inbound)
    (id : UInt32) (reply : Bool) (r : ChanReq) (ch : Channel)
    (head : s.inbox = p :: tail) (message : p.packet.message = .channelRequest id reply r)
    (admitted : p.serviceAllowed = true) (active : connectionActive s = true)
    (known : channel s id = some ch) (open_ : ch.receivedClose = false)
    (confirmed : ch.confirmed = true) (notClosing : ch.closing = false)
    (decided : isNotice r = false)
    (notFull : requestFull c s = false) :
    (c.requestLimit = 0 ∨ (s.requestsIn ch.localId).length < c.requestLimit) ∧
    process c s =
      if c.requestLimit = 0 then
        { s with inbox := tail, ready := s.ready ++ requestReply ch.peer reply false }
      else
        { s with
          inbox := tail
          requestsIn := fun other => if other = ch.localId then
            s.requestsIn other ++ [⟨reply, r⟩] else s.requestsIn other
          notices := s.notices ++ [.request ch.localId r] } := by
  have hid : ch.localId = id := by
    simpa using List.find?_some known
  have room : c.requestLimit = 0 ∨ (s.requestsIn ch.localId).length < c.requestLimit := by
    simp only [requestFull, head, message, admitted, active, known, open_, confirmed, notClosing,
      decided, Bool.true_and, Bool.not_false, decide_eq_false_iff_not, not_and, Nat.not_le]
      at notFull
    rw [hid]
    by_cases zero : c.requestLimit = 0
    · exact Or.inl zero
    · exact Or.inr (notFull (Nat.pos_of_ne_zero zero))
  have active0 : activeService s = some («name» "ssh-connection") := by
    simpa [connectionActive] using active
  have active' : activeService { s with inbox := tail } = some («name» "ssh-connection") := active0
  refine ⟨room, ?_⟩
  have known' : channel { s with inbox := tail } id = some ch := known
  unfold process
  simp only [head, message, Message.number, Ssh.msgNum, Ssh.encodeMsg, active', admitted, connectionActive,
    connectionMessage, Message.recipient, Ssh.chanRecipient, known', receiveChannel, open_,
    confirmed, notClosing, decided, queueChannelRequest]
  rcases room with zero | less
  · simp [zero]
  · have nz : c.requestLimit ≠ 0 := by omega
    simp [nz, less]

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
  have rekey : (rekeyOnReceipt c (receivePacket c s p)).requestsIn = (receivePacket c s p).requestsIn := by
    unfold rekeyOnReceipt; split <;> rfl
  rw [SshSpec.receive, rekey]
  apply receivePacket_cases c s p (fun t => t.requestsIn = s.requestsIn)
  · simp only [disconnect, stop, emit]; split <;> rfl
  · intro _ _ _; rfl
  · rcases p with ⟨m, payload⟩
    cases m <;> simp [receiveMessage, stop]
    split <;> rfl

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
#print axioms process_never_evicts_global
#print axioms process_never_evicts_channel
#print axioms queue_bound
#print axioms step_bound
#print axioms transition_bound
#print axioms reachable_bound

end SshSpec.Capacity.Requests
