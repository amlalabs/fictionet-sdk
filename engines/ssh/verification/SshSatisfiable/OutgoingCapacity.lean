import SshCapacity

namespace SshSpec.Capacity.Outgoing

open Ssh SshSpec

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

@[simp] theorem globals_nil : globalRequests [] = [] := rfl

@[simp] theorem globals_append (xs ys : List Msg) :
    globalRequests (xs ++ ys) = globalRequests xs ++ globalRequests ys :=
  List.filterMap_append

theorem globals_cons (m : Msg) (xs : List Msg) :
    globalRequests (m :: xs) = globalRequests [m] ++ globalRequests xs := by
  exact globals_append [m] xs

@[simp] theorem requestReply_globals (peer : UInt32) (reply accepted : Bool) :
    globalRequests (requestReply peer reply accepted) = [] := by
  cases reply <;> cases accepted <;> rfl

@[simp] theorem requestReplies_globals (peer : UInt32) (qs : List PendingRequest) :
    globalRequests ((qs.map (fun q => requestReply peer q.wantReply false)).flatten) = [] := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [List.flatten_cons, ih]

@[simp] theorem putChannel_count (s : State) (ch : Channel) :
    pendingGlobalReplies (putChannel s ch) = pendingGlobalReplies s := rfl

@[simp] theorem emit_count (s : State) (m : Message) :
    pendingGlobalReplies (emit s m) = pendingGlobalReplies s := rfl

@[simp] theorem stop_count (s : State) (r : UInt32) :
    pendingGlobalReplies (stop s r) = s.globalOut.length := rfl

@[simp] theorem disconnect_count (s : State) (r : UInt32) :
    pendingGlobalReplies (disconnect s r) = s.globalOut.length := by
  unfold disconnect
  split <;> rfl

theorem stop_le (s : State) (r : UInt32) :
    pendingGlobalReplies (stop s r) ≤ pendingGlobalReplies s := by
  rw [stop_count]
  unfold pendingGlobalReplies
  omega

theorem disconnect_le (s : State) (r : UInt32) :
    pendingGlobalReplies (disconnect s r) ≤ pendingGlobalReplies s := by
  rw [disconnect_count]
  unfold pendingGlobalReplies
  omega

@[simp] theorem beginExchange_count (c : Config) (s : State) :
    pendingGlobalReplies (beginExchange c s) = pendingGlobalReplies s := by
  simp [pendingGlobalReplies, beginExchange, globalRequests]

@[simp] theorem finishExchange_count (s : State) :
    pendingGlobalReplies (finishExchange s) = pendingGlobalReplies s := by
  unfold finishExchange
  repeat' (split <;> try rfl)

@[simp] theorem applyRequest_count (c : Config) (s : State) (ch : Channel) (r : ChanReq) :
    pendingGlobalReplies (applyRequest c s ch r) = pendingGlobalReplies s := by
  cases r <;> rfl

attribute [local irreducible] receiveDh receiveKexinit authenticate SshSpec.receive process sentEffects

theorem receiveDh_le (c : Config) (s : State) (e : Int) :
    pendingGlobalReplies (receiveDh c s e) ≤ pendingGlobalReplies s := by
  unfold receiveDh
  repeat' (split <;> try dsimp only)
  all_goals first
    | exact disconnect_le _ _
    | simp [pendingGlobalReplies, globalRequests]

theorem receiveNewkeys_le (s : State) :
    pendingGlobalReplies (receiveNewkeys s) ≤ pendingGlobalReplies s := by
  unfold receiveNewkeys
  repeat' split
  all_goals try rw [finishExchange_count]
  all_goals first
    | exact disconnect_le _ _
    | exact Nat.le_refl _

theorem receiveKexinit_le (c : Config) (s : State) (k : KexInit) (bytes : Bytes) :
    pendingGlobalReplies (receiveKexinit c s k bytes) ≤ pendingGlobalReplies s := by
  unfold receiveKexinit
  repeat' (split <;> try dsimp only)
  all_goals try rw [disconnect_count]
  all_goals simp [pendingGlobalReplies, beginExchange, globalRequests]
  all_goals omega

theorem queueGlobal_count (c : Config) (s : State) (reply : Bool) (r : GlobalReq) :
    pendingGlobalReplies (queueGlobal c s reply r) = pendingGlobalReplies s := by
  unfold queueGlobal
  dsimp only
  repeat' split
  all_goals simp [pendingGlobalReplies, globalRequests]

theorem queueChannelRequest_count (c : Config) (s : State) (ch : Channel) (reply : Bool) (r : ChanReq) :
    pendingGlobalReplies (queueChannelRequest c s ch reply r) = pendingGlobalReplies s := by
  unfold queueChannelRequest
  dsimp only
  repeat' split
  all_goals simp [pendingGlobalReplies]

theorem closeChannel_count (s : State) (ch : Channel) :
    pendingGlobalReplies (closeChannel s ch) = pendingGlobalReplies s := by
  simp only [closeChannel, pendingGlobalReplies, putChannel, globals_append,
    requestReplies_globals]
  simp [globalRequests]

def keepOnClose (peer : UInt32) : Msg → Bool
  | .channelData r .. | .channelExtendedData r .. | .channelRequest r .. => r != peer
  | _ => true

theorem filter_channel_globals (peer : UInt32) (messages : List Msg) :
    globalRequests (messages.filter (keepOnClose peer)) = globalRequests messages := by
  induction messages with
  | nil => rfl
  | cons m messages ih =>
    cases m
    case globalRequest reply r =>
      cases reply <;> simpa [List.filter_cons, keepOnClose, globalRequests] using ih
    case channelData recipient data =>
      cases same : (recipient != peer) <;>
        simpa [List.filter_cons, keepOnClose, same, globalRequests] using ih
    case channelExtendedData recipient code data =>
      cases same : (recipient != peer) <;>
        simpa [List.filter_cons, keepOnClose, same, globalRequests] using ih
    case channelRequest recipient reply request =>
      cases same : (recipient != peer) <;>
        simpa [List.filter_cons, keepOnClose, same, globalRequests] using ih
    all_goals simpa [List.filter_cons, keepOnClose, globalRequests] using ih

theorem receiveClose_count (s : State) (ch : Channel) :
    pendingGlobalReplies (receiveClose s ch) = pendingGlobalReplies s := by
  unfold receiveClose
  rw [closeChannel_count]
  change s.globalOut.length + (globalRequests (s.ready.filter (keepOnClose ch.peer))).length +
    (globalRequests s.transportReady).length = pendingGlobalReplies s
  rw [filter_channel_globals]
  rfl

theorem receiveGlobalReply_le (c : Config) (s : State) (success : Bool) (bytes : Bytes) :
    pendingGlobalReplies (receiveGlobalReply c s success bytes) ≤ pendingGlobalReplies s := by
  unfold receiveGlobalReply
  repeat' (split <;> try dsimp only)
  all_goals try rw [disconnect_count]
  all_goals simp_all [pendingGlobalReplies]
  all_goals omega

theorem receiveOpen_le (c : Config) (s : State) (peer window maxPacket : UInt32) (kind : ChanType) :
    pendingGlobalReplies (receiveOpen c s peer window maxPacket kind) ≤ pendingGlobalReplies s := by
  unfold receiveOpen
  repeat' (split <;> try dsimp only)
  all_goals first
    | exact disconnect_le _ _
    | simp [pendingGlobalReplies, putChannel, globalRequests]

theorem receiveConfirmation_le (c : Config) (s : State) (id peer window maxPacket : UInt32) (bytes : Bytes) :
    pendingGlobalReplies (receiveConfirmation c s id peer window maxPacket bytes) ≤ pendingGlobalReplies s := by
  unfold receiveConfirmation
  repeat' split
  all_goals first
    | exact disconnect_le _ _
    | simp [pendingGlobalReplies, globalRequests]

theorem receiveRequestReply_le (c : Config) (s : State) (ch : Channel) (accepted : Bool) :
    pendingGlobalReplies (receiveRequestReply c s ch accepted) ≤ pendingGlobalReplies s := by
  unfold receiveRequestReply
  repeat' (split <;> try dsimp only)
  all_goals try rw [applyRequest_count]
  all_goals try rw [putChannel_count]
  all_goals first
    | exact disconnect_le _ _
    | exact Nat.le_refl _

theorem receiveData_le (s : State) (ch : Channel) (kind : Option UInt32) (bytes : Bytes) :
    pendingGlobalReplies (receiveData s ch kind bytes) ≤ pendingGlobalReplies s := by
  unfold receiveData
  repeat' (split <;> try dsimp only)
  all_goals first
    | exact disconnect_le _ _
    | exact Nat.le_refl _

theorem receiveChannel_le (c : Config) (s : State) (ch : Channel) (m : Message) :
    pendingGlobalReplies (receiveChannel c s ch m) ≤ pendingGlobalReplies s := by
  unfold receiveChannel
  repeat' (split <;> try dsimp only)
  all_goals try rw [queueChannelRequest_count]
  all_goals try rw [receiveClose_count]
  all_goals try rw [applyRequest_count]
  all_goals try rw [putChannel_count]
  all_goals first
    | exact disconnect_le _ _
    | exact receiveRequestReply_le _ _ _ _
    | exact receiveData_le _ _ _ _
    | exact Nat.le_refl _

theorem receiveOpenFailure_le (s : State) (id reason : UInt32) :
    pendingGlobalReplies (receiveOpenFailure s id reason) ≤ pendingGlobalReplies s := by
  unfold receiveOpenFailure
  repeat' split
  all_goals first | exact disconnect_le _ _ | exact Nat.le_refl _

theorem connectionMessage_le (c : Config) (s : State) (m : Message) :
    pendingGlobalReplies (connectionMessage c s m) ≤ pendingGlobalReplies s := by
  unfold connectionMessage
  repeat' split
  all_goals try rw [queueGlobal_count]
  all_goals first
    | exact receiveGlobalReply_le _ _ _ _
    | exact receiveOpen_le _ _ _ _ _ _
    | exact receiveConfirmation_le _ _ _ _ _ _ _
    | exact receiveChannel_le _ _ _ _
    | exact receiveOpenFailure_le _ _ _
    | exact disconnect_le _ _

private theorem authResult_count (c : Config) (s : State) (method : Bytes) (ok : Bool) :
    pendingGlobalReplies (authResult c s method ok) = pendingGlobalReplies s := by
  unfold authResult
  split <;> dsimp only <;> split <;>
    simp [authReply, pendingGlobalReplies, globalRequests, List.filterMap_append]

theorem authenticate_le (c : Config) (s : State) (u service : Bytes) (method : AuthMethod) :
    pendingGlobalReplies (authenticate c s u service method) ≤ pendingGlobalReplies s := by
  simp only [authenticate]
  repeat' split
  all_goals simp only [authResult_count, authReply]
  all_goals simp [pendingGlobalReplies, globalRequests, List.filterMap_append]

theorem process_le (c : Config) (s : State) :
    pendingGlobalReplies (process c s) ≤ pendingGlobalReplies s := by
  unfold process
  repeat' (split <;> try dsimp only)
  all_goals first
    | exact connectionMessage_le _ _ _
    | exact authenticate_le _ _ _ _ _
    | exact disconnect_le _ _
    | simp [pendingGlobalReplies, globalRequests]

theorem receiveMessage_le (c : Config) (s : State) (p : Received) (seq : UInt32) (e : ExtInfo) :
    pendingGlobalReplies (receiveMessage c s p seq e) ≤ pendingGlobalReplies s := by
  rcases p with ⟨m, bytes⟩
  cases m <;> simp only [receiveMessage]
  all_goals repeat' split
  all_goals first
    | exact receiveKexinit_le _ _ _ _
    | exact receiveDh_le _ _ _
    | exact receiveNewkeys_le _
    | exact stop_le _ _
    | simp [pendingGlobalReplies]

theorem receive_le (c : Config) (s : State) (p : Received) :
    pendingGlobalReplies (SshSpec.receive c s p) ≤ pendingGlobalReplies s := by
  have packet : pendingGlobalReplies (receivePacket c s p) ≤ pendingGlobalReplies s := by
    apply receivePacket_cases c s p (fun t => pendingGlobalReplies t ≤ pendingGlobalReplies s)
    · exact disconnect_le _ _
    · intro _ _ _; exact Nat.le_refl _
    · exact receiveMessage_le _ _ _ _ _
  have begin : ∀ t, pendingGlobalReplies (beginExchange c t) = pendingGlobalReplies t := by
    intro t; simp [pendingGlobalReplies, beginExchange, globalRequests]
  unfold SshSpec.receive rekeyOnReceipt
  split
  · rw [begin]; exact packet
  · exact packet

theorem sentEffects_le (c : Config) (s : State) (m : Message) :
    pendingGlobalReplies (sentEffects c s m) ≤
      pendingGlobalReplies s + (globalRequests [m]).length := by
  unfold sentEffects
  repeat' (split <;> try dsimp only)
  all_goals try rw [finishExchange_count]
  all_goals try rw [disconnect_count]
  all_goals try rw [stop_count]
  all_goals first
    | exact receiveDh_le c _ _
    | simp_all [pendingGlobalReplies, putChannel, globalRequests]
  all_goals omega

theorem flushTransport_le (c : Config) (s : State) :
    pendingGlobalReplies (flushTransport c s) ≤ pendingGlobalReplies s := by
  unfold flushTransport
  split
  · exact Nat.le_refl _
  · rename_i m tail head
    have effect := sentEffects_le c (emit { s with transportReady := tail } m) m
    have conserved : pendingGlobalReplies (emit { s with transportReady := tail } m) +
        (globalRequests [m]).length = pendingGlobalReplies s := by
      simp only [pendingGlobalReplies, emit, head]
      rw [globals_cons m tail]
      simp only [List.length_append]
      omega
    exact effect.trans_eq conserved

theorem flushService_le (c : Config) (s : State) :
    pendingGlobalReplies (flushService c s) ≤ pendingGlobalReplies s := by
  unfold flushService
  split
  · exact Nat.le_refl _
  · rename_i m tail head
    have effect := sentEffects_le c (emit { s with ready := tail } m) m
    have conserved : pendingGlobalReplies (emit { s with ready := tail } m) +
        (globalRequests [m]).length = pendingGlobalReplies s := by
      simp only [pendingGlobalReplies, emit, head]
      rw [globals_cons m tail]
      simp only [List.length_append]
      omega
    exact effect.trans_eq conserved

theorem tick_le (c : Config) (s : State) (elapsed : Nat) :
    pendingGlobalReplies (tick c s elapsed) ≤ pendingGlobalReplies s := by
  unfold tick
  generalize advancedEq : ({ s with now := s.now + elapsed } : State) = advanced
  dsimp only
  have count : pendingGlobalReplies advanced = pendingGlobalReplies s := by rw [← advancedEq]; rfl
  rw [← count]
  repeat' split
  all_goals first
    | exact disconnect_le _ _
    | simp only [beginExchange_count, Nat.le_refl]

theorem transmitted_count (c : Config) (s : State) (epoch bytes : Nat) :
    pendingGlobalReplies (transmitted c s epoch bytes) = pendingGlobalReplies s := by
  unfold transmitted
  generalize firstEq : ({ s with unaccounted := none } : State) = base
  dsimp only
  generalize secondEq : (if epoch = base.sendEpoch then
    { base with transmitted := base.transmitted + bytes } else base) = advanced
  have count : pendingGlobalReplies advanced = pendingGlobalReplies s := by
    rw [← secondEq]
    split <;> rw [← firstEq] <;> rfl
  rw [← count]
  repeat' split
  all_goals simp only [beginExchange_count]

theorem answerGlobal_count (c : Config) (s : State) (accepted : Bool) (allocated : UInt32) :
    pendingGlobalReplies (answerGlobal c s accepted allocated) = pendingGlobalReplies s := by
  simp only [answerGlobal, forwardResult]
  repeat' (split <;> try dsimp only)
  all_goals simp [pendingGlobalReplies, globalRequests]

theorem enqueue_global_bound (c : Config) (s : State) (reply : Bool) (r : GlobalReq)
    (room : pendingGlobalReplies s < c.globalLimit) :
    pendingGlobalReplies { s with ready := s.ready ++ [.globalRequest reply r] } ≤ c.globalLimit := by
  simp only [pendingGlobalReplies, globalRequests] at room
  simp [pendingGlobalReplies, globalRequests, List.filterMap_append]
  omega

theorem sendGeneric_count (s : State) (m : Message) (kind : genericSend m = true) :
    pendingGlobalReplies { s with transportReady := s.transportReady ++ [m] } = pendingGlobalReplies s := by
  cases m <;> simp [genericSend] at kind
  all_goals simp [pendingGlobalReplies, globalRequests]

theorem answerRequest_count (c : Config) (s : State) (ch : Channel) (accepted : Bool) :
    pendingGlobalReplies (answerRequest c s ch accepted) = pendingGlobalReplies s := by
  simp only [answerRequest, applyRequest, putChannel, requestReply]
  repeat' (split <;> try dsimp only)
  all_goals simp [pendingGlobalReplies, globalRequests]

theorem step_bound (c : Config) (s : State) (i : Input) (t : State)
    (step : EngineStep c s i t) (bounded : pendingGlobalReplies s ≤ c.globalLimit) :
    pendingGlobalReplies t ≤ c.globalLimit := by
  cases step
  case transportLost =>
    exact (stop_le _ _).trans bounded
  case globalRequest reply request live room service replyRoom valid fits =>
    exact enqueue_global_bound c s reply request replyRoom
  case sendGeneric m live identified room kind valid fits =>
    simpa only [sendGeneric_count s m kind] using bounded
  case splitData peer bytes tail kind _ _ _ _ head _ _ _ _ _ _ =>
    simp only [pendingGlobalReplies, globalRequests, emit] at bounded ⊢
    rw [head] at bounded
    cases kind <;> simpa [dataMsg] using bounded
  all_goals try first
    | exact (receive_le c _ _).trans bounded
    | exact (process_le c _).trans bounded
    | exact (flushTransport_le c _).trans bounded
    | exact (flushService_le c _).trans bounded
    | exact (tick_le c _ _).trans bounded
    | exact (disconnect_le _ _).trans bounded
    | simpa only [beginExchange_count, transmitted_count, answerGlobal_count,
        answerRequest_count, closeChannel_count] using bounded
  all_goals simp only [pendingGlobalReplies, answerOpen, openLocal, localRequest, sendData,
    readData, reportExit, putChannel]
  all_goals repeat' (split <;> try dsimp only)
  all_goals simp_all [pendingGlobalReplies, globalRequests]

theorem transition_bound (c : Config) (s : State) (i : Input) (o : Observation) (t : State)
    (transition : Transition c s i o t) (bounded : pendingGlobalReplies s ≤ c.globalLimit) :
    pendingGlobalReplies t ≤ c.globalLimit := by
  cases transition with
  | step _ _ _ step => exact step_bound c _ _ _ step bounded
  | refused => exact bounded
  | emptyTransport => exact bounded
  | emptyNotice => exact bounded
  | silentFailure _ _ _ _ _ _ _ step =>
    have bound := step_bound c _ _ _ step bounded
    exact bound

theorem reachable_bound (c : Config) (s : State) (reachable : Capacity.Steps c (initial c) s) :
    pendingGlobalReplies s ≤ c.globalLimit := by
  induction reachable with
  | refl => exact Nat.zero_le _
  | tail _ edge ih =>
    obtain ⟨i, o, step⟩ := edge
    exact transition_bound c _ i o _ step ih

def legacyEnqueue (s : State) : State :=
  { s with ready := s.ready ++ [.globalRequest true (.other («name» "pending@example.com") [])] }

theorem legacyEnqueue_count (s : State) :
    pendingGlobalReplies (legacyEnqueue s) = pendingGlobalReplies s + 1 := by
  simp only [legacyEnqueue, pendingGlobalReplies, globalRequests, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil, List.length_append, List.length_cons, List.length_nil]
  omega

def legacyFlood (s : State) : Nat → State
  | 0 => s
  | n + 1 => legacyEnqueue (legacyFlood s n)

theorem legacy_outgoing_unbounded (s : State) (bound : Nat) :
    bound < pendingGlobalReplies (legacyFlood s (bound + 1)) := by
  have count : ∀ n, pendingGlobalReplies (legacyFlood s n) = pendingGlobalReplies s + n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [legacyFlood, legacyEnqueue_count, ih]; omega
  rw [count]
  omega

theorem full_api_refused (c : Config) (valid : c.Valid) (s : State) (reply : Bool) (r : GlobalReq)
    (full : c.globalLimit ≤ pendingGlobalReplies s) :
    Transition c s (.globalRequest reply r) .refused s := by
  apply Transition.refused s _ valid rfl
  rintro ⟨t, step⟩
  cases step
  rename_i live service replyRoom valid fits
  omega

#print axioms legacy_outgoing_unbounded
#print axioms full_api_refused
#print axioms step_bound
#print axioms transition_bound
#print axioms reachable_bound

end SshSpec.Capacity.Outgoing
