import SshEngineSpec

/-! Finite capacity checks for the specification. These are not refinement
proofs over an implementation. RFC 4253 sections 4, 6 and 11.4 permit the
transport to stop reading while earlier packets await processing. -/

namespace SshSpec.Capacity

def Steps (c : Config) := Relation.ReflTransGen
  (fun s t : State => ∃ i o, Transition c s i o t)

def unknown : Received := ⟨.unrecognized 10 [], [10]⟩

def identified (c : Config) : State :=
  { initial c with
    identificationSent := true
    peerIdentification := some c.identification
    output := [.identification c.identification] }

/-- The former receive contract imposed no admission condition. -/
inductive LegacyReceive (c : Config) : State → State → Prop where
  | receive (s p) (live : s.closed = false)
      (peer : s.peerIdentification.isSome = true)
      (ours : s.identificationSent = true) :
      LegacyReceive c s (SshSpec.receive c s p)

def flood (c : Config) : Nat → State
  | 0 => identified c
  | n + 1 => SshSpec.receive c (flood c n) unknown

theorem flood_fields (c : Config) (n : Nat) :
    (flood c n).closed = false ∧
    (flood c n).peerIdentification = some c.identification ∧
    (flood c n).identificationSent = true ∧
    (flood c n).exchange = none ∧
    (flood c n).inbox.length = n := by
  induction n with
  | zero => simp [flood, identified, initial]
  | succ n ih =>
    simpa [flood, SshSpec.receive, unknown, ih.2.2.2.1] using ih

/-- Unrecognized packets enter the inbox and add no notice. -/
theorem flood_notices (c : Config) (n : Nat) : (flood c n).notices = [] := by
  induction n with
  | zero => simp [flood, identified, initial]
  | succ n ih =>
    have h := flood_fields c n
    simp [flood, SshSpec.receive, unknown, h.2.2.2.1, ih]

theorem legacy_flood (c : Config) (n : Nat) :
    Relation.ReflTransGen (LegacyReceive c) (identified c) (flood c n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have h := flood_fields c n
    exact ih.tail (.receive _ unknown h.1 (by simp [h.2.1]) h.2.2.1)

/-- Every proposed finite inbox bound is exceeded by a finite receive run.
No scheduling or fairness assumption bounds this prefix. -/
theorem legacy_unbounded (c : Config) (bound : Nat) :
    ∃ s, Relation.ReflTransGen (LegacyReceive c) (identified c) s ∧
      bound < s.inbox.length :=
  ⟨flood c (bound + 1), legacy_flood c _, by rw [(flood_fields c _).2.2.2.2]; omega⟩

theorem identified_reachable (c : Config) (valid : c.Valid) :
    Steps c (initial c) (identified c) := by
  have first : EngineStep c (initial c) .identify
      { initial c with
        identificationSent := true
        output := [.identification c.identification] } :=
    .identify _ rfl rfl (initial_output_room c valid)
  have second := EngineStep.peerIdentification
    { initial c with
      identificationSent := true
      output := [.identification c.identification] }
    c.identification rfl rfl valid.2.1 valid.2.2.1
  have start : Steps c (initial c) _ :=
    Relation.ReflTransGen.single ⟨_, _, Transition.step _ _ _ valid first⟩
  exact start.tail ⟨_, _, Transition.step _ _ _ valid second⟩

theorem admitted_flood_step (c : Config) (valid : c.Valid) (n : Nat)
    (room : n < c.inboxLimit) :
    Transition c (flood c n) (.receive unknown) .none (flood c (n + 1)) := by
  have h := flood_fields c n
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, positive, _⟩ := id valid
  exact .step _ _ _ valid (.receive _ unknown h.1 (by simp [h.2.1]) h.2.2.1
    ⟨by rw [h.2.2.2.2]; exact room, by rw [flood_notices]; exact positive⟩)

/-- A full inbox does not consume or reject the next peer packet. -/
theorem full_not_enabled (c : Config) (s : State)
    (full : c.inboxLimit ≤ s.inbox.length) (p : Received) :
    ¬ ∃ o t, Transition c s (.receive p) o t := by
  rintro ⟨o, t, step⟩
  cases step with
  | step _ _ _ h => cases h; simp_all [receiveRoom]; omega
  | refused _ _ application _ => simp [applicationCommand] at application
  | silentFailure _ _ _ _ _ _ _ h _ _ _ _ =>
    cases h
    simp_all [receiveRoom]
    omega

/-- All admitted prefixes of the old flood remain legal. -/
theorem flood_prefix (c : Config) (valid : c.Valid) (n : Nat)
    (within : n ≤ c.inboxLimit) : Steps c (initial c) (flood c n) := by
  induction n with
  | zero => exact identified_reachable c valid
  | succ n ih =>
    exact (ih (by omega)).tail ⟨_, _, admitted_flood_step c valid n (by omega)⟩

theorem former_flood_rejected (c : Config) :
    ¬ ∃ o t, Transition c (flood c c.inboxLimit) (.receive unknown) o t :=
  full_not_enabled c _ (by rw [(flood_fields c _).2.2.2.2]) unknown

theorem receiveKexinit_inbox (c : Config) (s : State) (k : KexInit) (payload : Bytes) :
    (receiveKexinit c s k payload).inbox.length ≤ s.inbox.length := by
  simp only [receiveKexinit, beginExchange, disconnect, stop, emit]
  repeat' split
  all_goals simp

theorem receiveDh_inbox (c : Config) (s : State) (e : Int) :
    (receiveDh c s e).inbox.length ≤ s.inbox.length := by
  simp only [receiveDh, disconnect, stop, emit]
  repeat' split
  all_goals simp

theorem receiveNewkeys_inbox (s : State) :
    (receiveNewkeys s).inbox.length ≤ s.inbox.length := by
  simp only [receiveNewkeys, finishExchange, disconnect, stop, emit]
  repeat' split
  all_goals simp

theorem receive_idle_inbox_bound (c : Config) (s : State) (p : Received)
    (idle : s.exchange = none) (room : receiveRoom c s) :
    (SshSpec.receive c s p).inbox.length ≤ c.inboxLimit := by
  rcases p with ⟨m, payload⟩
  have bound : s.inbox.length + 1 ≤ c.inboxLimit := by
    unfold receiveRoom at room
    omega
  unfold SshSpec.receive
  generalize advancedEq : ({ s with receiveSequence := s.receiveSequence + 1 } : State) = advanced
  dsimp only
  have keep : advanced.inbox = s.inbox := by rw [← advancedEq]
  have idle' : advanced.exchange = none := by rw [← advancedEq]; exact idle
  have bound' : advanced.inbox.length + 1 ≤ c.inboxLimit := by rw [keep]; exact bound
  split
  · rename_i current currentEq
    simp [idle'] at currentEq
  · cases m
    case kexinit k =>
      exact (receiveKexinit_inbox _ _ k _).trans (by omega)
    case kexdhInit e =>
      exact (receiveDh_inbox _ _ e).trans (by omega)
    case newkeys =>
      exact (receiveNewkeys_inbox _).trans (by omega)
    all_goals simp only [stop, List.length_append, List.length_cons, List.length_nil]
    all_goals repeat' split
    all_goals try dsimp only
    all_goals omega

theorem receive_exchange_inbox_bound (c : Config) (s : State) (p : Received)
    (x : Exchange) (exchange : s.exchange = some x) (room : receiveRoom c s) :
    (SshSpec.receive c s p).inbox.length ≤ c.inboxLimit := by
  rcases p with ⟨m, payload⟩
  have bound : s.inbox.length + 1 ≤ c.inboxLimit := by
    unfold receiveRoom at room
    omega
  unfold SshSpec.receive
  generalize advancedEq : ({ s with receiveSequence := s.receiveSequence + 1 } : State) = advanced
  dsimp only
  have keep : advanced.inbox = s.inbox := by rw [← advancedEq]
  have exchange' : advanced.exchange = some x := by rw [← advancedEq]; exact exchange
  have bound' : advanced.inbox.length + 1 ≤ c.inboxLimit := by rw [keep]; exact bound
  split
  · split
    · change advanced.inbox.length ≤ c.inboxLimit
      omega
    · cases m
      case kexinit k =>
        exact (receiveKexinit_inbox _ _ k _).trans (by omega)
      case kexdhInit e =>
        exact (receiveDh_inbox _ _ e).trans (by omega)
      case newkeys =>
        exact (receiveNewkeys_inbox _).trans (by omega)
      all_goals simp only [stop, List.length_append, List.length_cons, List.length_nil]
      all_goals repeat' split
      all_goals try dsimp only
      all_goals omega
  · rename_i currentEq
    simp [exchange'] at currentEq

/-- One admitted packet adds at most one pending service packet. -/
theorem receive_inbox_bound (c : Config) (s : State) (p : Received)
    (room : receiveRoom c s) :
    (SshSpec.receive c s p).inbox.length ≤ c.inboxLimit := by
  cases exchange : s.exchange with
  | none => exact receive_idle_inbox_bound c s p exchange room
  | some x => exact receive_exchange_inbox_bound c s p x exchange room

/-- The same packet becomes admissible after the queued work is processed.
The received sequence advances only on the admitted step. -/
theorem process_resume (c : Config) (valid : c.Valid) :
    let s := flood { c with inboxLimit := 1 } 1
    EngineStep c s .process (process c s) ∧
    EngineStep c (process c s) (.receive unknown) (SshSpec.receive c (process c s) unknown) ∧
    (process c s).receiveSequence = s.receiveSequence := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, positiveInbox, positive, transport, _, batch, _⟩ := valid
  dsimp only
  constructor
  · exact .process _ rfl (by simp [processEnabled, flood, identified, initial,
      SshSpec.receive, unknown]) (by
        simpa [transportRoom, flood, identified, initial, SshSpec.receive, unknown] using transport)
      (by simpa [readyBatchRoom, flood, identified, initial, SshSpec.receive, unknown] using batch)
      (by simpa [noticeRoom, flood, identified, initial, SshSpec.receive, unknown] using positive)
      (by simp [bufferFull, flood, identified, initial, SshSpec.receive, unknown])
      (by simp [requestFull, flood, identified, initial, SshSpec.receive, unknown])
  constructor
  · apply EngineStep.receive
    · rfl
    · simp [process, flood, identified, initial, SshSpec.receive, unknown, Message.number,
        Ssh.msgNum, Ssh.encodeMsg]
    · rfl
    · simpa [receiveRoom, process, flood, identified, initial, SshSpec.receive, unknown,
        Message.number, Ssh.msgNum, Ssh.encodeMsg]
        using And.intro positiveInbox positive
  · rfl

/-! RFC 4254 section 4 supplies an ordered failure response for global
requests. Draining the transport inbox alone did not bound these decisions. -/

def legacyGlobal (s : State) (reply : Bool) (request : GlobalReq) : State :=
  { s with
    globalIn := s.globalIn ++ [⟨reply, request⟩],
    notices := s.notices ++ [.global request] }

def globalFlood (s : State) : Nat → State
  | 0 => s
  | n + 1 => legacyGlobal (globalFlood s n) true (.other («name» "pending@example.com") [])

theorem legacy_global_unbounded (s : State) (bound : Nat) :
    bound < (globalFlood s (bound + 1)).globalIn.length := by
  have count : ∀ n, (globalFlood s n).globalIn.length = s.globalIn.length + n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [globalFlood, legacyGlobal, ih, Nat.add_assoc]
  rw [count]
  omega

theorem queueGlobal_bound (c : Config) (s : State) (reply : Bool) (request : GlobalReq)
    (within : s.globalIn.length ≤ c.globalLimit) :
    (queueGlobal c s reply request).globalIn.length ≤ c.globalLimit := by
  unfold queueGlobal
  split
  · exact within
  · split
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · split
      · exact within
      · rename_i oldest tail head
        simp only [List.length_append, List.length_cons, List.length_nil]
        simp only [head, List.length_cons] at within
        omega

/-- The old append is rejected at capacity, even with an empty inbox. -/
theorem former_global_flood_rejected (c : Config) (s : State) (reply : Bool) (request : GlobalReq)
    (full : s.globalIn.length = c.globalLimit) :
    (queueGlobal c s reply request).globalIn ≠ (legacyGlobal s reply request).globalIn := by
  intro same
  have bound := queueGlobal_bound c s reply request (by omega)
  rw [same] at bound
  simp only [legacyGlobal, List.length_append, List.length_cons, List.length_nil] at bound
  omega

/-- Only the oldest decision is refused, behind already queued replies.
No later response can overtake it, and its forwarding state is unchanged. -/
theorem global_full_refuses_oldest (c : Config) (s : State) (oldest : PendingGlobal)
    (tail : List PendingGlobal) (reply : Bool) (request : GlobalReq)
    (head : s.globalIn = oldest :: tail) (full : c.globalLimit ≤ s.globalIn.length)
    (positive : c.globalLimit ≠ 0) :
    (queueGlobal c s reply request).globalIn = tail ++ [⟨reply, request⟩] ∧
    (queueGlobal c s reply request).ready =
      s.ready ++ (if oldest.wantReply then [.requestFailure] else []) ∧
    (queueGlobal c s reply request).localForwards = s.localForwards := by
  have noRoom : ¬tail.length + 1 < c.globalLimit := by simp only [head, List.length_cons] at full; omega
  simp [queueGlobal, positive, head, noRoom]

@[simp] private theorem disconnect_global (s : State) (r : UInt32) :
    (disconnect s r).globalIn = s.globalIn := by
  unfold disconnect
  split <;> rfl

@[simp] private theorem finishExchange_global (s : State) :
    (finishExchange s).globalIn = s.globalIn := by
  unfold finishExchange
  split
  · split <;> rfl
  · rfl

@[simp] private theorem putChannel_global (s : State) (ch : Channel) :
    (putChannel s ch).globalIn = s.globalIn := rfl

@[simp] private theorem queueChannelRequest_global (c : Config) (s : State) (ch : Channel)
    (reply : Bool) (request : ChanReq) :
    (queueChannelRequest c s ch reply request).globalIn = s.globalIn := by
  unfold queueChannelRequest
  dsimp only
  repeat' (split <;> try rfl)

@[simp] private theorem receiveDh_global (c : Config) (s : State) (e : Int) :
    (receiveDh c s e).globalIn = s.globalIn := by
  unfold receiveDh
  repeat' (split <;> try dsimp only)
  all_goals simp

@[simp] private theorem receiveNewkeys_global (s : State) :
    (receiveNewkeys s).globalIn = s.globalIn := by
  unfold receiveNewkeys
  repeat' split
  all_goals simp

@[simp] private theorem receiveKexinit_global (c : Config) (s : State) (k : KexInit) (b : Bytes) :
    (receiveKexinit c s k b).globalIn = s.globalIn := by
  unfold receiveKexinit
  repeat' (split <;> try dsimp only)
  all_goals simp [beginExchange]

private theorem receive_global (c : Config) (s : State) (p : Received) :
    (SshSpec.receive c s p).globalIn = s.globalIn := by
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

private theorem authResult_global (c : Config) (s : State) (method : Bytes) (ok : Bool) :
    (authResult c s method ok).globalIn = s.globalIn := by
  unfold authResult
  split <;> dsimp only <;> split <;> rfl

private theorem authenticate_global (c : Config) (s : State) (u service : Bytes) (m : AuthMethod) :
    (authenticate c s u service m).globalIn = s.globalIn := by
  simp only [authenticate]
  repeat' split
  all_goals simp only [authResult_global, authReply]

private theorem receiveChannel_global (c : Config) (s : State) (ch : Channel) (m : Message) :
    (receiveChannel c s ch m).globalIn = s.globalIn := by
  unfold receiveChannel
  repeat' (split <;> try dsimp only)
  all_goals try simp
  all_goals simp only [receiveData, receiveClose, closeChannel, receiveRequestReply, applyRequest]
  all_goals repeat' (split <;> try dsimp only)
  all_goals simp

private theorem connectionMessage_global_bound (c : Config) (s : State) (m : Message)
    (within : s.globalIn.length ≤ c.globalLimit) :
    (connectionMessage c s m).globalIn.length ≤ c.globalLimit := by
  unfold connectionMessage
  split
  · exact queueGlobal_bound c s _ _ within
  all_goals try simp only [receiveGlobalReply, receiveOpen, receiveConfirmation, receiveOpenFailure]
  all_goals repeat' (split <;> try dsimp only)
  all_goals simpa only [disconnect_global, putChannel_global, receiveChannel_global] using within

private theorem process_global_bound (c : Config) (s : State)
    (within : s.globalIn.length ≤ c.globalLimit) :
    (process c s).globalIn.length ≤ c.globalLimit := by
  unfold process
  repeat' (split <;> try dsimp only)
  all_goals first
    | exact connectionMessage_global_bound c _ _ within
    | simpa only [disconnect_global, authenticate_global] using within

private theorem sentEffects_global (c : Config) (s : State) (m : Message) :
    (sentEffects c s m).globalIn = s.globalIn := by
  unfold sentEffects
  repeat' (split <;> try dsimp only)
  all_goals simp [stop]

private theorem answerGlobal_global_bound (c : Config) (s : State) (accepted : Bool) (allocated : UInt32)
    (within : s.globalIn.length ≤ c.globalLimit) :
    (answerGlobal c s accepted allocated).globalIn.length ≤ c.globalLimit := by
  simp only [answerGlobal, forwardResult]
  repeat' split
  all_goals try simp_all only [List.length_cons]
  all_goals omega

/-- The retained decision bound is invariant under every engine input,
including arbitrary finite receive and process prefixes without answers. -/
theorem step_global_bound (c : Config) (s t : State) (i : Input)
    (step : EngineStep c s i t) (within : s.globalIn.length ≤ c.globalLimit) :
    t.globalIn.length ≤ c.globalLimit := by
  cases step
  case transportLost => exact within
  all_goals try exact process_global_bound c _ within
  all_goals try exact answerGlobal_global_bound c _ _ _ within
  all_goals try simpa only [receive_global, disconnect_global] using within
  all_goals simp only [flushTransport, flushService, transmitted, tick,
    beginExchange, answerOpen, answerRequest,
    openLocal, localRequest, sendData, closeChannel, readData, reportExit,
    applyRequest, putChannel]
  all_goals repeat' (split <;> try dsimp only)
  all_goals simpa only [disconnect_global, sentEffects_global, emit] using within

theorem transition_global_bound (c : Config) (s t : State) (i : Input) (o : Observation)
    (step : Transition c s i o t) (within : s.globalIn.length ≤ c.globalLimit) :
    t.globalIn.length ≤ c.globalLimit := by
  cases step with
  | step _ _ _ h => exact step_global_bound c _ _ _ h within
  | silentFailure _ _ _ _ _ _ _ h =>
    have bound := step_global_bound c _ _ _ h within
    exact bound
  | refused => exact within
  | emptyTransport => exact within
  | emptyNotice => exact within

theorem reachable_global_bound (c : Config) (s : State)
    (reachable : Steps c (initial c) s) : s.globalIn.length ≤ c.globalLimit := by
  induction reachable with
  | refl => exact Nat.zero_le _
  | tail _ edge ih =>
    obtain ⟨i, o, step⟩ := edge
    exact transition_global_bound c _ _ i o step ih

#print axioms reachable_global_bound
#print axioms transition_global_bound
#print axioms step_global_bound
#print axioms legacy_global_unbounded
#print axioms queueGlobal_bound
#print axioms former_global_flood_rejected
#print axioms global_full_refuses_oldest

#print axioms legacy_unbounded
#print axioms identified_reachable
#print axioms admitted_flood_step
#print axioms full_not_enabled
#print axioms flood_prefix
#print axioms former_flood_rejected
#print axioms receive_inbox_bound
#print axioms process_resume

/-! DEBUG does not enter the inbox. Its application notices therefore need
admission of their own (RFC 4253 section 11.3). -/

/-- The receive rule with inbox admission only, before notice admission. -/
inductive InboxOnlyReceive (c : Config) : State → State → Prop where
  | receive (s p) (live : s.closed = false)
      (peer : s.peerIdentification.isSome = true)
      (ours : s.identificationSent = true)
      (room : s.inbox.length < c.inboxLimit) :
      InboxOnlyReceive c s (SshSpec.receive c s p)

def debugPacket : Received :=
  ⟨.debug true [] [], Ssh.encodeMsg (.debug true [] [])⟩

def debugFlood (c : Config) : Nat → State
  | 0 => identified c
  | n + 1 => SshSpec.receive c (debugFlood c n) debugPacket

theorem debugFlood_fields (c : Config) (n : Nat) :
    (debugFlood c n).closed = false ∧
    (debugFlood c n).peerIdentification = some c.identification ∧
    (debugFlood c n).identificationSent = true ∧
    (debugFlood c n).exchange = none ∧
    (debugFlood c n).inbox = [] ∧
    (debugFlood c n).notices.length = n := by
  induction n with
  | zero => simp [debugFlood, identified, initial]
  | succ n ih =>
    simpa [debugFlood, SshSpec.receive, debugPacket, ih.2.2.2.1] using ih

theorem debugFlood_inboxOnly (c : Config) (positive : 0 < c.inboxLimit) (n : Nat) :
    Relation.ReflTransGen (InboxOnlyReceive c) (identified c) (debugFlood c n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have h := debugFlood_fields c n
    exact ih.tail (.receive _ debugPacket h.1 (by simp [h.2.1]) h.2.2.1
      (by rw [h.2.2.2.2.1]; exact positive))

/-- With inbox admission only, every proposed notice bound is exceeded by a
finite run of DEBUG packets whose inbox stays empty: the application never
has to drain a single notice. -/
theorem debug_notices_unbounded (c : Config) (positive : 0 < c.inboxLimit) (bound : Nat) :
    ∃ s, Relation.ReflTransGen (InboxOnlyReceive c) (identified c) s ∧
      bound < s.notices.length ∧ s.inbox = [] := by
  refine ⟨debugFlood c (bound + 1), debugFlood_inboxOnly c positive _, ?_, ?_⟩
  · rw [(debugFlood_fields c _).2.2.2.2.2]
    omega
  · exact (debugFlood_fields c _).2.2.2.2.1

/-- Under notice admission, each DEBUG packet of the flood is admitted while
the notices have room. -/
theorem admitted_debug_step (c : Config) (valid : c.Valid) (n : Nat)
    (room : n < c.noticeLimit) :
    Transition c (debugFlood c n) (.receive debugPacket) .none (debugFlood c (n + 1)) := by
  have h := debugFlood_fields c n
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, positive, _⟩ := id valid
  exact .step _ _ _ valid (.receive _ debugPacket h.1 (by simp [h.2.1]) h.2.2.1
    ⟨by rw [h.2.2.2.2.1]; exact positive, by rw [h.2.2.2.2.2]; exact room⟩)

/-- All admitted prefixes of the DEBUG flood remain legal. -/
theorem debug_flood_prefix (c : Config) (valid : c.Valid) (n : Nat)
    (within : n ≤ c.noticeLimit) : Steps c (initial c) (debugFlood c n) := by
  induction n with
  | zero => exact identified_reachable c valid
  | succ n ih =>
    exact (ih (by omega)).tail ⟨_, _, admitted_debug_step c valid n (by omega)⟩

/-- Full notices do not consume or reject the next peer packet. -/
theorem notices_full_not_enabled (c : Config) (s : State)
    (full : c.noticeLimit ≤ s.notices.length) (p : Received) :
    ¬ ∃ o t, Transition c s (.receive p) o t := by
  rintro ⟨o, t, step⟩
  cases step with
  | step _ _ _ h => cases h; simp_all [receiveRoom]; omega
  | refused _ _ application _ => simp [applicationCommand] at application
  | silentFailure _ _ _ _ _ _ _ h _ _ _ _ =>
    cases h
    simp_all [receiveRoom]
    omega

/-- The flood stops at the configured notice limit, including the
silent-failure alternative. -/
theorem debug_flood_rejected (c : Config) :
    ¬ ∃ o t, Transition c (debugFlood c c.noticeLimit) (.receive debugPacket) o t :=
  notices_full_not_enabled c _ (by rw [(debugFlood_fields c _).2.2.2.2.2]) debugPacket

/-- Draining one notice makes the same packet admissible again; the
received sequence advances only on the admitted step. -/
theorem drain_resume (c : Config) (valid : c.Valid) :
    let s := debugFlood c c.noticeLimit
    let d := { s with notices := s.notices.tail }
    EngineStep c s .drainNotice d ∧
    EngineStep c d (.receive debugPacket) (SshSpec.receive c d debugPacket) ∧
    d.receiveSequence = s.receiveSequence := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, positiveInbox, positive, _⟩ := valid
  have h := debugFlood_fields c c.noticeLimit
  dsimp only
  obtain ⟨first, rest, split⟩ : ∃ first rest,
      (debugFlood c c.noticeLimit).notices = first :: rest := by
    cases e : (debugFlood c c.noticeLimit).notices with
    | nil => rw [e] at h; simp at h; omega
    | cons first rest => exact ⟨first, rest, rfl⟩
  refine ⟨?_, ?_, rfl⟩
  · rw [split]
    exact .drainNotice _ first rest split
  · apply EngineStep.receive
    · exact h.1
    · simp [h.2.1]
    · exact h.2.2.1
    · refine ⟨by simp only [h.2.2.2.2.1, List.length_nil]; exact positiveInbox, ?_⟩
      simp only [List.length_tail, h.2.2.2.2.2]
      omega

theorem receiveKexinit_notices (c : Config) (s : State) (k : KexInit) (payload : Bytes) :
    (receiveKexinit c s k payload).notices.length ≤ s.notices.length + 1 := by
  simp only [receiveKexinit, beginExchange, disconnect, stop, emit]
  repeat' split
  all_goals simp

theorem receiveDh_notices (c : Config) (s : State) (e : Int) :
    (receiveDh c s e).notices.length ≤ s.notices.length + 1 := by
  simp only [receiveDh, disconnect, stop, emit]
  repeat' split
  all_goals simp

theorem receiveNewkeys_notices (s : State) :
    (receiveNewkeys s).notices.length ≤ s.notices.length + 1 := by
  simp only [receiveNewkeys, finishExchange, disconnect, stop, emit]
  repeat' split
  all_goals simp

/-- One admitted packet adds at most one notice: an admitted receive never
takes the notices past the configured limit. -/
theorem receive_notice_bound (c : Config) (s : State) (p : Received)
    (room : receiveRoom c s) :
    (SshSpec.receive c s p).notices.length ≤ c.noticeLimit := by
  rcases p with ⟨m, payload⟩
  have bound : s.notices.length + 1 ≤ c.noticeLimit := by
    unfold receiveRoom at room
    omega
  unfold SshSpec.receive
  generalize advancedEq : ({ s with receiveSequence := s.receiveSequence + 1 } : State) = advanced
  dsimp only
  have keep : advanced.notices = s.notices := by rw [← advancedEq]
  have bound' : advanced.notices.length + 1 ≤ c.noticeLimit := by rw [keep]; exact bound
  split
  · split
    · change advanced.notices.length ≤ c.noticeLimit
      omega
    · cases m
      case kexinit k =>
        exact (receiveKexinit_notices _ _ k _).trans (by omega)
      case kexdhInit e =>
        exact (receiveDh_notices _ _ e).trans (by omega)
      case newkeys =>
        exact (receiveNewkeys_notices _).trans (by omega)
      all_goals simp only [stop, List.length_append, List.length_cons, List.length_nil]
      all_goals repeat' split
      all_goals try dsimp only
      all_goals try simp only [List.length_append, List.length_cons, List.length_nil]
      all_goals omega
  · cases m
    case kexinit k =>
      exact (receiveKexinit_notices _ _ k _).trans (by omega)
    case kexdhInit e =>
      exact (receiveDh_notices _ _ e).trans (by omega)
    case newkeys =>
      exact (receiveNewkeys_notices _).trans (by omega)
    all_goals simp only [stop, List.length_append, List.length_cons, List.length_nil]
    all_goals repeat' split
    all_goals try dsimp only
    all_goals try simp only [List.length_append, List.length_cons, List.length_nil]
    all_goals omega

#print axioms debug_notices_unbounded
#print axioms debug_flood_prefix
#print axioms notices_full_not_enabled
#print axioms debug_flood_rejected
#print axioms drain_resume
#print axioms receive_notice_bound

end SshSpec.Capacity
