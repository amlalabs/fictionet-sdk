import SshMemory.Grow
import SshMemory.Reachable
import SshSatisfiable.RequestCapacity

/-! Transport send admission. Key exchange retains its separately proved
three slots; processing and local generic sends reserve ordinary space. -/

namespace SshSpec.Memory

open Ssh SshSpec

def TransportBounded (c : Config) (s : State) : Prop :=
  s.transportReady.countP nonKex ≤ c.transportLimit

theorem begin_nonKex (c : Config) (s : State) :
    (beginExchange c s).transportReady.countP nonKex = s.transportReady.countP nonKex := by
  simp [beginExchange, List.countP_append, nonKex, isKex, isKexinit]

theorem dh_nonKex (c : Config) (s : State) (e : Int) :
    (receiveDh c s e).transportReady.countP nonKex ≤ s.transportReady.countP nonKex := by
  unfold receiveDh
  repeat' first
    | (simp; done)
    | (simp [List.countP_append, nonKex, isKex, isReply, isNewkeys]; done)
    | split
    | dsimp only

theorem kexinit_nonKex (c : Config) (s : State) (k : KexInit) (payload : Bytes) :
    (receiveKexinit c s k payload).transportReady.countP nonKex ≤ s.transportReady.countP nonKex := by
  have base : (if s.exchange.isNone then beginExchange c s else s).transportReady.countP nonKex =
      s.transportReady.countP nonKex := by
    split
    · exact begin_nonKex c s
    · rfl
  unfold receiveKexinit
  dsimp only
  generalize (if s.exchange.isNone then beginExchange c s else s) = u at base ⊢
  repeat' first
    | (simp; done)
    | (apply Nat.le_of_eq; simpa using base)
    | split

theorem newkeys_nonKex (s : State) :
    (receiveNewkeys s).transportReady.countP nonKex ≤ s.transportReady.countP nonKex := by
  unfold receiveNewkeys
  repeat' split
  all_goals simp

section
attribute [local irreducible] SshSpec.receiveKexinit SshSpec.receiveDh SshSpec.receiveNewkeys
  SshSpec.stop

theorem receiveMessage_nonKex (c : Config) (s : State) (p : Received) (seq : UInt32)
    (e : ExtInfo) :
    (receiveMessage c s p seq e).transportReady.countP nonKex ≤ s.transportReady.countP nonKex := by
  rcases p with ⟨m, payload⟩
  cases m <;> simp only [receiveMessage]
  all_goals first
    | exact Nat.le_refl _
    | (rw [stop_transportReady]; exact Nat.zero_le _)
    | exact kexinit_nonKex c _ _ _
    | exact dh_nonKex c _ _
    | exact newkeys_nonKex _
    | (split <;> exact Nat.le_refl _)

/-- RFC 4253 section 9, RFC 4344 section 3.1: a rekey on receipt adds only its KEXINIT, an
exchange packet. -/
theorem receive_nonKex (c : Config) (s : State) (p : Received) :
    (SshSpec.receive c s p).transportReady.countP nonKex ≤ s.transportReady.countP nonKex := by
  have packet : (receivePacket c s p).transportReady.countP nonKex ≤
      s.transportReady.countP nonKex := by
    apply receivePacket_cases c s p
      (fun t => t.transportReady.countP nonKex ≤ s.transportReady.countP nonKex)
    · simp only [disconnect_transportReady]; exact Nat.zero_le _
    · intro _ _ _; exact Nat.le_refl _
    · exact receiveMessage_nonKex _ _ _ _ _
  rw [SshSpec.receive]
  unfold rekeyOnReceipt
  split
  · rw [begin_nonKex]; exact packet
  · exact packet

end

theorem sent_nonKex (c : Config) (s : State) (m : Message) :
    (sentEffects c s m).transportReady.countP nonKex ≤ s.transportReady.countP nonKex := by
  cases m <;> simp only [sentEffects]
  all_goals repeat' first
    | exact Nat.le_refl _
    | exact dh_nonKex c _ _
    | (simp only [disconnect_transportReady, stop_transportReady, finishExchange_transportReady,
        putChannel_transportReady]; first | exact Nat.zero_le _ | exact Nat.le_refl _)
    | split

theorem tick_nonKex (c : Config) (s : State) (elapsed : Nat) :
    (tick c s elapsed).transportReady.countP nonKex ≤ s.transportReady.countP nonKex := by
  unfold tick
  dsimp only
  split
  · simp
  · split
    · exact Nat.le_of_eq (begin_nonKex c _)
    · exact Nat.le_refl _

theorem transmitted_nonKex (c : Config) (s : State) (epoch bytes : Nat) :
    (transmitted c s epoch bytes).transportReady.countP nonKex ≤ s.transportReady.countP nonKex := by
  unfold transmitted
  dsimp only
  split <;> split
  all_goals first
    | exact Nat.le_of_eq (begin_nonKex c _)
    | exact Nat.le_refl _

theorem forward_transport (c : Config) (s : State) (q : PendingGlobal) (accepted : Bool)
    (allocated : UInt32) : (forwardResult c s q accepted allocated).1.transportReady =
      s.transportReady := by
  unfold forwardResult
  repeat' (split <;> try dsimp only)

theorem answerGlobal_transport (c : Config) (s : State) (accepted : Bool) (allocated : UInt32) :
    (answerGlobal c s accepted allocated).transportReady = s.transportReady := by
  unfold answerGlobal
  split
  · rfl
  · exact forward_transport c _ _ _ _

theorem answerRequest_transport (c : Config) (s : State) (ch : Channel) (accepted : Bool) :
    (answerRequest c s ch accepted).transportReady = s.transportReady := by
  unfold answerRequest
  split
  · rfl
  · dsimp only
    split
    · unfold applyRequest
      split <;> rfl
    · rfl

theorem step_transport_bound {c : Config} {s t : State} {i : Input}
    (step : EngineStep c s i t) (bounded : TransportBounded c s)
    (requests : Capacity.Requests.Bounded c s) : TransportBounded c t := by
  unfold TransportBounded at bounded ⊢
  cases step
  case receive => exact (receive_nonKex c s _).trans bounded
  case process room _ _ _ _ =>
    have grow := (grow_process c s requests).transport
    have count := List.countP_le_length (p := nonKex) (l := s.transportReady)
    unfold transportRoom at room
    omega
  case sendGeneric m _ _ room _ _ _ =>
    have count := List.countP_le_length (p := nonKex) (l := s.transportReady ++ [m])
    simp only [List.length_append, List.length_cons, List.length_nil] at count
    unfold transportRoom at room
    exact count.trans (by omega)
  case rekey => rw [begin_nonKex]; exact bounded
  case flushTransport m tail _ _ _ _ head _ _ _ _ =>
    simp only [flushTransport, head]
    have next := sent_nonKex c (emit { s with transportReady := tail } m) m
    apply next.trans
    have count : tail.countP nonKex ≤ s.transportReady.countP nonKex := by
      rw [head, List.countP_cons]
      omega
    exact count.trans bounded
  case flushService m tail _ _ _ _ head _ _ _ _ =>
    simp only [flushService, head]
    exact (sent_nonKex c _ m).trans bounded
  case tick => exact (tick_nonKex c s _).trans bounded
  case transmitted => exact (transmitted_nonKex c s _ _).trans bounded
  case answerGlobal => rw [answerGlobal_transport]; exact bounded
  case answerRequest => rw [answerRequest_transport]; exact bounded
  case answerOpen =>
    unfold answerOpen
    split
    · exact bounded
    · dsimp only
      split <;> exact bounded
  case openLocal => unfold openLocal; split <;> exact bounded
  case channelRequest => unfold localRequest; dsimp only; split <;> exact bounded
  case read => unfold readData; split <;> exact bounded
  all_goals first
    | exact bounded
    | (rw [disconnect_transportReady]; exact Nat.zero_le _)
    | exact Nat.zero_le _

theorem transition_transport_bound {c : Config} {s t : State} {i : Input} {o : Observation}
    (step : Transition c s i o t) (bounded : TransportBounded c s)
    (requests : Capacity.Requests.Bounded c s) : TransportBounded c t := by
  cases step with
  | step _ _ _ hs => exact step_transport_bound hs bounded requests
  | refused => exact bounded
  | emptyTransport => exact bounded
  | emptyNotice => exact bounded
  | silentFailure _ _ _ _ _ _ _ hs =>
    simpa only [TransportBounded] using step_transport_bound hs bounded requests

theorem reachable_transport_bound {c : Config} {s : State}
    (reachable : Capacity.Steps c (initial c) s) : TransportBounded c s := by
  induction reachable with
  | refl => exact Nat.zero_le _
  | tail before edge ih =>
    obtain ⟨i, o, step⟩ := edge
    exact transition_transport_bound step ih (Capacity.Requests.reachable_bound c _ before)

theorem count_partition (messages : List Message) :
    messages.length = messages.countP isKex + messages.countP nonKex := by
  induction messages with
  | nil => rfl
  | cons m ms ih =>
    cases h : isKex m <;> simp only [List.length_cons, List.countP_cons, nonKex, h,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- Every finite execution retains at most the configured ordinary send
queue and the three entries reserved for an exchange. This bounds queue
entries, not the bytes in their fields or other engine queues. -/
theorem reachable_transport_length {c : Config} {s : State}
    (reachable : Capacity.Steps c (initial c) s) :
    s.transportReady.length ≤ c.transportLimit + 3 := by
  have ordinary := reachable_transport_bound reachable
  have exchange := reachable_kex_bound reachable
  unfold TransportBounded at ordinary
  rw [count_partition]
  omega

#print axioms reachable_transport_bound
#print axioms reachable_transport_length

end SshSpec.Memory

namespace SshSpec.Capacity.Transport

open Ssh SshSpec

def replyFlood (c : Config) : Nat → State
  | 0 => identified c
  | n + 1 => process c (SshSpec.receive c (replyFlood c n) unknown)

structure FloodFields (c : Config) (s : State) (n : Nat) : Prop where
  live : s.closed = false
  peer : s.peerIdentification = some c.identification
  ours : s.identificationSent = true
  idle : s.exchange = none
  auth : s.auth.accepted = false
  busy : s.auth.busy = false
  inbox : s.inbox = []
  notices : s.notices = []
  ready : s.ready = []
  length : s.transportReady.length = n
  quiet : s.strict = .off
  unkeyed : s.sendMaterial = none
  place : s.extInfo = .notOffered

theorem flood_fields (c : Config) (n : Nat) : FloodFields c (replyFlood c n) n := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨live, peer, ours, idle, auth, busy, inbox, notices, ready, length, quiet, unkeyed,
      place⟩ := ih
    constructor <;> simp [replyFlood, SshSpec.receive, process, unknown, idle,
      auth, inbox, Message.number, Ssh.msgNum, Ssh.encodeMsg, live, peer, ours,
      busy, notices, ready, length, quiet, unkeyed, place, rekeyOnReceipt, rekeyDue, receivePacket,
      strictRefuses, receiveMessage, extInfoAfter, placeOf]

/-- The old processing rule, paired with the current bounded receive rule.
Thus bounding only the inbox does not fix this execution. -/
inductive LegacyRound (c : Config) : State → State → Prop where
  | round (s) (receive : EngineStep c s (.receive unknown) (SshSpec.receive c s unknown))
      (live : (SshSpec.receive c s unknown).closed = false)
      (enabled : processEnabled (SshSpec.receive c s unknown) = true) :
      LegacyRound c s (process c (SshSpec.receive c s unknown))

theorem receive_enabled (c : Config) (valid : c.Valid) (n : Nat) :
    EngineStep c (replyFlood c n) (.receive unknown) (SshSpec.receive c (replyFlood c n) unknown) := by
  have h := flood_fields c n
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, inbox, notices, _⟩ := valid
  exact .receive _ _ h.live (by simp [h.peer]) h.ours
    ⟨by simpa [h.inbox] using inbox, by simpa [h.notices] using notices⟩

theorem pending_live (c : Config) (n : Nat) :
    (SshSpec.receive c (replyFlood c n) unknown).closed = false := by
  have h := flood_fields c n
  simp [SshSpec.receive, rekeyOnReceipt, rekeyDue, receivePacket, strictRefuses,
    receiveMessage, extInfoAfter, placeOf, unknown, h.idle, h.quiet, h.unkeyed, h.place, h.live]

theorem pending_enabled (c : Config) (n : Nat) :
    processEnabled (SshSpec.receive c (replyFlood c n) unknown) = true := by
  have h := flood_fields c n
  simp [SshSpec.receive, rekeyOnReceipt, rekeyDue, receivePacket, strictRefuses,
    receiveMessage, extInfoAfter, placeOf, unknown, h.idle, h.quiet, h.unkeyed, h.place, h.inbox, h.busy, processEnabled]

theorem pending_length (c : Config) (n : Nat) :
    (SshSpec.receive c (replyFlood c n) unknown).transportReady.length = n := by
  have h := flood_fields c n
  simp [SshSpec.receive, rekeyOnReceipt, rekeyDue, receivePacket, strictRefuses,
    receiveMessage, extInfoAfter, placeOf, unknown, h.idle, h.quiet, h.unkeyed, h.place, h.length]

theorem legacy_flood (c : Config) (valid : c.Valid) (n : Nat) :
    Relation.ReflTransGen (LegacyRound c) (identified c) (replyFlood c n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    exact ih.tail (.round _ (receive_enabled c valid n) (pending_live c n) (pending_enabled c n))

/-- Processing every received message still allowed an arbitrarily long
finite prefix of queued UNIMPLEMENTED replies. No fairness premise bounds it. -/
theorem legacy_unbounded (c : Config) (valid : c.Valid) (bound : Nat) :
    ∃ s, Relation.ReflTransGen (LegacyRound c) (identified c) s ∧
      bound < s.transportReady.length :=
  ⟨replyFlood c (bound + 1), legacy_flood c valid _, by rw [(flood_fields c _).length]; omega⟩

theorem admitted_prefix (c : Config) (valid : c.Valid) (n : Nat)
    (within : n ≤ c.transportLimit) : Steps c (initial c) (replyFlood c n) := by
  induction n with
  | zero => exact identified_reachable c valid
  | succ n ih =>
    have before := ih (by omega)
    have received := before.tail ⟨_, _, Transition.step _ _ _ valid (receive_enabled c valid n)⟩
    have h := flood_fields c n
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, notices, _, _, batch, _⟩ := id valid
    exact received.tail ⟨_, _, Transition.step _ _ _ valid (.process _ (pending_live c n)
      (pending_enabled c n) (by unfold transportRoom; rw [pending_length]; omega)
      (by simpa [readyBatchRoom, SshSpec.receive, rekeyOnReceipt, rekeyDue, receivePacket, strictRefuses,
    receiveMessage, extInfoAfter, placeOf, unknown, h.idle, h.quiet, h.unkeyed, h.place, h.ready] using batch)
      (by simpa [noticeRoom, SshSpec.receive, rekeyOnReceipt, rekeyDue, receivePacket, strictRefuses,
    receiveMessage, extInfoAfter, placeOf, unknown, h.idle, h.quiet, h.unkeyed, h.place, h.notices] using notices)
      (by simp [bufferFull, SshSpec.receive, rekeyOnReceipt, rekeyDue, receivePacket, strictRefuses,
    receiveMessage, extInfoAfter, placeOf, unknown, h.idle, h.quiet, h.unkeyed, h.place, h.inbox])
      (by simp [requestFull, SshSpec.receive, rekeyOnReceipt, rekeyDue, receivePacket, strictRefuses,
    receiveMessage, extInfoAfter, placeOf, unknown, h.idle, h.quiet, h.unkeyed, h.place, h.inbox]))⟩

theorem pending_message (c : Config) (n : Nat) :
    (SshSpec.receive c (replyFlood c n) unknown).inbox =
      [⟨unknown, (replyFlood c n).receiveSequence, mayReceiveService (replyFlood c n), .other⟩] := by
  have h := flood_fields c n
  simp [SshSpec.receive, rekeyOnReceipt, rekeyDue, receivePacket, strictRefuses,
    receiveMessage, extInfoAfter, placeOf, unknown, h.idle, h.quiet, h.unkeyed, h.place, h.inbox, mayReceiveService]

/-- At capacity the next unknown message stays pending. The excess-data
error alternative cannot consume it, and process is not a refused API call. -/
theorem full_not_enabled (c : Config) :
    ¬ ∃ o t, Transition c (SshSpec.receive c (replyFlood c c.transportLimit) unknown) .process o t := by
  have noStep : ¬ ∃ t, EngineStep c
      (SshSpec.receive c (replyFlood c c.transportLimit) unknown) .process t := by
    rintro ⟨t, step⟩
    cases step with
    | process _ _ room _ _ =>
      unfold transportRoom at room
      rw [pending_length] at room
      omega
    | excessError p _ _ _ kind _ _ head _ _ _ message _ =>
      rw [pending_message] at head
      cases head
      cases kind <;> cases message
  rintro ⟨o, t, step⟩
  cases step with
  | step _ _ _ hs => exact noStep ⟨_, hs⟩
  | refused _ _ application _ => simp [applicationCommand] at application
  | silentFailure _ _ _ _ _ _ _ hs => exact noStep ⟨_, hs⟩

#print axioms legacy_unbounded
#print axioms admitted_prefix
#print axioms full_not_enabled

end SshSpec.Capacity.Transport
