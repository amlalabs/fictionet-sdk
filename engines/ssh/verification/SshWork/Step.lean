import SshWork.Reach

/-! # Check 5 over the whole engine relation

`counted c s i` lists, for one input, the counted computations the engine
can take from `s`: the counted transition of every `EngineStep` alternative
for that input, with its work. For an application command it also lists the
refusal, which evaluates the command's admission checks (its channel lookup,
number allocation, opening search, queue scans) and leaves the state. A
drain also lists the empty drain.

`step_counted`: every `EngineStep` result is the value of a listed
computation. `counted_bound`: on every reachable state every listed
computation's work is within `eventBound`. `step_work`: every `Transition`
from a state reachable from `initial` is a listed computation (a silent
failure omits only the farewell packet, one more operation), within
`eventBound c s i`.

`eventBound` is in configuration and the input:
* the configured limits `channelLimit`, `readyLimit`, `transportLimit`,
  `requestLimit` (`Reach`);
* for a received KEXINIT, the bytes of its eight algorithm name-lists times
  the width of our own offer (`receiveBound`, `negotiateBound`);
* for processing, the oldest inbox message, which a receive admitted: an
  authentication request costs its own bytes, the configured plans of the
  user and service it names (`planNames`), the configured public-key
  algorithms and the requested account's stored keys and password
  (`accountWidth`); a connection message costs the tables above and the pty
  modes it carries;
* for a local command, its own input bytes.

Named terms that configuration does not bound, and why: the remote
forwards (`remoteBytes`) exist only from our own global requests; the
local listeners (`localBytes`) only from the application accepting a
forwarding request (RFC 4254 section 7.1, where the listener service and
`Config.authorizeForward` decide); account storage is the application's;
the pty modes the codec decodes from a request (`modesCount`) are the
codec's output for that request's mode string. -/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace SshSpec.Counted

open Ssh SshSpec SshSpec.Channels SshSpec.Memory

/-! ## Admission checks of refused commands -/

/-- The admission walks of an application command: its channel lookup, its
number allocation and permission, its opening search or its queue scan;
every other check is a constant. -/
def refusalWork (c : Config) (s : State) : Input → Nat
  | .preamble text => 3 * text.length + 12
  | .banner .. => 2 * s.ready.length + 21
  | .globalRequest .. => s.ready.length + s.transportReady.length + 12
  | .answerOpen .. => 2 * s.openings.length + 5
  | .openLocal kind => (allocateW s).2 + (outgoingOpenAllowedW c s kind).2 + 10
  | .answerRequest id _ | .channelRequest id .. | .sendData id .. | .endOutput id |
    .closeChannel id | .grantWindow id _ | .read id _ | .programExit id _ =>
      (channelW s id).2 + 4
  | _ => 4

/-- The refusal alternative of an application command. -/
def refusal (c : Config) (s : State) (i : Input) : List (State × Nat) :=
  if applicationCommand i then [(s, refusalWork c s i)] else []

/-- The channel a command names, and a computation on it. -/
def onChannel (s : State) (id : UInt32) (f : Channel → State × Nat) : List (State × Nat) :=
  match channel s id with
  | some ch => [f ch]
  | none => []

/-- RFC 4254 section 5.2 (owner decision 7): sending the `splitCut` prefix of the oldest
data message and keeping the rest at the head (two cuts and one stamp). -/
def splitW (c : Config) (s : State) (peer : UInt32) (kind : Option UInt32) (bytes : Bytes)
    (tail : List Message) : State × Nat :=
  (emit { s with ready := dataMsg peer kind (bytes.drop (splitCut c s.sendMaterial)) :: tail }
    (dataMsg peer kind (bytes.take (splitCut c s.sendMaterial))), 8)

/-- The split of the oldest data message, if it is data. -/
def splits (c : Config) (s : State) : List (State × Nat) :=
  match s.ready with
  | .channelData peer bytes :: tail => [splitW c s peer none bytes tail]
  | .channelExtendedData peer code bytes :: tail => [splitW c s peer (some code) bytes tail]
  | _ => []

/-- The results of the channel commands that are one record update. -/
def endOutputState (s : State) (ch : Channel) : State :=
  { putChannel s { ch with sentEof := true } with ready := s.ready ++ [.channelEof ch.peer] }

def grantState (s : State) (ch : Channel) (bytes : UInt32) : State :=
  { putChannel s { ch with receiveWindow := ch.receiveWindow + bytes.toNat } with
    ready := s.ready ++ [.channelWindowAdjust ch.peer bytes] }

def eofState (s : State) (ch : Channel) : State :=
  { putChannel s { ch with eofDelivered := true } with notices := s.notices ++ [.eof ch.localId] }

def retireState (s : State) (ch : Channel) : State :=
  { s with
    channels := Admission.eraseKey Channel.localId ch.localId s.channels
    requestsIn := Admission.clearAt [] s.requestsIn ch.localId
    requestsOut := Admission.clearAt [] s.requestsOut ch.localId
    notices := s.notices ++ [.closed ch.localId] }

/-- The counted computations of the engine's own alternatives for one input. -/
def mainCounted (c : Config) (s : State) : Input → List (State × Nat)
  | .identify =>
      [({ s with identificationSent := true, output := s.output ++ [.identification c.identification] }, 3)]
  | .preamble text => [({ s with output := s.output ++ [.preamble text] }, 3 * text.length + 12)]
  | .peerIdentification v => [({ s with peerIdentification := some v }, 8)]
  | .invalidIdentification => [disconnectW s 8]
  | .receive p => [receiveW c s p]
  | .transportError r => [disconnectW s r]
  | .transportLost =>
      [(stop { s with output := [], unaccounted := none } Ssh.SSH_DISCONNECT_CONNECTION_LOST, 8),
        ({ s with output := [.close], unaccounted := none }, 3)]
  | .process =>
      [processW c s, (disconnect { s with inbox := s.inbox.tail } 2, 2 * s.channels.length + 12)]
  | .rekey => [beginExchangeW c s]
  | .flushTransport =>
      flushTransportW c s :: (disconnect s 3, 12) :: match s.transportReady with
        | m :: _ => [(disconnect s (if 20 ≤ m.number && m.number ≤ 49 then 3 else 2), 12)]
        | [] => []
  | .flushService =>
      flushServiceW c s :: (disconnect s 2, 12) :: (disconnect s 3, 12) :: splits c s
  | .transmitted epoch bytes => [transmittedW c s epoch bytes]
  | .tick elapsed => [tickW c s elapsed]
  | .banner text language =>
      [({ s with ready := s.ready ++ [.userauthBanner text language] }, 2 * s.ready.length + 21)]
  | .sendGeneric m => [({ s with transportReady := s.transportReady ++ [m] }, 10)]
  | .answerOpen id accepted reason =>
      (s.openings.filter (fun o => o.localId == id)).map (fun o => answerOpenW c s o accepted reason)
  | .answerGlobal accepted allocated => [answerGlobalW c s accepted allocated]
  | .answerRequest id accepted => onChannel s id (fun ch => answerRequestW c s ch accepted)
  | .openLocal kind =>
      match allocate s with
      | some id => [(openLocal c s id kind,
          (openLocalW c s id kind).2 + (outgoingOpenAllowedW c s kind).2 + 10)]
      | none => []
  | .globalRequest reply request =>
      [({ s with ready := s.ready ++ [.globalRequest reply request] },
        s.ready.length + s.transportReady.length + 12)]
  | .channelRequest id reply request => onChannel s id (fun ch => localRequestW c s ch reply request)
  | .sendData id kind bytes => onChannel s id (fun ch => channelCommandW s id (sendData s ch kind bytes))
  | .endOutput id => onChannel s id (fun ch => channelCommandW s id (endOutputState s ch))
  | .closeChannel id => onChannel s id (fun ch => closeCommandW s ch)
  | .grantWindow id bytes => onChannel s id (fun ch => channelCommandW s id (grantState s ch bytes))
  | .read id n => onChannel s id (fun ch => channelCommandW s id (readData s ch n))
  | .deliverEof id => onChannel s id (fun ch => channelCommandW s id (eofState s ch))
  | .programExit id r => onChannel s id (fun ch => channelCommandW s id (reportExit s ch r))
  | .closeAfterExit id => onChannel s id (fun ch => closeCommandW s ch)
  | .retire id => onChannel s id (fun ch => channelCommandW s id (retireState s ch))
  | .disconnect r => [disconnectW s r]
  | .drainTransport => [({ s with output := s.output.tail }, 2), (s, 1)]
  | .drainNotice => [({ s with notices := s.notices.tail }, 2), (s, 1)]

/-- The counted computations of one input: its refusal, if it is an
application command, and the engine's alternatives. -/
def counted (c : Config) (s : State) (i : Input) : List (State × Nat) :=
  refusal c s i ++ mainCounted c s i

/-! ## Every engine step is counted -/

theorem main_mem {c : Config} {s : State} {i : Input} {p : State × Nat}
    (h : p ∈ mainCounted c s i) : p ∈ counted c s i :=
  List.mem_append_right _ h

theorem onChannel_mem {s : State} {ch : Channel} (known : channel s ch.localId = some ch)
    (f : Channel → State × Nat) : f ch ∈ onChannel s ch.localId f := by
  simp [onChannel, known]

/-- Every `EngineStep` result is the value of a counted computation of its
input. -/
theorem step_counted {c : Config} {s t : State} {i : Input} (step : EngineStep c s i t) :
    ∃ p ∈ counted c s i, p.1 = t := by
  cases step
  case identify => exact ⟨_, main_mem (List.mem_singleton_self _), rfl⟩
  case preamble => exact ⟨_, main_mem (List.mem_singleton_self _), rfl⟩
  case peerIdentification => exact ⟨_, main_mem (List.mem_singleton_self _), rfl⟩
  case invalidIdentification => exact ⟨_, main_mem (List.mem_singleton_self _), rfl⟩
  case receive p _ _ _ _ =>
    exact ⟨_, main_mem (List.mem_singleton_self _), receiveW_value c s p⟩
  case transportError => exact ⟨_, main_mem (List.mem_singleton_self _), rfl⟩
  case transportLost => exact ⟨_, main_mem (List.mem_cons_self ..), rfl⟩
  case transportLostClosed =>
    exact ⟨_, main_mem (List.mem_cons_of_mem _ (List.mem_singleton_self _)), rfl⟩
  case process => exact ⟨_, main_mem (List.mem_cons_self ..), rfl⟩
  case excessError p tail ch bytes kind _ _ head _ _ _ _ _ =>
    exact ⟨_, main_mem (List.mem_cons_of_mem _ (List.mem_singleton_self _)), by simp [head]⟩
  case rekey => exact ⟨_, main_mem (List.mem_singleton_self _), rfl⟩
  case flushTransport => exact ⟨_, main_mem (List.mem_cons_self ..), rfl⟩
  case transportOutputFailure m tail _ _ head _ =>
    refine ⟨(disconnect s (if 20 ≤ m.number && m.number ≤ 49 then 3 else 2), 12), main_mem ?_, rfl⟩
    simp [mainCounted, head]
  case transportKeysSpent =>
    exact ⟨_, main_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..)), rfl⟩
  case flushService => exact ⟨_, main_mem (List.mem_cons_self ..), rfl⟩
  case outputFailure =>
    exact ⟨_, main_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..)), rfl⟩
  case serviceKeysSpent =>
    exact ⟨_, main_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
      rfl⟩
  case splitData peer bytes tail kind _ _ _ _ head _ _ _ _ _ _ =>
    refine ⟨splitW c s peer kind bytes tail, main_mem ?_, rfl⟩
    cases kind <;> simp [mainCounted, splits, head, dataMsg]
  case transmitted => exact ⟨_, main_mem (List.mem_singleton_self _), rfl⟩
  case tick => exact ⟨_, main_mem (List.mem_singleton_self _), rfl⟩
  case banner => exact ⟨_, main_mem (List.mem_singleton_self _), rfl⟩
  case sendGeneric => exact ⟨_, main_mem (List.mem_singleton_self _), rfl⟩
  case answerOpen o accepted reason _ _ pending _ _ =>
    refine ⟨answerOpenW c s o accepted reason, main_mem ?_, rfl⟩
    simp only [mainCounted, List.mem_map, List.mem_filter]
    exact ⟨o, ⟨pending, by simp⟩, rfl⟩
  case answerGlobal => exact ⟨_, main_mem (List.mem_singleton_self _), rfl⟩
  case answerRequest ch accepted _ _ _ known _ _ =>
    exact ⟨answerRequestW c s ch accepted,
      main_mem (onChannel_mem known (fun ch => answerRequestW c s ch accepted)), rfl⟩
  case openLocal kind id _ _ _ _ number _ _ _ _ =>
    refine ⟨(openLocal c s id kind,
      (openLocalW c s id kind).2 + (outgoingOpenAllowedW c s kind).2 + 10), main_mem ?_, rfl⟩
    simp [mainCounted, number]
  case globalRequest => exact ⟨_, main_mem (List.mem_singleton_self _), rfl⟩
  case channelRequest ch reply request _ _ _ known _ _ _ _ _ _ =>
    exact ⟨localRequestW c s ch reply request,
      main_mem (onChannel_mem known (fun ch => localRequestW c s ch reply request)), rfl⟩
  case sendData ch kind bytes _ _ known _ _ _ _ _ _ =>
    exact ⟨channelCommandW s ch.localId (sendData s ch kind bytes), main_mem (onChannel_mem known
      (fun x => channelCommandW s ch.localId (sendData s x kind bytes))), rfl⟩
  case endOutput ch _ _ known _ =>
    exact ⟨channelCommandW s ch.localId (endOutputState s ch), main_mem (onChannel_mem known
      (fun x => channelCommandW s ch.localId (endOutputState s x))), rfl⟩
  case closeChannel ch _ _ known _ =>
    exact ⟨closeCommandW s ch, main_mem (onChannel_mem known (fun ch => closeCommandW s ch)), rfl⟩
  case grantWindow ch bytes _ _ known _ _ =>
    exact ⟨channelCommandW s ch.localId (grantState s ch bytes), main_mem (onChannel_mem known
      (fun x => channelCommandW s ch.localId (grantState s x bytes))), rfl⟩
  case read ch n kind bytes tail _ known _ _ =>
    exact ⟨channelCommandW s ch.localId (readData s ch n), main_mem (onChannel_mem known
      (fun x => channelCommandW s ch.localId (readData s x n))), rfl⟩
  case deliverEof ch _ known _ _ _ =>
    exact ⟨channelCommandW s ch.localId (eofState s ch), main_mem (onChannel_mem known
      (fun x => channelCommandW s ch.localId (eofState s x))), rfl⟩
  case programExit ch r _ _ known _ _ _ _ _ _ =>
    exact ⟨channelCommandW s ch.localId (reportExit s ch r), main_mem (onChannel_mem known
      (fun x => channelCommandW s ch.localId (reportExit s x r))), rfl⟩
  case closeAfterExit ch _ _ known _ _ =>
    exact ⟨closeCommandW s ch, main_mem (onChannel_mem known (fun ch => closeCommandW s ch)), rfl⟩
  case retire ch _ known _ _ _ =>
    exact ⟨channelCommandW s ch.localId (retireState s ch), main_mem (onChannel_mem known
      (fun x => channelCommandW s ch.localId (retireState s x))), rfl⟩
  case disconnect => exact ⟨_, main_mem (List.mem_singleton_self _), rfl⟩
  case drainTransport out tail head =>
    exact ⟨_, main_mem (List.mem_cons_self ..), by simp [head]⟩
  case drainNotice out tail head =>
    exact ⟨_, main_mem (List.mem_cons_self ..), by simp [head]⟩

#print axioms step_counted

/-! ## The bound of each input, in configuration -/

/-- Channel-table walks at the configured table size: an allocation and
twelve walks. -/
def tableBound (c : Config) : Nat :=
  (2 * c.channelLimit + 5) * (c.channelLimit + 2) + 12 * c.channelLimit

def connectionConfigBound (c : Config) (s : State) (m : Message) : Nat :=
  tableBound c + c.readyLimit + 3 * c.requestLimit + 2 * messageModes c m +
    2 * ((m.recipient.map (replyModes c s)).getD 0) + 2 * remoteBytes s +
    4 * s.remoteForwards.length + 120

/-- An authentication request with at most as many completed methods as
the plans of its user and service have entries. -/
def authenticateConfigBound (c : Config) (s : State) (user service : Bytes) (m : AuthMethod) : Nat :=
  user.length + service.length + (methodBytes m + 2) * c.authAlgorithms.length +
    (methodBytes m + 4) * accountWidth (s.accounts (c.normalizeUser user)) +
    (2 * planNames c user service + 4) * planNames c user service +
    10 * planWork (planNames c user service) (planNames c user service) (methodBytes m + 9) + 46

/-- Processing the oldest inbox message, or the excess-window error
alternative (RFC 4254 section 5.2). -/
def processConfigBound (c : Config) (s : State) : Nat :=
  match s.inbox with
  | [] => 2 * c.channelLimit + 13
  | p :: _ => 2 * c.channelLimit + 153 + match p.packet.message with
    | .userauthRequest user service method => authenticateConfigBound c s user service method
    | m => connectionConfigBound c s m

/-- The work bound of one input on a reachable state. -/
def eventBound (c : Config) (s : State) : Input → Nat
  | .preamble text => 3 * text.length + 12
  | .receive p => receiveBound c s p.message
  | .process => processConfigBound c s
  | .flushTransport | .flushService => 3 * c.channelLimit + 4734
  | .banner .. => 2 * c.readyLimit + 21
  | .globalRequest .. => c.readyLimit + c.transportLimit + 15
  | .answerOpen .. => 3 * c.channelLimit + 12
  | .answerGlobal .. =>
      37 * s.localForwards.length + 2 * (localBytes s + s.localForwards.length + 1) + 61
  | .answerRequest id _ => 5 * c.channelLimit + 2 * pendingModes c s id + 23
  | .openLocal _ =>
      2 * ((2 * c.channelLimit + 5) * (c.channelLimit + 2)) + 7 * c.channelLimit +
        78 * s.localForwards.length + 40
  | .channelRequest .. => 2 * c.channelLimit + 21
  | .closeChannel _ | .closeAfterExit _ => 4 * c.channelLimit + 3 * c.requestLimit + 9
  | .sendData .. | .endOutput _ | .grantWindow .. | .read .. | .deliverEof _ | .programExit .. |
    .retire _ => 3 * c.channelLimit + 13
  | .tick _ => 40
  | .transmitted .. => 20
  | _ => 12

theorem square_mono {a b : Nat} (le : a ≤ b) : (2 * a + 5) * (a + 2) ≤ (2 * b + 5) * (b + 2) :=
  Nat.mul_le_mul (by omega) (by omega)

theorem connection_config {c : Config} {s : State} (reach : Reach c s) (m : Message) :
    connectionBound c s m ≤ connectionConfigBound c s m := by
  have := square_mono reach.held
  have := reach.ready
  have := reach.held
  unfold connectionBound connectionConfigBound tableBound
  omega

theorem authenticate_config {c : Config} {s : State} (reach : Reach c s) (user service : Bytes)
    (m : AuthMethod) : authenticateBound c s user service m ≤ authenticateConfigBound c s user service m := by
  have kept := completedFor_le reach.budget user service
  have a : (2 * completedFor s user service + 4) * planNames c user service ≤
      (2 * planNames c user service + 4) * planNames c user service :=
    Nat.mul_le_mul_right _ (by omega)
  have b := planWork_mono (P := planNames c user service) (M := methodBytes m + 9) kept (Nat.le_refl _)
  unfold authenticateBound authenticateConfigBound
  omega

theorem process_config {c : Config} {s : State} (reach : Reach c s) :
    (processW c s).2 ≤ processConfigBound c s := by
  have w := processW_work c s reach.requests
  unfold processBound at w
  unfold processConfigBound
  split
  · rename_i empty
    simp only [empty] at w
    omega
  · rename_i p tail heq
    simp only [heq] at w
    have key : ∀ m : Message, (match m with
        | .userauthRequest user service method => authenticateBound c s user service method
        | m => connectionBound c s m) ≤ (match m with
        | .userauthRequest user service method => authenticateConfigBound c s user service method
        | m => connectionConfigBound c s m) := by
      intro m
      cases m with
      | userauthRequest user service method => exact authenticate_config reach user service method
      | _ => exact connection_config reach _
    refine Nat.le_trans w ?_
    have k := key p.packet.message
    have : 140 ≤ 2 * c.channelLimit + 153 := by omega
    exact Nat.add_le_add this k

theorem onChannel_cases {s : State} {id : UInt32} {f : Channel → State × Nat} {p : State × Nat}
    (member : p ∈ onChannel s id f) : ∃ ch, channel s id = some ch ∧ p = f ch := by
  unfold onChannel at member
  split at member
  · rename_i ch found
    exact ⟨ch, found, List.mem_singleton.mp member⟩
  · simp at member

theorem refusal_bound {c : Config} {s : State} (reach : Reach c s) (i : Input)
    (application : applicationCommand i = true) : refusalWork c s i ≤ eventBound c s i := by
  have hheld := reach.held
  have ready := reach.ready
  have transport := reach.transport
  have opens : s.openings.length ≤ held s := by unfold Channels.held; omega
  cases i <;> simp only [applicationCommand, Bool.false_eq_true] at application <;>
    simp only [refusalWork, eventBound]
  all_goals first
    | omega
    | (rename_i id _; have := channelW_work s id; omega)
    | (rename_i id _ _; have := channelW_work s id; omega)
    | (rename_i id; have := channelW_work s id; omega)
    | (rename_i kind
       have := allocateW_work s
       have := outgoingOpenAllowedW_work c s kind
       have := square_mono hheld
       omega)

theorem main_bound {c : Config} {s : State} (valid : c.Valid) (reach : Reach c s) (i : Input)
    (p : State × Nat) (member : p ∈ mainCounted c s i) : p.2 ≤ eventBound c s i := by
  obtain ⟨_, _, _, _, _, _, sha, _⟩ := valid
  have hheld := reach.held
  have ready := reach.ready
  have transport := reach.transport
  have requests := reach.requests
  have chans : s.channels.length ≤ held s := by unfold Channels.held; omega
  have opens : s.openings.length ≤ held s := by unfold Channels.held; omega
  cases i
  case receive packet =>
    simp only [mainCounted, List.mem_singleton] at member; subst member
    exact receiveW_work c sha s packet
  case process =>
    simp only [mainCounted, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact process_config reach
    · simp only [eventBound, processConfigBound]; split <;> omega
  case flushTransport =>
    simp only [mainCounted, List.mem_cons] at member
    rcases member with rfl | rfl | rest
    · have := flushTransportW_work c sha s; simp only [eventBound]; omega
    · simp only [eventBound]; omega
    · split at rest <;> simp at rest
      subst rest; simp only [eventBound]; omega
  case flushService =>
    simp only [mainCounted, List.mem_cons] at member
    rcases member with rfl | rfl | rfl | rest
    · have := flushServiceW_work c sha s; simp only [eventBound]; omega
    · simp only [eventBound]; omega
    · simp only [eventBound]; omega
    · unfold splits at rest
      simp only [eventBound]
      split at rest
      · simp only [List.mem_singleton] at rest; subst rest; simp only [splitW]; omega
      · simp only [List.mem_singleton] at rest; subst rest; simp only [splitW]; omega
      · simp at rest
  case answerOpen id accepted reason =>
    simp only [mainCounted, List.mem_map] at member
    obtain ⟨o, _, rfl⟩ := member
    simp only [answerOpenW, eventBound]; omega
  case answerRequest id accepted =>
    obtain ⟨ch, found, rfl⟩ := onChannel_cases member
    have := channelW_work s ch.localId
    have same : ch.localId = id := by
      have := List.find?_some found; simpa using this
    subst same
    simp only [answerRequestW, eventBound]; omega
  case openLocal kind =>
    simp only [mainCounted] at member
    split at member
    · rename_i id _
      simp only [List.mem_singleton] at member; subst member
      have := openLocalW_work c s id kind
      have := outgoingOpenAllowedW_work c s kind
      have := square_mono hheld
      simp only [eventBound]; omega
    · simp at member
  case channelRequest id reply request =>
    obtain ⟨ch, found, rfl⟩ := onChannel_cases member
    have := channelW_work s ch.localId
    simp only [localRequestW, eventBound]; omega
  case sendData id kind bytes =>
    obtain ⟨ch, found, rfl⟩ := onChannel_cases member
    have := channelCommandW_work s id (sendData s ch kind bytes)
    simp only [eventBound]; omega
  case endOutput id =>
    obtain ⟨ch, found, rfl⟩ := onChannel_cases member
    have := channelCommandW_work s id (endOutputState s ch)
    simp only [eventBound]; omega
  case closeChannel id =>
    obtain ⟨ch, found, rfl⟩ := onChannel_cases member
    have := channelW_work s ch.localId
    have := requests ch.localId
    simp only [closeCommandW, closeChannelW, eventBound]; omega
  case grantWindow id bytes =>
    obtain ⟨ch, found, rfl⟩ := onChannel_cases member
    have := channelCommandW_work s id (grantState s ch bytes)
    simp only [eventBound]; omega
  case read id n =>
    obtain ⟨ch, found, rfl⟩ := onChannel_cases member
    have := channelCommandW_work s id (readData s ch n)
    simp only [eventBound]; omega
  case deliverEof id =>
    obtain ⟨ch, found, rfl⟩ := onChannel_cases member
    have := channelCommandW_work s id (eofState s ch)
    simp only [eventBound]; omega
  case programExit id r =>
    obtain ⟨ch, found, rfl⟩ := onChannel_cases member
    have := channelCommandW_work s id (reportExit s ch r)
    simp only [eventBound]; omega
  case closeAfterExit id =>
    obtain ⟨ch, found, rfl⟩ := onChannel_cases member
    have := channelW_work s ch.localId
    have := requests ch.localId
    simp only [closeCommandW, closeChannelW, eventBound]; omega
  case retire id =>
    obtain ⟨ch, found, rfl⟩ := onChannel_cases member
    have := channelCommandW_work s id (retireState s ch)
    simp only [eventBound]; omega
  all_goals
    simp only [mainCounted, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
    first
      | (subst member; simp only [eventBound, disconnectW, beginExchangeW, tickW, transmittedW,
          answerGlobalW]; omega)
      | (rcases member with rfl | rfl <;> simp only [eventBound] <;> omega)

/-- Every counted computation of an input, on a reachable state, stays
within the input's bound. -/
theorem counted_bound {c : Config} {s : State} (valid : c.Valid) (reach : Reach c s) (i : Input)
    (p : State × Nat) (member : p ∈ counted c s i) : p.2 ≤ eventBound c s i := by
  unfold counted refusal at member
  rcases List.mem_append.mp member with r | m
  · split at r
    · rename_i application
      simp only [List.mem_singleton] at r; subst r
      exact refusal_bound reach i application
    · simp at r
  · exact main_bound valid reach i p m

/-! ## The whole step -/

/-- Check 5 for the SSH engine relation: from every state reachable from
`initial` by `Transition`, every `Transition` is a counted computation of
its input (the engine's own result, or with a silent failure the same
result without its farewell packet), and the computation's work is within
`eventBound c s i`: configuration and the input's own size (for processing,
the inbox message being processed), with the named trusted terms listed at
the top of this file. -/
theorem step_work {c : Config} {s t : State} {i : Input} {o : Observation}
    (reachable : Capacity.Steps c (initial c) s) (step : Transition c s i o t) :
    ∃ p ∈ counted c s i,
      (p.1 = t ∨ { p.1 with output := s.output ++ [.close], sendSequence := s.sendSequence } = t) ∧
      p.2 ≤ eventBound c s i := by
  have reach := reach_of_steps reachable
  cases step with
  | step _ _ valid engine =>
    obtain ⟨p, member, value⟩ := step_counted engine
    exact ⟨p, member, Or.inl value, counted_bound valid reach _ p member⟩
  | refused _ valid application _ =>
    refine ⟨(s, refusalWork c s i), ?_, Or.inl rfl, refusal_bound reach i application⟩
    simp [counted, refusal, application]
  | emptyTransport valid _ =>
    refine ⟨(s, 1), ?_, Or.inl rfl, by simp [eventBound]⟩
    simp [counted, mainCounted]
  | emptyNotice valid _ =>
    refine ⟨(s, 1), ?_, Or.inl rfl, by simp [eventBound]⟩
    simp [counted, mainCounted]
  | silentFailure _ _ _ _ _ _ valid engine _ _ _ _ _ =>
    obtain ⟨p, member, value⟩ := step_counted engine
    refine ⟨p, member, Or.inr ?_, counted_bound valid reach _ p member⟩
    rw [value]

#print axioms counted_bound
#print axioms step_work

end SshSpec.Counted
