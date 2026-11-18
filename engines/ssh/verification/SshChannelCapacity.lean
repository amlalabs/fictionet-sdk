import SshCapacity
import SshMemory.Basic

/-! # The channel table stays within its configured size

RFC 4254 section 5.1: a CHANNEL_OPEN either reserves a local number until
the application answers or fails with a reason code;
SSH_OPEN_RESOURCE_SHORTAGE (4) is the failure for exhausted resources.
Before `Config.channelLimit`, nothing but the uint32 number space bounded the
opens a peer could leave undecided, and every channel lookup, every
channel-number allocation and every peer-number check walks this table
(`legacy_open_unbounded`). Now channels and pending opens share one table of
at most `channelLimit` entries, through every input and every finite run
(`reachable_channel_bound`). -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SshSpec.Channels

open Ssh SshSpec SshSpec.Memory

/-- Channels and pending opens: the entries of the channel table. -/
def held (s : State) : Nat := s.channels.length + s.openings.length

theorem filter_drops {α : Type} {p : α → Bool} {l : List α} {x : α} (mem : x ∈ l)
    (dropped : p x = false) : (l.filter p).length + 1 ≤ l.length := by
  have le := List.length_filter_le p l
  have ne : (l.filter p).length ≠ l.length := by
    intro same
    have := (List.length_filter_eq_length_iff.mp same) x mem
    simp [dropped] at this
  omega

/-! ## Helpers that keep the table -/

@[simp] theorem held_disconnect (s : State) (r : UInt32) : held (disconnect s r) = held s := by
  simp [held]

@[simp] theorem held_stop (s : State) (r : UInt32) : held (stop s r) = held s := rfl

@[simp] theorem held_emit (s : State) (m : Message) : held (emit s m) = held s := rfl

@[simp] theorem held_putChannel (s : State) (ch : Channel) : held (putChannel s ch) = held s := by
  simp [held]

@[simp] theorem held_finishExchange (s : State) : held (finishExchange s) = held s := by
  simp [held]

@[simp] theorem held_beginExchange (c : Config) (s : State) : held (beginExchange c s) = held s :=
  rfl

/-- Proves `held t = held s` for a helper built from the ones above: close
each branch by a known helper fact, otherwise split it. -/
macro "held_same" : tactic => `(tactic| (repeat' first
  | rfl
  | (simp only [held_disconnect, held_stop, held_emit, held_putChannel,
      held_finishExchange, held_beginExchange]; done)
  | (rw [held_finishExchange]; rfl)
  | (rw [held_disconnect]; rfl)
  | (simp only [held, putChannel, List.length_map]; done)
  | split_ifs
  | split
  | dsimp only))

theorem held_receiveKexinit (c : Config) (s : State) (k : KexInit) (payload : Bytes) :
    held (receiveKexinit c s k payload) = held s := by
  have same : held (if s.exchange.isNone then beginExchange c s else s) = held s := by
    split <;> rfl
  unfold receiveKexinit
  dsimp only
  generalize (if s.exchange.isNone then beginExchange c s else s) = u at same ⊢
  repeat' first
    | (rw [held_disconnect]; exact same)
    | exact same
    | split

theorem held_receiveDh (c : Config) (s : State) (e : Int) : held (receiveDh c s e) = held s := by
  unfold receiveDh; held_same

theorem held_receiveNewkeys (s : State) : held (receiveNewkeys s) = held s := by
  unfold receiveNewkeys; held_same

section
attribute [local irreducible] SshSpec.receiveKexinit SshSpec.receiveDh SshSpec.receiveNewkeys
  SshSpec.stop

theorem held_receive (c : Config) (s : State) (p : Received) : held (receive c s p) = held s := by
  unfold SshSpec.receive
  dsimp only
  split
  · split
    · rfl
    · cases p.message <;> dsimp only
      all_goals first
        | rfl
        | (rw [held_stop]; rfl)
        | (rw [held_receiveKexinit]; rfl)
        | (rw [held_receiveDh]; rfl)
        | (rw [held_receiveNewkeys]; rfl)
        | (split <;> rfl)
  · cases p.message <;> dsimp only
    all_goals first
      | rfl
      | (rw [held_stop]; rfl)
      | (rw [held_receiveKexinit]; rfl)
      | (rw [held_receiveDh]; rfl)
      | (rw [held_receiveNewkeys]; rfl)
      | (split <;> rfl)

end

theorem held_authReply (s : State) (m : Message) (continuation : Bool) :
    held (authReply s m continuation) = held s := rfl

theorem held_authResult (c : Config) (s : State) (method : Bytes) (ok : Bool) :
    held (authResult c s method ok) = held s := by
  unfold authResult
  dsimp only
  split <;> split <;> rfl

theorem held_authenticate (c : Config) (s : State) (user service : Bytes) (m : AuthMethod) :
    held (authenticate c s user service m) = held s := by
  unfold authenticate
  dsimp only
  repeat' first
    | (rw [held_authResult]; rfl)
    | rfl
    | split

theorem held_applyRequest (c : Config) (s : State) (ch : Channel) (r : ChanReq) :
    held (applyRequest c s ch r) = held s := by
  cases r <;> simp [applyRequest, held, putChannel]

theorem held_closeChannel (s : State) (ch : Channel) : held (closeChannel s ch) = held s := by
  simp [closeChannel, held, putChannel]

theorem held_receiveClose (s : State) (ch : Channel) : held (receiveClose s ch) = held s := by
  unfold receiveClose
  rw [held_closeChannel]
  simp [held, putChannel]

theorem held_receiveData (s : State) (ch : Channel) (kind : Option UInt32) (data : Bytes) :
    held (receiveData s ch kind data) = held s := by
  unfold receiveData
  split
  · exact held_disconnect _ _
  · exact held_putChannel _ _

theorem held_queueChannelRequest (c : Config) (s : State) (ch : Channel) (reply : Bool)
    (request : ChanReq) : held (queueChannelRequest c s ch reply request) = held s := by
  unfold queueChannelRequest
  dsimp only
  repeat' first | rfl | split_ifs | split

theorem held_receiveRequestReply (c : Config) (s : State) (ch : Channel) (accepted : Bool) :
    held (receiveRequestReply c s ch accepted) = held s := by
  unfold receiveRequestReply
  split
  · exact held_disconnect _ _
  · split
    · exact held_disconnect _ _
    · dsimp only
      split
      · rw [held_applyRequest]; rfl
      · split
        · rw [held_putChannel]; rfl
        · rfl

theorem held_receiveChannel (c : Config) (s : State) (ch : Channel) (m : Message) :
    held (receiveChannel c s ch m) = held s := by
  unfold receiveChannel
  split
  · exact held_disconnect _ _
  · split
    · exact held_receiveData _ _ _ _
    · exact held_receiveData _ _ _ _
    · split
      · exact held_disconnect _ _
      · exact held_putChannel _ _
    · split
      · exact held_disconnect _ _
      · exact held_putChannel _ _
    · exact held_receiveClose _ _
    · split
      · rfl
      · split
        · split
          · exact held_disconnect _ _
          · repeat' first
              | rfl
              | (rw [held_applyRequest]; rfl)
              | split
              | dsimp only
        · exact held_queueChannelRequest _ _ _ _ _
    · exact held_receiveRequestReply _ _ _ _
    · exact held_receiveRequestReply _ _ _ _
    · exact held_disconnect _ _

theorem held_queueGlobal (c : Config) (s : State) (reply : Bool) (request : GlobalReq) :
    held (queueGlobal c s reply request) = held s := by
  unfold queueGlobal
  dsimp only
  repeat' first | rfl | split_ifs | split

theorem held_receiveGlobalReply (c : Config) (s : State) (success : Bool) (data : Bytes) :
    held (receiveGlobalReply c s success data) = held s := by
  unfold receiveGlobalReply
  split
  · exact held_disconnect _ _
  · dsimp only
    repeat' first
      | (rw [held_disconnect]; rfl)
      | rfl
      | split

/-! ## Opens, confirmations and failures -/

/-- RFC 4254 section 5.1: a peer open is retained only below the limit. -/
theorem receiveOpen_keeps (c : Config) (s : State) (peer window maxPacket : UInt32)
    (kind : ChanType) (within : held s ≤ c.channelLimit) :
    held (receiveOpen c s peer window maxPacket kind) ≤ c.channelLimit := by
  unfold receiveOpen
  split
  · simpa using within
  split
  · exact within
  split
  · exact within
  split
  · exact within
  rename_i _ _ _ full
  split
  · exact within
  · dsimp only
    split <;> simp only [held, putChannel, List.length_map, List.length_append,
      List.length_cons, List.length_nil] at full within ⊢ <;> omega

theorem receiveConfirmation_le (c : Config) (s : State) (localId peer window maxPacket : UInt32)
    (data : Bytes) : held (receiveConfirmation c s localId peer window maxPacket data) ≤ held s := by
  unfold receiveConfirmation
  split
  · simp
  · rename_i o found
    split
    · simp
    · have mem := List.mem_of_find?_eq_some found
      have sel := List.find?_some found
      simp only [Bool.and_eq_true, beq_iff_eq] at sel
      have drop := filter_drops (p := fun o => o.localId != localId) mem (by simp [sel.1.1])
      simp only [held, List.length_append, List.length_cons, List.length_nil]
      omega

theorem receiveOpenFailure_le (s : State) (localId reason : UInt32) :
    held (receiveOpenFailure s localId reason) ≤ held s := by
  unfold receiveOpenFailure
  split
  · simp only [held]
    have := List.length_filter_le (fun o : Opening => o.localId != localId) s.openings
    omega
  · simp

theorem connectionMessage_keeps (c : Config) (s : State) (m : Message)
    (within : held s ≤ c.channelLimit) : held (connectionMessage c s m) ≤ c.channelLimit := by
  unfold connectionMessage
  repeat' split
  all_goals first
    | (rw [held_queueGlobal]; exact within)
    | (rw [held_receiveGlobalReply]; exact within)
    | exact receiveOpen_keeps _ _ _ _ _ _ within
    | exact (receiveConfirmation_le _ _ _ _ _ _ _).trans within
    | exact (receiveOpenFailure_le _ _ _).trans within
    | (rw [held_receiveChannel]; exact within)
    | (rw [held_disconnect]; exact within)

theorem process_keeps (c : Config) (s : State) (within : held s ≤ c.channelLimit) :
    held (process c s) ≤ c.channelLimit := by
  unfold process
  split
  · exact within
  · dsimp only
    have same : held { s with inbox := ‹List Inbound› } = held s := rfl
    repeat' split
    all_goals first
      | (rw [held_disconnect]; exact within)
      | (rw [held_authenticate]; exact within)
      | exact connectionMessage_keeps _ _ _ (by rw [same]; exact within)
      | exact within

theorem held_sentEffects (c : Config) (s : State) (m : Message) :
    held (sentEffects c s m) = held s := by
  cases m <;> simp only [sentEffects]
  all_goals repeat' first
    | rfl
    | (rw [held_receiveDh]; rfl)
    | (rw [held_finishExchange]; rfl)
    | (rw [held_disconnect]; rfl)
    | (simp only [held_disconnect, held_stop, held_finishExchange]; done)
    | (simp only [held, putChannel, List.length_map]; done)
    | split

theorem held_flushTransport (c : Config) (s : State) : held (flushTransport c s) = held s := by
  unfold flushTransport
  split
  · rfl
  · rw [held_sentEffects]; rfl

theorem held_flushService (c : Config) (s : State) : held (flushService c s) = held s := by
  unfold flushService
  split
  · rfl
  · rw [held_sentEffects]; rfl

theorem held_tick (c : Config) (s : State) (elapsed : Nat) : held (tick c s elapsed) = held s := by
  unfold tick
  dsimp only
  repeat' first | rfl | (rw [held_disconnect]; rfl) | split

theorem held_transmitted (c : Config) (s : State) (epoch bytes : Nat) :
    held (transmitted c s epoch bytes) = held s := by
  unfold transmitted
  dsimp only
  repeat' first | rfl | split

theorem held_forwardResult (c : Config) (s : State) (q : PendingGlobal) (accepted : Bool)
    (allocated : UInt32) : held (forwardResult c s q accepted allocated).1 = held s := by
  unfold forwardResult
  repeat' first | rfl | split | dsimp only

theorem held_answerGlobal (c : Config) (s : State) (accepted : Bool) (allocated : UInt32) :
    held (answerGlobal c s accepted allocated) = held s := by
  unfold answerGlobal
  split
  · rfl
  · rename_i q tail _
    dsimp only
    have same := held_forwardResult c { s with globalIn := tail } q accepted allocated
    generalize forwardResult c { s with globalIn := tail } q accepted allocated = result at same ⊢
    obtain ⟨u, ok, data⟩ := result
    exact same

theorem held_answerRequest (c : Config) (s : State) (ch : Channel) (accepted : Bool) :
    held (answerRequest c s ch accepted) = held s := by
  unfold answerRequest
  split
  · rfl
  · rename_i q tail _
    dsimp only
    split
    · have := held_applyRequest c { s with requestsIn := fun id =>
        if id = ch.localId then tail else s.requestsIn id } ch q.request
      exact this
    · rfl

/-- Answering a pending open moves it into the channel list or drops it. -/
theorem answerOpen_le (c : Config) (s : State) (o : Opening) (accepted : Bool) (reason : UInt32)
    (pending : o ∈ s.openings) : held (answerOpen c s o accepted reason) ≤ held s := by
  have drop := filter_drops (p := fun x => x.localId != o.localId) pending (by simp)
  unfold answerOpen
  split
  · exact Nat.le_refl _
  · dsimp only
    split <;> simp only [held, List.length_append, List.length_cons, List.length_nil] <;> omega

theorem held_localRequest (c : Config) (s : State) (ch : Channel) (reply : Bool) (r : ChanReq) :
    held (localRequest c s ch reply r) = held s := by
  unfold localRequest
  dsimp only
  split <;> rfl

/-! ## Every input -/

theorem step_channel_bound {c : Config} {s t : State} {i : Input} (step : EngineStep c s i t)
    (within : held s ≤ c.channelLimit) : held t ≤ c.channelLimit := by
  cases step
  case receive => rw [held_receive]; exact within
  case process => exact process_keeps c s within
  case excessError => rw [held_disconnect]; exact within
  case flushTransport => rw [held_flushTransport]; exact within
  case flushService => rw [held_flushService]; exact within
  case tick => rw [held_tick]; exact within
  case transmitted => rw [held_transmitted]; exact within
  case answerGlobal => rw [held_answerGlobal]; exact within
  case answerRequest => rw [held_answerRequest]; exact within
  case answerOpen o accepted reason _ _ pending _ _ =>
    exact (answerOpen_le c s o accepted reason pending).trans within
  case openLocal kind id _ _ _ room _ _ _ _ _ =>
    unfold openLocal
    unfold channelRoom at room
    split <;> simp only [held, putChannel, List.length_map, List.length_append,
      List.length_cons, List.length_nil] <;> omega
  case channelRequest => rw [held_localRequest]; exact within
  case closeChannel => rw [held_closeChannel]; exact within
  case closeAfterExit => rw [held_closeChannel]; exact within
  case retire ch _ _ _ _ _ =>
    simp only [held, Admission.eraseKey] at within ⊢
    have := List.length_filter_le (fun x : Channel => x.localId != ch.localId) s.channels
    omega
  case transportLost => simpa [held] using within
  case transportLostClosed => exact within
  all_goals first
    | (simp only [held_disconnect]; exact within)
    | exact within
    | (simp only [held, sendData, reportExit, readData, putChannel, List.length_map] at within ⊢
       first | exact within | (split <;> simpa [held, putChannel] using within))

theorem transition_channel_bound {c : Config} {s t : State} {i : Input} {o : Observation}
    (step : Transition c s i o t) (within : held s ≤ c.channelLimit) :
    held t ≤ c.channelLimit := by
  cases step with
  | step _ _ _ h => exact step_channel_bound h within
  | refused | emptyTransport | emptyNotice => exact within
  | silentFailure _ _ _ _ _ _ _ h =>
    have bound := step_channel_bound h within
    exact bound

/-- RFC 4254 section 5.1: from the initial state, through every finite run of
`Transition` (peer packets, local commands, refusals, drains and silent
failures), channels and pending opens together never exceed
`Config.channelLimit`. -/
theorem reachable_channel_bound {c : Config} {s : State}
    (reachable : Capacity.Steps c (initial c) s) : held s ≤ c.channelLimit := by
  induction reachable with
  | refl => simp [held, initial]
  | tail _ edge ih =>
    obtain ⟨i, o, step⟩ := edge
    exact transition_channel_bound step ih

/-! ## The former rule -/

/-- `receiveOpen` as it was before the channel-table check. -/
def legacyReceiveOpen (c : Config) (s : State) (peer window maxPacket : UInt32)
    (kind : ChanType) : State :=
  if !peerFree s peer then disconnect s 2
  else if !c.supportedChannel kind then
    { s with ready := s.ready ++ [.channelOpenFailure peer 3 [] []] }
  else if !incomingOpenAllowed s kind || !c.authorizeOpen s.auth.user kind then
    { s with ready := s.ready ++ [.channelOpenFailure peer 1 [] []] }
  else match allocate s with
  | none => { s with ready := s.ready ++ [.channelOpenFailure peer 4 [] []] }
  | some id =>
    let s := match kind, x11Grant s true with
      | .x11 .., some ch => putChannel s { ch with x11Used := true }
      | _, _ => s
    { s with
      openings := s.openings ++ [⟨id, some peer, window, maxPacket, kind, false⟩],
      notices := s.notices ++ [.openRequested id kind]
    }

/-- `n` session opens from distinct peer numbers that the application never
answers. -/
def legacyFlood (c : Config) (s : State) : Nat → State
  | 0 => s
  | n + 1 => legacyReceiveOpen c (legacyFlood c s n) (UInt32.ofNat n) 0 0 .session

theorem legacyFlood_fields (c : Config) (s : State) (empty : s.channels = [] ∧ s.openings = [])
    (supported : c.supportedChannel .session = true)
    (authorized : c.authorizeOpen s.auth.user .session = true) (n : Nat) (small : n < 2 ^ 32) :
    (legacyFlood c s n).channels = [] ∧ (legacyFlood c s n).auth = s.auth ∧
      (legacyFlood c s n).openings.length = n ∧
      ∀ o ∈ (legacyFlood c s n).openings, ∃ k < n, o.peer = some (UInt32.ofNat k) := by
  induction n with
  | zero => simp [legacyFlood, empty]
  | succ n ih =>
    obtain ⟨chans, auth, len, peers⟩ := ih (by omega)
    have free : peerFree (legacyFlood c s n) (UInt32.ofNat n) = true := by
      simp only [peerFree, chans, List.any_nil, Bool.not_false, Bool.true_and, Bool.not_eq_true',
        List.any_eq_false, beq_iff_eq]
      intro o mem same
      obtain ⟨k, lt, hk⟩ := peers o mem
      rw [hk, Option.some.injEq] at same
      have := congrArg UInt32.toNat same
      have hk' : (UInt32.ofNat k).toNat = k := UInt32.toNat_ofNat_of_lt' (by show k < 4294967296; omega)
      have hn' : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' (by show n < 4294967296; omega)
      rw [hk', hn'] at this
      omega
    have room : (legacyFlood c s n).channels.length + (legacyFlood c s n).openings.length < 2 ^ 32 := by
      rw [chans, len]; simp; omega
    obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp (allocate_some _ room)
    simp only [legacyFlood, legacyReceiveOpen, free, Bool.not_true, Bool.false_eq_true, ite_false,
      supported, incomingOpenAllowed, auth, authorized, Bool.not_true, Bool.or_self, hid]
    refine ⟨chans, by first | trivial | exact auth, by simp [len], ?_⟩
    intro o mem
    simp only [List.mem_append, List.mem_singleton] at mem
    rcases mem with old | rfl
    · obtain ⟨k, lt, hk⟩ := peers o old
      exact ⟨k, by omega, hk⟩
    · exact ⟨n, by omega, rfl⟩

/-- The former rule let a peer hold any number of undecided opens below the
2^32 number space, whatever the configuration: `n` opens that the
application never answers leave `n` entries in the table. -/
theorem legacy_open_unbounded (c : Config) (s : State) (empty : s.channels = [] ∧ s.openings = [])
    (supported : c.supportedChannel .session = true)
    (authorized : c.authorizeOpen s.auth.user .session = true) (n : Nat) (small : n < 2 ^ 32) :
    held (legacyFlood c s n) = n := by
  obtain ⟨chans, _, len, _⟩ := legacyFlood_fields c s empty supported authorized n small
  simp [held, chans, len]

/-- The same open at a full table now fails with SSH_OPEN_RESOURCE_SHORTAGE
and retains nothing. -/
theorem full_open_refused (c : Config) (s : State) (peer window maxPacket : UInt32)
    (kind : ChanType) (free : peerFree s peer = true) (supported : c.supportedChannel kind = true)
    (allowed : incomingOpenAllowed s kind = true)
    (authorized : c.authorizeOpen s.auth.user kind = true) (full : c.channelLimit ≤ held s) :
    receiveOpen c s peer window maxPacket kind =
      { s with ready := s.ready ++ [.channelOpenFailure peer 4 [] []] } := by
  unfold held at full
  simp [receiveOpen, free, supported, allowed, authorized, full]

#print axioms reachable_channel_bound
#print axioms legacy_open_unbounded
#print axioms full_open_refused

end SshSpec.Channels
