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
    | (rw [held_disconnect]; simpa [held] using same)
    | (simpa [held] using same)
    | exact same
    | split

theorem held_receiveDh (c : Config) (s : State) (e : Int) : held (receiveDh c s e) = held s := by
  unfold receiveDh; held_same

theorem held_receiveNewkeys (s : State) : held (receiveNewkeys s) = held s := by
  unfold receiveNewkeys; held_same

section
attribute [local irreducible] SshSpec.receiveKexinit SshSpec.receiveDh SshSpec.receiveNewkeys
  SshSpec.stop

theorem held_receiveMessage (c : Config) (s : State) (p : Received) (seq : UInt32)
    (e : ExtInfo) : held (receiveMessage c s p seq e) = held s := by
  rcases p with ⟨m, payload⟩
  cases m <;> simp only [receiveMessage]
  all_goals first
    | rfl
    | exact held_stop _ _
    | exact held_receiveKexinit _ _ _ _
    | exact held_receiveDh _ _ _
    | exact held_receiveNewkeys _
    | (split <;> rfl)

theorem held_receive (c : Config) (s : State) (p : Received) : held (receive c s p) = held s := by
  have rekey : held (rekeyOnReceipt c (receivePacket c s p)) = held (receivePacket c s p) := by
    simp [held]
  rw [SshSpec.receive, rekey]
  apply receivePacket_cases c s p (fun t => held t = held s)
  · rw [held_disconnect]; rfl
  · intro _ _ _; rfl
  · exact held_receiveMessage _ _ _ _ _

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
      · split
        · rfl
        · rw [held_putChannel]; rfl
      · split
        · rw [held_applyRequest]; rfl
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

/-! # Channel and buffered-segment limits hold in every reachable state

RFC 4254 section 5.1: `channelLimit` bounds the channels and pending opens
held at once. RFC 4254 sections 5.2 and 6.6: `bufferLimit` bounds the data
segments a channel holds. Both are admission rules in the spec (`channelRoom`
in `receiveOpen` and `openLocal`, `bufferFull` on `process`); this file
proves the bounds they are meant to give, for every state reachable from
`initial c`:

* `reachable_buffered`: every channel holds at most `bufferLimit` segments,
  each non-empty;
* `reachable_channels`: channels plus pending opens are at most
  `channelLimit`;
* `full_releases`: from a reachable state where `process` waits on a full
  buffer, a `read` of the oldest segment is enabled, after it the buffer is
  no longer full, and once the application drains the read's notice,
  `process` is enabled again under the guards it had before the read. -/


namespace SshSpec.Capacity.Channels

open Ssh SshSpec SshSpec.Memory

/-- A channel's received segments: at most `n`, none empty. -/
def Seg (n : Nat) (ch : Channel) : Prop :=
  ch.buffered.length ≤ n ∧ ∀ seg ∈ ch.buffered, seg.2 ≠ []

/-- The two limits. -/
def Inv (c : Config) (s : State) : Prop :=
  (∀ ch ∈ s.channels, Seg c.bufferLimit ch) ∧
    s.channels.length + s.openings.length ≤ c.channelLimit

theorem inv_initial (c : Config) : Inv c (initial c) := by
  simp [Inv, initial]

theorem inv_same {c : Config} {s t : State} (hc : t.channels = s.channels)
    (ho : t.openings = s.openings) (h : Inv c s) : Inv c t := by
  unfold Inv; rw [hc, ho]; exact h

theorem seg_of_mem {c : Config} {s : State} {ch : Channel} (h : Inv c s) (mem : ch ∈ s.channels) :
    Seg c.bufferLimit ch := h.1 ch mem

theorem seg_of_channel {c : Config} {s : State} {id : UInt32} {ch : Channel} (h : Inv c s)
    (known : channel s id = some ch) : Seg c.bufferLimit ch :=
  h.1 ch (channel_mem known)

theorem inv_put {c : Config} {s : State} {ch : Channel} (h : Inv c s) (seg : Seg c.bufferLimit ch) :
    Inv c (putChannel s ch) := by
  refine ⟨fun x mem => ?_, ?_⟩
  · rcases mem_putChannel mem with rfl | old
    · exact seg
    · exact h.1 x old
  · rw [putChannel_channels_length, putChannel_openings]; exact h.2

/-! ## Functions that keep channels and openings -/

@[simp] theorem beginExchange_channels (c : Config) (s : State) :
    (beginExchange c s).channels = s.channels := rfl
@[simp] theorem beginExchange_openings (c : Config) (s : State) :
    (beginExchange c s).openings = s.openings := rfl

@[simp] theorem receiveDh_channels (c : Config) (s : State) (e : Int) :
    (receiveDh c s e).channels = s.channels := by
  unfold receiveDh; repeat' (split <;> try dsimp only)
  all_goals simp
@[simp] theorem receiveDh_openings (c : Config) (s : State) (e : Int) :
    (receiveDh c s e).openings = s.openings := by
  unfold receiveDh; repeat' (split <;> try dsimp only)
  all_goals simp

@[simp] theorem receiveKexinit_channels (c : Config) (s : State) (k : KexInit) (b : Bytes) :
    (receiveKexinit c s k b).channels = s.channels := by
  unfold receiveKexinit; repeat' (split <;> try dsimp only)
  all_goals simp [beginExchange]
@[simp] theorem receiveKexinit_openings (c : Config) (s : State) (k : KexInit) (b : Bytes) :
    (receiveKexinit c s k b).openings = s.openings := by
  unfold receiveKexinit; repeat' (split <;> try dsimp only)
  all_goals simp [beginExchange]

@[simp] theorem receiveNewkeys_channels (s : State) : (receiveNewkeys s).channels = s.channels := by
  unfold receiveNewkeys; repeat' split
  all_goals simp
@[simp] theorem receiveNewkeys_openings (s : State) : (receiveNewkeys s).openings = s.openings := by
  unfold receiveNewkeys; repeat' split
  all_goals simp

theorem receive_same (c : Config) (s : State) (p : Received) :
    (SshSpec.receive c s p).channels = s.channels ∧
      (SshSpec.receive c s p).openings = s.openings := by
  rw [SshSpec.receive, rekeyOnReceipt_channels, rekeyOnReceipt_openings]
  apply receivePacket_cases c s p (fun t => t.channels = s.channels ∧ t.openings = s.openings)
  · simp only [disconnect, stop, emit]; (try split) <;> simp
  · intro _ _ _; exact ⟨rfl, rfl⟩
  · rcases p with ⟨m, payload⟩
    cases m <;> simp [receiveMessage, stop]
    all_goals (split <;> simp)

theorem authResult_same (c : Config) (s : State) (method : Bytes) (ok : Bool) :
    (authResult c s method ok).channels = s.channels ∧
      (authResult c s method ok).openings = s.openings := by
  unfold authResult authReply
  split <;> dsimp only <;> split <;> exact ⟨rfl, rfl⟩

theorem authenticate_same (c : Config) (s : State) (u service : Bytes) (m : AuthMethod) :
    (authenticate c s u service m).channels = s.channels ∧
      (authenticate c s u service m).openings = s.openings := by
  simp only [authenticate]
  repeat' split
  all_goals first
    | exact authResult_same c _ _ _
    | exact ⟨rfl, rfl⟩

theorem queueGlobal_same (c : Config) (s : State) (reply : Bool) (r : GlobalReq) :
    (queueGlobal c s reply r).channels = s.channels ∧
      (queueGlobal c s reply r).openings = s.openings := by
  unfold queueGlobal; repeat' (split <;> try dsimp only)
  all_goals exact ⟨rfl, rfl⟩

theorem receiveGlobalReply_same (c : Config) (s : State) (ok : Bool) (data : Bytes) :
    (receiveGlobalReply c s ok data).channels = s.channels ∧
      (receiveGlobalReply c s ok data).openings = s.openings := by
  unfold receiveGlobalReply; repeat' (split <;> try dsimp only)
  all_goals simp

theorem queueChannelRequest_same (c : Config) (s : State) (ch : Channel) (reply : Bool)
    (r : ChanReq) :
    (queueChannelRequest c s ch reply r).channels = s.channels ∧
      (queueChannelRequest c s ch reply r).openings = s.openings := by
  unfold queueChannelRequest; repeat' (split <;> try dsimp only)
  all_goals exact ⟨rfl, rfl⟩

theorem forwardResult_same (c : Config) (s : State) (q : PendingGlobal) (accepted : Bool)
    (allocated : UInt32) :
    (forwardResult c s q accepted allocated).1.channels = s.channels ∧
      (forwardResult c s q accepted allocated).1.openings = s.openings := by
  unfold forwardResult; repeat' (split <;> try dsimp only)
  all_goals exact ⟨rfl, rfl⟩

theorem tick_same (c : Config) (s : State) (elapsed : Nat) :
    (tick c s elapsed).channels = s.channels ∧ (tick c s elapsed).openings = s.openings := by
  unfold tick; dsimp only; repeat' (split <;> try dsimp only)
  all_goals simp

theorem transmitted_same (c : Config) (s : State) (epoch bytes : Nat) :
    (SshSpec.transmitted c s epoch bytes).channels = s.channels ∧
      (SshSpec.transmitted c s epoch bytes).openings = s.openings := by
  unfold SshSpec.transmitted; dsimp only; repeat' (split <;> try dsimp only)
  all_goals simp

/-! ## Channel updates -/

theorem inv_closeChannel {c : Config} {s : State} {ch : Channel} (h : Inv c s)
    (seg : Seg c.bufferLimit ch) : Inv c (closeChannel s ch) := by
  unfold closeChannel
  exact inv_same rfl rfl (inv_put h seg)

theorem inv_receiveClose {c : Config} {s : State} {ch : Channel} (h : Inv c s)
    (seg : Seg c.bufferLimit ch) : Inv c (receiveClose s ch) := by
  unfold receiveClose
  dsimp only
  exact inv_closeChannel (inv_put (inv_same rfl rfl h) seg) seg

theorem inv_applyRequest {c : Config} {s : State} {ch : Channel} (r : ChanReq) (h : Inv c s)
    (seg : Seg c.bufferLimit ch) : Inv c (applyRequest c s ch r) := by
  have h1 : Inv c (putChannel s { ch with started := ch.started || Ssh.isProgramReq r }) :=
    inv_put h seg
  unfold applyRequest
  dsimp only
  split
  · exact inv_same rfl rfl h1
  · exact inv_same rfl rfl h1
  · exact inv_put h1 seg
  · exact inv_put h1 seg
  · exact h1

theorem inv_receiveRequestReply {c : Config} {s : State} {ch : Channel} (accepted : Bool)
    (h : Inv c s) (seg : Seg c.bufferLimit ch) : Inv c (receiveRequestReply c s ch accepted) := by
  unfold receiveRequestReply
  split
  · exact inv_same (by simp) (by simp) h
  · split
    · exact inv_same (by simp) (by simp) h
    · dsimp only
      split
      · split
        · exact inv_same rfl rfl h
        · exact inv_put (inv_same rfl rfl h) seg
      · split
        · exact inv_applyRequest _ (inv_same rfl rfl h) seg
        · exact inv_same rfl rfl h

/-- Received data appends at most one non-empty segment. -/
theorem inv_receiveData {c : Config} {s : State} {ch : Channel} (kind : Option UInt32)
    (data : Bytes) (h : Inv c s) (seg : Seg c.bufferLimit ch) (confirmed : ch.confirmed = true)
    (room : appendsData ch data = true → ch.buffered.length < c.bufferLimit) :
    Inv c (receiveData s ch kind data) := by
  unfold receiveData
  split
  · exact inv_same (by simp) (by simp) h
  · rename_i ok
    dsimp only
    apply inv_put h
    split
    · exact seg
    · rename_i nonempty
      have appends : appendsData ch data = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at ok
        simp only [Bool.not_eq_true] at nonempty
        simp [appendsData, confirmed, ok.1.1, ok.1.2, nonempty]
        omega
      have := room appends
      refine ⟨by simp; omega, fun x mem => ?_⟩
      rcases List.mem_append.mp mem with old | last
      · exact seg.2 x old
      · simp only [List.mem_singleton] at last
        subst last
        simpa [List.isEmpty_iff] using nonempty

/-- The octets of a data message: the messages that may add a received segment. -/
def messageData : Message → Option Bytes
  | .channelData _ data | .channelExtendedData _ _ data => some data
  | _ => none

theorem inv_receiveChannel {c : Config} {s : State} {ch : Channel} (m : Message) (h : Inv c s)
    (seg : Seg c.bufferLimit ch)
    (room : ∀ data, messageData m = some data → appendsData ch data = true →
      ch.buffered.length < c.bufferLimit) :
    Inv c (receiveChannel c s ch m) := by
  unfold receiveChannel
  split
  · exact inv_same (by simp) (by simp) h
  · rename_i live
    have confirmed : ch.confirmed = true := by simp at live; exact live.2
    split
    · exact inv_receiveData _ _ h seg confirmed (room _ rfl)
    · exact inv_receiveData _ _ h seg confirmed (room _ rfl)
    · split
      · exact inv_same (by simp) (by simp) h
      · exact inv_put h seg
    · split
      · exact inv_same (by simp) (by simp) h
      · exact inv_put h seg
    · exact inv_receiveClose h seg
    · repeat' (split <;> try dsimp only)
      all_goals first
        | exact h
        | exact inv_applyRequest _ (inv_same rfl rfl h) seg
        | (obtain ⟨hc, ho⟩ := queueChannelRequest_same c s ch _ _; exact inv_same hc ho h)
        | exact inv_same (by simp) (by simp) h
    · exact inv_receiveRequestReply _ h seg
    · exact inv_receiveRequestReply _ h seg
    · exact inv_same (by simp) (by simp) h

theorem x11Grant_mem {s : State} {mine : Bool} {ch : Channel} (h : x11Grant s mine = some ch) :
    ch ∈ s.channels :=
  List.mem_of_find?_eq_some h

/-- Spending an X11 grant marks a held channel. -/
theorem inv_x11 {c : Config} {s : State} {mine : Bool} {ch : Channel} (h : Inv c s)
    (grant : x11Grant s mine = some ch) : Inv c (putChannel s { ch with x11Used := true }) := by
  have seg := seg_of_mem (ch := ch) h (x11Grant_mem grant)
  exact inv_put h ⟨seg.1, seg.2⟩

/-- Appending one opening to a state with room keeps the channel limit. -/
theorem inv_open {c : Config} {s t : State} (o : Opening) (h : Inv c s)
    (hc : t.channels = s.channels) (ho : t.openings = s.openings ++ [o])
    (room : s.channels.length + s.openings.length < c.channelLimit) : Inv c t :=
  ⟨by rw [hc]; exact h.1, by rw [hc, ho]; simp only [List.length_append, List.length_singleton]; omega⟩

/-- RFC 4254 section 5.1: a peer open is held only with room under the limit. -/
theorem inv_receiveOpen {c : Config} {s : State} (peer window maxPacket : UInt32) (kind : ChanType)
    (h : Inv c s) : Inv c (receiveOpen c s peer window maxPacket kind) := by
  unfold receiveOpen
  split
  · exact inv_same (by simp) (by simp) h
  split
  · exact inv_same rfl rfl h
  split
  · exact inv_same rfl rfl h
  split
  · exact inv_same rfl rfl h
  rename_i room
  have room : s.channels.length + s.openings.length < c.channelLimit := by
    simpa [channelRoom] using room
  split
  · exact inv_same rfl rfl h
  · dsimp only
    split
    · have h1 := inv_x11 h (by assumption)
      exact inv_open _ h1 rfl rfl (by simpa using room)
    · exact inv_open _ h rfl rfl room

/-- Dropping every row a found row matches drops at least one. -/
theorem filter_drops {α : Type} {l : List α} {p : α → Bool} {x : α} (mem : x ∈ l)
    (out : p x = false) : (l.filter p).length + 1 ≤ l.length := by
  have : (l.filter p).length < l.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨x, mem, by simp [out]⟩
  omega

theorem inv_receiveConfirmation {c : Config} {s : State} (localId peer window maxPacket : UInt32)
    (data : Bytes) (h : Inv c s) :
    Inv c (receiveConfirmation c s localId peer window maxPacket data) := by
  unfold receiveConfirmation
  split
  · exact inv_same (by simp) (by simp) h
  · rename_i o found
    split
    · exact inv_same (by simp) (by simp) h
    · have mem := List.mem_of_find?_eq_some found
      have same := List.find?_some found
      have drop := filter_drops (p := fun x => x.localId != localId) mem
        (by simp only [Bool.and_eq_true, beq_iff_eq] at same; simp [same.1.1])
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_append.mp hx with old | last
        · exact h.1 x old
        · simp only [List.mem_singleton] at last
          subst last
          simp [Seg, newChannel]
      · simp only [List.length_append, List.length_singleton]
        have := h.2
        omega

theorem inv_receiveOpenFailure {c : Config} {s : State} (localId reason : UInt32) (h : Inv c s) :
    Inv c (receiveOpenFailure s localId reason) := by
  unfold receiveOpenFailure
  split
  · refine ⟨h.1, ?_⟩
    have := (List.filter_sublist (p := fun o => o.localId != localId) (l := s.openings)).length_le
    have := h.2
    simp only
    omega
  · exact inv_same (by simp) (by simp) h

/-- The data condition `bufferFull` checks, for a message about to be handled. -/
def DataRoom (c : Config) (s : State) (m : Message) : Prop :=
  ∀ id ch data, m.recipient = some id → channel s id = some ch → messageData m = some data →
    appendsData ch data = true → ch.buffered.length < c.bufferLimit

theorem inv_connectionMessage {c : Config} {s : State} (m : Message) (h : Inv c s)
    (room : DataRoom c s m) : Inv c (connectionMessage c s m) := by
  unfold connectionMessage
  split
  · obtain ⟨hc, ho⟩ := queueGlobal_same c s _ _; exact inv_same hc ho h
  · obtain ⟨hc, ho⟩ := receiveGlobalReply_same c s true _; exact inv_same hc ho h
  · obtain ⟨hc, ho⟩ := receiveGlobalReply_same c s false []; exact inv_same hc ho h
  · exact inv_receiveOpen _ _ _ _ h
  · exact inv_receiveConfirmation _ _ _ _ _ h
  · exact inv_receiveOpenFailure _ _ h
  · split
    · exact inv_same (by simp) (by simp) h
    · rename_i id recipient
      split
      · exact inv_same (by simp) (by simp) h
      · rename_i ch known
        exact inv_receiveChannel m h (seg_of_channel h known) (room id ch · recipient known)

theorem inv_process {c : Config} {s : State} (h : Inv c s) (buffers : bufferFull c s = false) :
    Inv c (process c s) := by
  unfold process
  split
  · exact h
  · rename_i p tail head
    dsimp only
    have h0 : Inv c { s with inbox := tail } := inv_same rfl rfl h
    have room : p.serviceAllowed = true → connectionActive { s with inbox := tail } = true →
        DataRoom c { s with inbox := tail } p.packet.message := by
      intro allowed active id ch bytes recipient known data appends
      have known' : channel s id = some ch := known
      have active' : connectionActive s = true := active
      unfold bufferFull at buffers
      rw [head] at buffers
      simp only [allowed, active', Bool.true_and] at buffers
      generalize p.packet.message = msg at *
      cases msg <;> simp [messageData] at data <;>
        simp [Message.recipient, Ssh.chanRecipient] at recipient <;> subst recipient <;>
        subst data <;> simp [known', appends] at buffers <;> omega
    repeat' split
    all_goals first
      | exact h0
      | (obtain ⟨hc, ho⟩ := authenticate_same c { s with inbox := tail } _ _ _
         exact inv_same hc ho h0)
      | exact inv_connectionMessage _ h0
          (room (by simpa using ‹¬(!p.serviceAllowed) = true›) ‹_›)
      | exact inv_same (by simp) (by simp) h0

/-- Marking a held channel keeps its segments. -/
theorem inv_put_found {c : Config} {s : State} {p : Channel → Bool} {ch ch' : Channel}
    (h : Inv c s) (found : s.channels.find? p = some ch) (same : ch'.buffered = ch.buffered) :
    Inv c (putChannel s ch') := by
  have seg := seg_of_mem h (List.mem_of_find?_eq_some found)
  exact inv_put h ⟨by rw [same]; exact seg.1, by rw [same]; exact seg.2⟩

/-- The same, for a state whose channels are those of `s`. -/
theorem inv_put_mem {c : Config} {s t : State} {p : Channel → Bool} {ch ch' : Channel}
    (ht : Inv c t) (hc : t.channels = s.channels) (found : s.channels.find? p = some ch)
    (same : ch'.buffered = ch.buffered) : Inv c (putChannel t ch') := by
  rw [← hc] at found
  exact inv_put_found ht found same

theorem inv_sentEffects {c : Config} {s : State} (m : Message) (h : Inv c s) :
    Inv c (sentEffects c s m) := by
  cases m
  case channelRequest peer reply r =>
    simp only [sentEffects]
    split
    · exact h
    · next ch found =>
      repeat' split
      all_goals first
        | exact inv_put_mem (inv_same rfl rfl h) rfl found rfl
        | exact inv_same rfl rfl h
  case channelClose peer =>
    simp only [sentEffects]
    split
    · exact h
    · next ch found => exact inv_put_found h found rfl
  case channelOpenConfirmation peer id _ _ _ =>
    simp only [sentEffects]
    split
    · exact h
    · next ch known =>
      split
      · exact inv_same rfl rfl (inv_put_found h known rfl)
      · exact h
  case channelOpen =>
    simp only [sentEffects]
    exact ⟨h.1, by simpa using h.2⟩
  all_goals simp only [sentEffects]
  all_goals repeat' (split <;> try dsimp only)
  all_goals first
    | exact h
    | exact inv_same (by simp) (by simp) h

theorem inv_answerOpen {c : Config} {s : State} {o : Opening} (accepted : Bool) (reason : UInt32)
    (h : Inv c s) (pending : o ∈ s.openings) : Inv c (answerOpen c s o accepted reason) := by
  unfold answerOpen
  split
  · exact h
  · dsimp only
    have drop := filter_drops (p := fun x => x.localId != o.localId) pending (by simp)
    have := h.2
    split
    · refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_append.mp hx with old | last
        · exact h.1 x old
        · simp only [List.mem_singleton] at last
          subst last
          simp [Seg, newChannel]
      · simp only [List.length_append, List.length_singleton]
        omega
    · exact ⟨h.1, by simp only; omega⟩

theorem inv_answerRequest {c : Config} {s : State} {ch : Channel} (accepted : Bool) (h : Inv c s)
    (seg : Seg c.bufferLimit ch) : Inv c (answerRequest c s ch accepted) := by
  unfold answerRequest
  split
  · exact h
  · dsimp only
    split
    · exact inv_same rfl rfl (inv_applyRequest _ (inv_same rfl rfl h) seg)
    · exact inv_same rfl rfl h

/-- RFC 4254 section 5.1: a local open is reserved only with room. -/
theorem inv_openLocal {c : Config} {s : State} (id : UInt32) (kind : ChanType) (h : Inv c s)
    (capacity : channelRoom c s) : Inv c (openLocal c s id kind) := by
  unfold openLocal
  have room : s.channels.length + s.openings.length < c.channelLimit := by
    simpa [channelRoom] using capacity
  dsimp only
  split
  · have h1 := inv_x11 h (by assumption)
    exact inv_open _ h1 rfl rfl (by simpa using room)
  · exact inv_open _ h rfl rfl room

theorem inv_readData {c : Config} {s : State} {ch : Channel} {n : Nat} {kind : Option UInt32}
    {bytes : Bytes} {tail : List (Option UInt32 × Bytes)} (h : Inv c s)
    (seg : Seg c.bufferLimit ch) (head : ch.buffered = (kind, bytes) :: tail)
    (length : 0 < n ∧ n ≤ bytes.length) : Inv c (readData s ch n) := by
  unfold readData
  rw [head]
  dsimp only
  simp only [Seg, head] at seg
  apply inv_same rfl rfl
  apply inv_put h
  split
  · have len := seg.1
    simp only [List.length_cons] at len
    exact ⟨show tail.length ≤ c.bufferLimit by omega,
      fun x mem => seg.2 x (List.mem_cons_of_mem _ mem)⟩
  · rename_i part
    have len := seg.1
    simp only [List.length_cons] at len
    refine ⟨show (List.length ((kind, bytes.drop n) :: tail)) ≤ c.bufferLimit by
      simp only [List.length_cons]; omega, fun x mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | rest
    · simp only [ne_eq, List.drop_eq_nil_iff, Nat.not_le]
      omega
    · exact seg.2 x (List.mem_cons_of_mem _ rest)

theorem inv_localRequest {c : Config} {s : State} {ch : Channel} (reply : Bool) (r : ChanReq)
    (h : Inv c s) : Inv c (localRequest c s ch reply r) := by
  unfold localRequest
  dsimp only
  split <;> exact inv_same rfl rfl h

/-- Every engine step keeps both limits. -/
theorem step_inv {c : Config} {s t : State} {i : Input} (step : EngineStep c s i t)
    (h : Inv c s) : Inv c t := by
  cases step with
  | process => exact inv_process h (by assumption)
  | receive => exact inv_same (receive_same c _ _).1 (receive_same c _ _).2 h
  | flushTransport =>
    unfold flushTransport
    split
    · exact h
    · exact inv_sentEffects _ (inv_same rfl rfl h)
  | flushService =>
    unfold flushService
    split
    · exact h
    · exact inv_sentEffects _ (inv_same rfl rfl h)
  | transmitted => exact inv_same (transmitted_same c _ _ _).1 (transmitted_same c _ _ _).2 h
  | tick => exact inv_same (tick_same c _ _).1 (tick_same c _ _).2 h
  | answerOpen => exact inv_answerOpen _ _ h (by assumption)
  | answerGlobal =>
    unfold answerGlobal
    split
    · exact h
    · dsimp only
      obtain ⟨hc, ho⟩ := forwardResult_same c _ _ _ _
      exact inv_same hc ho (inv_same rfl rfl h)
  | answerRequest => exact inv_answerRequest _ h (seg_of_channel h (by assumption))
  | openLocal => exact inv_openLocal _ _ h (by assumption)
  | channelRequest => exact inv_localRequest _ _ h
  | sendData =>
    have known := ‹channel s _ = some _›
    unfold sendData
    exact inv_same rfl rfl (inv_put_found h known rfl)
  | endOutput =>
    have known := ‹channel s _ = some _›
    exact inv_same rfl rfl (inv_put_found h known rfl)
  | closeChannel => exact inv_closeChannel h (seg_of_channel h (by assumption))
  | grantWindow =>
    have known := ‹channel s _ = some _›
    exact inv_same rfl rfl (inv_put_found h known rfl)
  | read => exact inv_readData h (seg_of_channel h (by assumption)) (by assumption) (by assumption)
  | deliverEof =>
    have known := ‹channel s _ = some _›
    exact inv_same rfl rfl (inv_put_found h known rfl)
  | programExit =>
    have known := ‹channel s _ = some _›
    unfold reportExit
    exact inv_same rfl rfl (inv_put_found h known rfl)
  | closeAfterExit => exact inv_closeChannel h (seg_of_channel h (by assumption))
  | retire =>
    refine ⟨fun x mem => h.1 x (Admission.eraseKey_subset _ _ _ mem), ?_⟩
    have := Admission.length_eraseKey_le Channel.localId (by assumption : Channel).localId s.channels
    have := h.2
    simp only
    omega
  | splitData => exact inv_same rfl rfl h
  | excessError => exact inv_same (by simp) (by simp) h
  | outputFailure => exact inv_same (by simp) (by simp) h
  | transportOutputFailure => exact inv_same (by simp) (by simp) h
  | transportKeysSpent => exact inv_same (by simp) (by simp) h
  | serviceKeysSpent => exact inv_same (by simp) (by simp) h
  | transportLost => exact inv_same (by simp) (by simp) h
  | invalidIdentification => exact inv_same (by simp) (by simp) h
  | transportError => exact inv_same (by simp) (by simp) h
  | disconnect => exact inv_same (by simp) (by simp) h
  | _ => exact inv_same rfl rfl h

theorem transition_inv {c : Config} {s t : State} {i : Input} {o : Observation}
    (tr : Transition c s i o t) (h : Inv c s) : Inv c t := by
  cases tr with
  | step => exact step_inv ‹EngineStep c _ _ _› h
  | refused => exact h
  | emptyTransport => exact h
  | emptyNotice => exact h
  | silentFailure =>
    have st := ‹EngineStep c _ _ _›
    have ht := step_inv st h
    exact inv_same rfl rfl ht

theorem reachable_inv {c : Config} {s : State} (reachable : Steps c (initial c) s) : Inv c s := by
  induction reachable with
  | refl => exact inv_initial c
  | tail _ edge ih =>
    obtain ⟨i, o, tr⟩ := edge
    exact transition_inv tr ih

/-- RFC 4254 sections 5.2, 6.6: in every reachable state a channel holds at
most `bufferLimit` received segments. -/
theorem reachable_buffered {c : Config} {s : State} (reachable : Steps c (initial c) s) :
    ∀ ch ∈ s.channels, ch.buffered.length ≤ c.bufferLimit :=
  fun ch mem => ((reachable_inv reachable).1 ch mem).1

/-- RFC 4254 section 5.1: in every reachable state the channels and pending
opens together are at most `channelLimit`. -/
theorem reachable_channels {c : Config} {s : State} (reachable : Steps c (initial c) s) :
    s.channels.length + s.openings.length ≤ c.channelLimit :=
  (reachable_inv reachable).2

/-! ## A full buffer is released by reading -/

theorem channel_putChannel {s : State} {id : UInt32} {ch ch' : Channel}
    (known : channel s id = some ch) (same : ch'.localId = ch.localId) :
    channel (putChannel s ch') id = some ch' := by
  have hid : ch.localId = id := by
    have := List.find?_some known
    simpa using this
  unfold channel putChannel at *
  rw [List.find?_map]
  have eq : ((fun c => c.localId == id) ∘
      (fun old => if old.localId = ch'.localId then ch' else old)) = (fun c => c.localId == id) := by
    funext old
    simp only [Function.comp]
    split
    · rename_i h; rw [h, same]
    · rfl
  rw [eq, known]
  simp [same, hid]

/-- What `bufferFull` says: the oldest packet is data for channel `id`, which
holds at least `bufferLimit` segments. The test is false again in any state
with the same inbox where that channel holds fewer. -/
theorem bufferFull_cases {c : Config} {s : State} (full : bufferFull c s = true) :
    ∃ id ch, channel s id = some ch ∧ c.bufferLimit ≤ ch.buffered.length ∧
      ∀ t : State, t.inbox = s.inbox →
        (∀ ch', channel t id = some ch' → ch'.buffered.length < c.bufferLimit) →
        bufferFull c t = false := by
  unfold bufferFull at full
  cases hin : s.inbox with
  | nil => rw [hin] at full; simp at full
  | cons p tail =>
    rw [hin] at full
    simp only at full
    generalize hm : p.packet.message = msg at full
    cases msg with
    | channelData id d =>
      dsimp only at full
      cases hch : channel s id with
      | none => rw [hch] at full; simp at full
      | some ch =>
        rw [hch] at full
        refine ⟨id, ch, hch, (by simp at full; exact full.2.2.2), fun t ht room => ?_⟩
        unfold bufferFull
        rw [ht]
        simp only [hm]
        cases hct : channel t id with
        | none => simp
        | some ch' => have := room ch' hct; simp [Nat.not_le.mpr this]
    | channelExtendedData id k d =>
      dsimp only at full
      cases hch : channel s id with
      | none => rw [hch] at full; simp at full
      | some ch =>
        rw [hch] at full
        refine ⟨id, ch, hch, (by simp at full; exact full.2.2.2), fun t ht room => ?_⟩
        unfold bufferFull
        rw [ht]
        simp only [hm]
        cases hct : channel t id with
        | none => simp
        | some ch' => have := room ch' hct; simp [Nat.not_le.mpr this]
    | _ => simp at full

/-- A data packet at the head of the inbox is not a request, so a state with
the same inbox as one whose buffer is full never waits on `requestFull`. -/
theorem requestFull_of_bufferFull {c : Config} {s t : State} (full : bufferFull c s = true)
    (same : t.inbox = s.inbox) : requestFull c t = false := by
  unfold bufferFull at full
  unfold requestFull
  rw [same]
  cases h : s.inbox with
  | nil => simp [h] at full
  | cons p tail =>
    rw [h] at full
    dsimp only at full ⊢
    cases hm : p.packet.message <;> simp_all

/-- RFC 4254 sections 5.2, 6.6: when `process` waits because the oldest
packet is data for a full channel, the application can read that channel's
oldest segment; after the read the buffer is no longer full. The read
queues a `.data` notice; once the application drains it, the notice queue
is back to its length before the read, and `process` is enabled again
whenever its other guards held before the read. No room is assumed after
the read, so the release holds at every valid `noticeLimit`, 1 included. -/
theorem full_releases {c : Config} {s : State} (valid : c.Valid)
    (reachable : Steps c (initial c) s) (full : bufferFull c s = true)
    (notices : noticeRoom c s) :
    ∃ id ch kind bytes rest,
      channel s id = some ch ∧ ch.localId = id ∧ ch.buffered = (kind, bytes) :: rest ∧
      EngineStep c s (.read id bytes.length) (readData s ch bytes.length) ∧
      bufferFull c (readData s ch bytes.length) = false ∧
      EngineStep c (readData s ch bytes.length) .drainNotice
        { readData s ch bytes.length with notices := (readData s ch bytes.length).notices.tail } ∧
      bufferFull c
        { readData s ch bytes.length with notices := (readData s ch bytes.length).notices.tail }
        = false ∧
      (s.closed = false → processEnabled s = true → transportRoom c s → readyBatchRoom c s →
        EngineStep c
          { readData s ch bytes.length with notices := (readData s ch bytes.length).notices.tail }
          .process
          (process c
            { readData s ch bytes.length with
              notices := (readData s ch bytes.length).notices.tail })) := by
  have inv := reachable_inv reachable
  have positive : 0 < c.bufferLimit := valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨id, ch, known, fullLen, release⟩ := bufferFull_cases full
  have seg := seg_of_channel inv known
  have hid : ch.localId = id := by simpa using List.find?_some known
  obtain ⟨⟨kind, bytes⟩, rest, hb⟩ : ∃ x rest, ch.buffered = x :: rest := by
    cases hbuf : ch.buffered with
    | nil => rw [hbuf] at fullLen; simp at fullLen; omega
    | cons x rest => exact ⟨x, rest, rfl⟩
  have nonempty : bytes ≠ [] := seg.2 (kind, bytes) (by rw [hb]; exact List.mem_cons_self)
  have pos : 0 < bytes.length := List.length_pos_iff.mpr nonempty
  have known' : channel s ch.localId = some ch := by rw [hid]; exact known
  have same : (readData s ch bytes.length).closed = s.closed ∧
      (readData s ch bytes.length).inbox = s.inbox ∧
      (readData s ch bytes.length).auth = s.auth ∧
      (readData s ch bytes.length).transportReady = s.transportReady ∧
      (readData s ch bytes.length).ready = s.ready := by
    unfold readData; rw [hb]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have after : channel (readData s ch bytes.length) id = some { ch with buffered := rest } := by
    unfold readData
    rw [hb]
    simp only [ite_true]
    exact channel_putChannel known rfl
  have notFull : bufferFull c (readData s ch bytes.length) = false := by
    apply release _ same.2.1
    intro ch' h'
    rw [after] at h'
    cases h'
    have len := seg.1
    rw [hb] at len fullLen
    simp only [List.length_cons] at len fullLen ⊢
    omega
  have queued : (readData s ch bytes.length).notices =
      s.notices ++ [.data ch.localId kind (bytes.take bytes.length)] := by
    unfold readData; rw [hb]; rfl
  obtain ⟨first, tail, split⟩ : ∃ first tail,
      (readData s ch bytes.length).notices = first :: tail := by
    rw [queued]
    cases hn : s.notices with
    | nil => exact ⟨_, [], rfl⟩
    | cons x xs => exact ⟨x, xs ++ _, rfl⟩
  have drainedLen :
      ((readData s ch bytes.length).notices.tail).length = s.notices.length := by
    rw [List.length_tail, queued]; simp
  have drainedFull : bufferFull c
      { readData s ch bytes.length with notices := (readData s ch bytes.length).notices.tail }
      = false := by
    apply release _ same.2.1
    intro ch' h'
    have h'' : channel (readData s ch bytes.length) id = some ch' := h'
    rw [after] at h''
    cases h''
    have len := seg.1
    rw [hb] at len fullLen
    simp only [List.length_cons] at len fullLen ⊢
    omega
  refine ⟨id, ch, kind, bytes, rest, known, hid, hb,
    hid ▸ EngineStep.read s ch bytes.length kind bytes rest notices known' hb ⟨pos, le_refl _⟩,
    notFull, ?_, drainedFull, fun live enabled room serviceRoom => ?_⟩
  · have drained : (readData s ch bytes.length).notices.tail = tail := by rw [split]; rfl
    rw [drained]
    exact .drainNotice _ first tail split
  have live' : (readData s ch bytes.length).closed = false := by rw [same.1]; exact live
  have enabled' : (!(readData s ch bytes.length).inbox.isEmpty &&
      !(readData s ch bytes.length).auth.busy) = true := by
    unfold processEnabled at enabled; rw [same.2.1, same.2.2.1]; exact enabled
  have room' : (readData s ch bytes.length).transportReady.length < c.transportLimit := by
    unfold transportRoom at room; rw [same.2.2.2.1]; exact room
  have serviceRoom' :
      (readData s ch bytes.length).ready.length + (c.requestLimit + 1) ≤ c.readyLimit := by
    unfold readyBatchRoom at serviceRoom; rw [same.2.2.2.2]; exact serviceRoom
  have notices' : ((readData s ch bytes.length).notices.tail).length < c.noticeLimit := by
    unfold noticeRoom at notices; rw [drainedLen]; exact notices
  exact EngineStep.process _ live' enabled' room' serviceRoom' notices' drainedFull
    (requestFull_of_bufferFull full same.2.1)

#print axioms reachable_buffered
#print axioms reachable_channels
#print axioms full_releases

end SshSpec.Capacity.Channels

