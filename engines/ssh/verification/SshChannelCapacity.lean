import SshCapacity
import SshMemory.Basic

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
  rcases p with ⟨m, payload⟩
  cases hx : s.exchange with
  | none =>
    cases m <;> simp [SshSpec.receive, hx, stop]
    all_goals (split <;> simp)
  | some x =>
    cases skip : x.skipNext
    · cases m <;> simp [SshSpec.receive, hx, skip, stop]
      all_goals (split <;> simp)
    · simp [SshSpec.receive, hx, skip]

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
      · exact inv_applyRequest _ (inv_same rfl rfl h) seg
      · split
        · exact inv_put (inv_same rfl rfl h) seg
        · exact inv_same rfl rfl h

/-- Received data appends at most one non-empty segment. -/
theorem inv_receiveData {c : Config} {s : State} {ch : Channel} (kind : Option UInt32)
    (data : Bytes) (h : Inv c s) (seg : Seg c.bufferLimit ch)
    (room : ch.buffered.length < c.bufferLimit) : Inv c (receiveData s ch kind data) := by
  unfold receiveData
  split
  · exact inv_same (by simp) (by simp) h
  · dsimp only
    apply inv_put h
    split
    · exact seg
    · rename_i nonempty
      refine ⟨by simp; omega, fun x mem => ?_⟩
      rcases List.mem_append.mp mem with old | last
      · exact seg.2 x old
      · simp only [List.mem_singleton] at last
        subst last
        simpa [List.isEmpty_iff] using nonempty

/-- The messages that add a received segment. -/
def carriesData : Message → Bool
  | .channelData .. | .channelExtendedData .. => true
  | _ => false

theorem inv_receiveChannel {c : Config} {s : State} {ch : Channel} (m : Message) (h : Inv c s)
    (seg : Seg c.bufferLimit ch)
    (room : carriesData m = true → ch.buffered.length < c.bufferLimit) :
    Inv c (receiveChannel c s ch m) := by
  unfold receiveChannel
  split
  · exact inv_same (by simp) (by simp) h
  · split
    · exact inv_receiveData _ _ h seg (room rfl)
    · exact inv_receiveData _ _ h seg (room rfl)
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
  ∀ id ch, m.recipient = some id → channel s id = some ch → carriesData m = true →
    ch.buffered.length < c.bufferLimit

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
        exact inv_receiveChannel m h (seg_of_channel h known) (room id ch recipient known)

theorem inv_process {c : Config} {s : State} (h : Inv c s) (buffers : bufferFull c s = false) :
    Inv c (process c s) := by
  unfold process
  split
  · exact h
  · rename_i p tail head
    dsimp only
    have h0 : Inv c { s with inbox := tail } := inv_same rfl rfl h
    have room : DataRoom c { s with inbox := tail } p.packet.message := by
      intro id ch recipient known data
      have known' : channel s id = some ch := known
      unfold bufferFull at buffers
      rw [head] at buffers
      simp only at buffers
      generalize p.packet.message = msg at *
      cases msg <;> simp [carriesData] at data <;>
        simp [Message.recipient, Ssh.chanRecipient] at recipient <;> subst recipient <;>
        simp [known'] at buffers <;> omega
    repeat' split
    all_goals first
      | exact h0
      | (obtain ⟨hc, ho⟩ := authenticate_same c { s with inbox := tail } _ _ _
         exact inv_same hc ho h0)
      | exact inv_connectionMessage _ h0 room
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
    (capacity : channelRoom c s = true) : Inv c (openLocal c s id kind) := by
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
        refine ⟨id, ch, hch, by simpa using full, fun t ht room => ?_⟩
        unfold bufferFull
        rw [ht]
        simp only [hm]
        cases hct : channel t id with
        | none => rfl
        | some ch' => have := room ch' hct; simp; omega
    | channelExtendedData id k d =>
      dsimp only at full
      cases hch : channel s id with
      | none => rw [hch] at full; simp at full
      | some ch =>
        rw [hch] at full
        refine ⟨id, ch, hch, by simpa using full, fun t ht room => ?_⟩
        unfold bufferFull
        rw [ht]
        simp only [hm]
        cases hct : channel t id with
        | none => rfl
        | some ch' => have := room ch' hct; simp; omega
    | _ => simp at full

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
  have positive : 0 < c.bufferLimit := valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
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

#print axioms reachable_buffered
#print axioms reachable_channels
#print axioms full_releases

end SshSpec.Capacity.Channels

