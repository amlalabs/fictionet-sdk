import Http2Connection

set_option autoImplicit false

/-!
# A conforming run of an HTTP/2 endpoint (RFC 9113 §3.4, §5.2.2, §6.5.3, §6.7)

Satisfiable, for the connection model of `Http2Connection`: `run` is an
endless run of a client, every step of it allowed by `Conn.Step`, that does
the work the rules ask for. It sends its preface SETTINGS (§3.4), receives
and accepts the server's SETTINGS and acknowledges it (§6.5.3), receives and
accepts a PING and answers it with the same data (§6.7), and receives the
acknowledgement of its own SETTINGS. It then stays connected. It meets
`Conn.Run.Conforms` (`run_conforms`) and reads promptly (§5.2.2,
`run_readsPromptly`).

The do-nothing behaviour fails: `silentRun` is the same client, every step
allowed, except that it never answers the PING. It breaks the §6.7 MUST
"Receivers of a PING frame that does not include an ACK flag MUST send a
PING frame with the ACK flag set in response" as `Conn.Run.RepliesSent`
states it (`silentRun_fails`).

The octets of what it sends meet the sending rule `Emits` (§3.4, §4.1): its
preface SETTINGS is written after the client magic (`s0_emits`), its PING
answer as that frame's encoding (`s4_emits`). The writer that writes nothing
for a frame is refused: every frame is at least its 9-octet header
(`silentWrite_refused`).
-/

namespace Http2.Properties.RunWitness

open Http2

/-- The client's HPACK limits. -/
def L0 : Hpack.Limits := ⟨fun _ => 1 <<< 20, fun _ => 8⟩

/-- The receiver's judgements: resources are available, no acknowledgement is
overdue, no round trip has passed. -/
def env0 : Env := ⟨false, false, fun _ => false⟩

def pingData : Bytes := [1, 2, 3, 4, 5, 6, 7, 8]
def fSettings : Frame := .settings false []
def fAck : Frame := .settings true []
def fPing : Frame := .ping false pingData
def fPong : Frame := .ping true pingData

/-- The state after receiving and accepting `f`, with no error frames. -/
def recvState (c : Conn) (f : Frame) : Conn :=
  ((c.observeSettings env0 f.header f.payload (.accept f)).afterRecv f.header f.payload
    (.accept f)).sendAll []

def s0 : Conn := Conn.init .client L0
def s1 : Conn := s0.afterSend fSettings
def s2 : Conn := recvState s1 fSettings
def s3 : Conn := s2.afterSend fAck
def s4 : Conn := recvState s3 fPing
def s5 : Conn := s4.afterSend fPong
def s6 : Conn := recvState s5 fAck

theorem receiveAllowed_accept_of {c : Conn} {h : FrameHeader} {p : Bytes} {f : Frame}
    (hex : ∃ view ∈ c.localViews, c.discardable h.streamId = false ∧
      (∀ v ∈ receiveViolationsAt env0 c h p view, v.mandatory = false) ∧ decodeFrame h p = some f) :
    ReceiveAllowed env0 c h p (.accept f) := hex

theorem recv_step {c : Conn} {f : Frame} (hc : c.closed = false) (hm : c.magicReceived = true)
    (hp : parseHeader (encode f) = some (f.header, f.payload))
    (hl : f.payload.length = f.header.length)
    (ha : ReceiveAllowed env0 c f.header f.payload (.accept f)) :
    Conn.Step env0 c (.recv (encode f) (.accept f) []) (recvState c f) :=
  Conn.Step.recv hc hm hp hl ha rfl

theorem step0 : Conn.Step env0 s0 (.send fSettings) s1 :=
  .send ⟨by decide +kernel, by simp [SendCompressionValid, fSettings, Frame.fragment]⟩

theorem step1 : Conn.Step env0 s1 (.recv (encode fSettings) (.accept fSettings) []) s2 :=
  recv_step (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (receiveAllowed_accept_of (by decide +kernel))

theorem step2 : Conn.Step env0 s2 (.send fAck) s3 :=
  .send ⟨by decide +kernel, by simp [SendCompressionValid, fAck, Frame.fragment]⟩

theorem step3 : Conn.Step env0 s3 (.recv (encode fPing) (.accept fPing) []) s4 :=
  recv_step (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (receiveAllowed_accept_of (by decide +kernel))

theorem step4 : Conn.Step env0 s4 (.send fPong) s5 :=
  .send ⟨by decide +kernel, by simp [SendCompressionValid, fPong, Frame.fragment]⟩

theorem step5 : Conn.Step env0 s5 (.recv (encode fAck) (.accept fAck) []) s6 :=
  recv_step (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (receiveAllowed_accept_of (by decide +kernel))

/-- Staying connected: a peer-saw signal on stream 0, which is idle, changes
nothing. -/
theorem idle_step (c : Conn) (hc : c.closed = false) (hs : c.streams.state 0 = .idle) :
    Conn.Step env0 c (.peerSaw 0) c := by
  have e : { c with streams := c.streams.markPeerSaw 0 } = c := by
    simp only [Streams.markPeerSaw, hs]
  have := Conn.Step.peerSaw (env := env0) (c := c) 0 hc
  rwa [e] at this

def state : Nat → Conn
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | 4 => s4
  | 5 => s5
  | _ => s6

def event : Nat → Event
  | 0 => .send fSettings
  | 1 => .recv (encode fSettings) (.accept fSettings) []
  | 2 => .send fAck
  | 3 => .recv (encode fPing) (.accept fPing) []
  | 4 => .send fPong
  | 5 => .recv (encode fAck) (.accept fAck) []
  | _ => .peerSaw 0

/-- The run: every step allowed. -/
def run : Conn.Run where
  role := .client
  limits := L0
  state := state
  event := event
  env := fun _ => env0
  start := rfl
  step := fun i => match i with
    | 0 => step0
    | 1 => step1
    | 2 => step2
    | 3 => step3
    | 4 => step4
    | 5 => step5
    | _ + 6 => idle_step s6 (by decide +kernel) (by decide +kernel)

/-! ## Counting replies -/

theorem sumBelow_mono (g : Nat → Nat) : ∀ {i j : Nat}, i ≤ j → sumBelow g i ≤ sumBelow g j
  | i, 0, h => by rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | i, j + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h | h
    · have := sumBelow_mono g (Nat.le_of_lt_succ h)
      simp only [sumBelow]
      omega
    · rw [h]; exact Nat.le_refl _

theorem sumBelow_const (g : Nat → Nat) (n : Nat) (hz : ∀ k, n ≤ k → g k = 0) :
    ∀ i, sumBelow g i ≤ sumBelow g n := by
  intro i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    by_cases hi : n ≤ i
    · simp only [sumBelow, hz i hi, Nat.add_zero]
      exact ih
    · exact sumBelow_mono g (by omega)

theorem event_late (k : Nat) (hk : 6 ≤ k) : event k = .peerSaw 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 6 := ⟨k - 6, by omega⟩
  rfl

theorem received_le (q : Frame → Bool) (i : Nat) : run.received q i ≤ run.received q 6 := by
  apply sumBelow_const
  intro k hk
  show (match (event k).accepted with | some f => if q f then 1 else 0 | none => 0) = 0
  rw [event_late k hk]
  rfl

theorem received_settings : run.received Frame.owesSettingsAck 6 = 1 := by decide +kernel
theorem sent_settingsAck : run.sent Frame.isSettingsAck 6 = 1 := by decide +kernel

theorem ping_counts (payload : Bytes) :
    run.received (fun f => f == .ping false payload) 6 =
      run.sent (fun f => f == .ping true payload) 6 := by
  by_cases hp : pingData = payload
  · subst hp
    decide +kernel
  · simp only [Conn.Run.received, Conn.Run.sent, sumBelow, run, event, Event.accepted,
      Event.sentFrames, fSettings, fAck, fPing, fPong]
    simp [hp]

/-- §6.5.3, §6.7: every owed reply is sent. -/
theorem run_repliesSent : run.RepliesSent := by
  refine ⟨fun i => ⟨6, ?_⟩, fun payload i => ⟨6, ?_⟩⟩
  · have := received_le Frame.owesSettingsAck i
    rw [received_settings] at this
    rw [sent_settingsAck]
    exact this
  · have := received_le (fun f => f == .ping false payload) i
    rw [ping_counts] at this
    exact this

theorem state_late (k : Nat) (hk : 6 ≤ k) : state k = s6 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 6 := ⟨k - 6, by omega⟩
  rfl

/-- §4.3: the run never has a field block in progress. -/
theorem run_noBlock (i : Nat) : (run.state i).sendBlock = none := by
  show (state i).sendBlock = none
  match i with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | n + 6 => show s6.sendBlock = none; decide +kernel

/-- Satisfiable: the run conforms. -/
theorem run_conforms : run.Conforms :=
  ⟨run_repliesSent, fun i h => absurd (run_noBlock i) (by rw [Option.isSome_iff_ne_none] at h; exact h)⟩

/-- The run does real work: it accepts the server's SETTINGS, a PING, and the
acknowledgement of its own SETTINGS, and sends its SETTINGS, a SETTINGS ACK
and the PING reply. -/
example : (run.event 1).accepted = some fSettings ∧ (run.event 3).accepted = some fPing ∧
    (run.event 5).accepted = some fAck ∧ (run.event 4).sentFrames = [fPong] ∧
    (run.event 2).sentFrames = [fAck] := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Reading promptly (§5.2.2) -/

/-- The receive buffer holding exactly what the run reads, as it reads it. -/
def buffer : run.Buffer where
  arrived i := run.readBefore (i + 1)
  grows i := ⟨(run.event (i + 1)).readOctets, rfl⟩
  readArrived _ := List.prefix_refl _

/-- §5.2.2: whenever a frame is available the run reads it at once. -/
theorem run_readsPromptly : run.ReadsPromptly buffer := by
  intro i hav
  refine ⟨i, Nat.le_refl _, ?_⟩
  intro hr
  have hu : buffer.unread i = [] := by
    show (run.readBefore (i + 1)).drop (run.readBefore i).length = []
    simp [Conn.Run.readBefore, hr]
  rcases hav with ⟨-, h⟩ | ⟨-, h⟩
  · rw [hu] at h
    exact absurd h (by decide)
  · rw [hu] at h
    exact absurd h (by decide)

/-! ## The do-nothing behaviour fails -/

def silentState : Nat → Conn
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | _ => s4

def silentEvent : Nat → Event
  | 0 => .send fSettings
  | 1 => .recv (encode fSettings) (.accept fSettings) []
  | 2 => .send fAck
  | 3 => .recv (encode fPing) (.accept fPing) []
  | _ => .peerSaw 0

/-- The same client, every step allowed, that never answers the PING. -/
def silentRun : Conn.Run where
  role := .client
  limits := L0
  state := silentState
  event := silentEvent
  env := fun _ => env0
  start := rfl
  step := fun i => match i with
    | 0 => step0
    | 1 => step1
    | 2 => step2
    | 3 => step3
    | _ + 4 => idle_step s4 (by decide +kernel) (by decide +kernel)

theorem silent_sent_zero (j : Nat) : silentRun.sent (fun f => f == .ping true pingData) j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show silentRun.sent _ j + ((silentEvent j).sentFrames.filter _).length = 0
    rw [ih]
    match j with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | 2 => decide +kernel
    | 3 => decide +kernel
    | n + 4 => rfl

/-- §6.7: a receiver that accepts a PING and never answers it does not meet
the spec. -/
theorem silentRun_fails : ¬ silentRun.RepliesSent := by
  rintro ⟨-, h⟩
  obtain ⟨j, hj⟩ := h pingData 4
  rw [silent_sent_zero] at hj
  have : silentRun.received (fun f => f == .ping false pingData) 4 = 1 := by decide +kernel
  omega

/-! ## Writing: the octets of a sent frame -/

/-- §3.4, §4.1: the run's first frame, its preface SETTINGS, is emitted as the
client magic followed by the frame's encoding. -/
theorem s0_emits : Emits s0 (clientMagic ++ encode fSettings) :=
  ⟨fSettings, ⟨by decide +kernel, by simp [SendCompressionValid, fSettings, Frame.fragment]⟩,
    by decide +kernel⟩

/-- §4.1, §6.7: the PING answer, sent after the preface, is emitted as its
encoding alone. -/
theorem s4_emits : Emits s4 (encode fPong) :=
  ⟨fPong, ⟨by decide +kernel, by simp [SendCompressionValid, fPong, Frame.fragment]⟩,
    by decide +kernel⟩

/-- §4.1: every frame starts with its 9-octet header, so writing no octets
emits no frame: a writer that writes nothing for a frame it sends does not
meet `Emits`. -/
theorem silentWrite_refused (c : Conn) : ¬ Emits c [] := by
  rintro ⟨f, -, h⟩
  have := congrArg List.length h
  simp only [encode, encodeHeader, List.length_append, List.length_cons, List.length_nil] at this
  omega

end Http2.Properties.RunWitness
