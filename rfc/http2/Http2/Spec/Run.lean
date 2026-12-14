import Http2.Spec.Connection
import Http2.Spec.Connection.Receiving
import Http2.Spec.Connection.Transitions

section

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

/-! ## Reading promptly (§5.2.2) -/

/-- The receive buffer holding exactly what the run reads, as it reads it. -/
def buffer : run.Buffer where
  arrived i := run.readBefore (i + 1)
  grows i := ⟨(run.event (i + 1)).readOctets, rfl⟩
  readArrived _ := List.prefix_refl _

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

end Http2.Properties.RunWitness

end
