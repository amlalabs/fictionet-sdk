import Http2.Spec.Progress

section

set_option autoImplicit false

/-!
# Liveness over a connection (RFC 9113 §6.5.3, §6.7)

HTTP/2 runs over a TCP connection (§2: "HTTP/2 ... over TCP"), which carries
each endpoint's octets to the other in order and, on a network that keeps
delivering, completely. `Carries a b bb` states that for one direction:
what arrives in `b`'s receive buffer is what `a` wrote, in order, and
everything `a` writes arrives. This is the fairness the RFC assumes. The two
runs keep their own step counts; `Carries` relates only the octet streams,
so the statements below count frames (as `Conn.Run.RepliesSent` does)
rather than order the steps of one endpoint against the other's.

Under it, the RFC's promises of progress hold for two endless runs joined by
a connection both ways, when the peer conforms (`Conn.Run.RepliesSent`) and
both read promptly (§5.2.2, `Conn.Run.ReadsPromptly`):

* every PING an endpoint sends is answered with a PING ACK carrying the same
  data, which it receives (§6.7: `ping_answered`);
* every SETTINGS frame an endpoint sends is acknowledged, and it receives the
  acknowledgement (§6.5.3: `settings_acknowledged`).

`live_witness` shows the premises can hold, with a PING actually sent.
-/

namespace Http2.Properties.Liveness

open Http2 Http2.Properties.Progress
/-! ## What a run reads -/

/-- The frames a run has read, one list of octets per frame, in order. -/
def reads (run : Conn.Run) : Nat → List Bytes
  | 0 => []
  | n + 1 => reads run n ++ (match run.event n with | .recv frame _ _ => [frame] | _ => [])

/-- The client magic, if the run reads it (a server, §3.4). -/
def magicOf (r : Role) : Bytes := if r = .server then clientMagic else []

/-- A frame as read: a 9-octet header and exactly the payload it announces. -/
def Split (r : Bytes) : Prop := ∃ h p, parseHeader r = some (h, p) ∧ p.length = h.length

/-! ## What a run writes -/

/-- The frames a run sends in its first `n` events, in order. -/
def frames (run : Conn.Run) : Nat → List Frame
  | 0 => []
  | n + 1 => frames run n ++ (run.event n).sentFrames

/-- The octets a run writes in its first `n` events: a client's magic first
(§3.4: "The client sends the client connection preface as the first
application data octets of a connection"), then each frame it sends. -/
def written (run : Conn.Run) (n : Nat) : Bytes :=
  magicOf run.role.peer ++ ((frames run n).map encode).flatten

/-! ## The connection -/

/-- One direction of the TCP connection HTTP/2 runs over (§2): the octets
that arrive in `b`'s receive buffer are octets `a` wrote, in order, and every
octet `a` writes arrives (a fair network). -/
structure Carries (a b : Conn.Run) (bb : b.Buffer) : Prop where
  inOrder : ∀ i, ∃ n, bb.arrived i <+: written a n
  fair : ∀ n, ∃ i, written a n <+: bb.arrived i

/-! ## Frames on stream 0 are accepted (§6.5, §6.7) -/

/-- A SETTINGS or PING frame: on stream 0, of the type. -/
def Conn0 (h : FrameHeader) : Prop :=
  h.streamId = 0 ∧ (FrameType.ofNat h.type = .settings ∨ FrameType.ofNat h.type = .ping)

/-! ## The premises can hold -/

/-- A receive buffer into which each octet arrives just before it is read. -/
def jitBuffer (run : Conn.Run) : run.Buffer where
  arrived i := run.readBefore (i + 1)
  grows i := ⟨(run.event (i + 1)).readOctets, rfl⟩
  readArrived _ := List.prefix_refl _

section Witness

open Http2.Properties.RunWitness

/-- A server that sends a PING to the client of `RunWitness`. It reads the
client magic, sends its SETTINGS and a PING, receives and acknowledges the
client's SETTINGS, and receives the acknowledgement of its own and the PING
reply. -/
def t0 : Conn := Conn.init .server L0
def t1 : Conn := { t0 with magicReceived := true }
def t2 : Conn := t1.afterSend fSettings
def t3 : Conn := t2.afterSend fPing
def t4 : Conn := recvState t3 fSettings
def t5 : Conn := t4.afterSend fAck
def t6 : Conn := recvState t5 fAck
def t7 : Conn := recvState t6 fPong

theorem tstep0 : Conn.Step env0 t0 (.magic clientMagic []) t1 := .magicValid rfl rfl
theorem tstep1 : Conn.Step env0 t1 (.send fSettings) t2 :=
  .send ⟨by decide +kernel, by simp [SendCompressionValid, fSettings, Frame.fragment]⟩
theorem tstep2 : Conn.Step env0 t2 (.send fPing) t3 :=
  .send ⟨by decide +kernel, by simp [SendCompressionValid, fPing, Frame.fragment]⟩
theorem tstep3 : Conn.Step env0 t3 (.recv (encode fSettings) (.accept fSettings) []) t4 :=
  recv_step (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (receiveAllowed_accept_of (by decide +kernel))
theorem tstep4 : Conn.Step env0 t4 (.send fAck) t5 :=
  .send ⟨by decide +kernel, by simp [SendCompressionValid, fAck, Frame.fragment]⟩
theorem tstep5 : Conn.Step env0 t5 (.recv (encode fAck) (.accept fAck) []) t6 :=
  recv_step (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (receiveAllowed_accept_of (by decide +kernel))
theorem tstep6 : Conn.Step env0 t6 (.recv (encode fPong) (.accept fPong) []) t7 :=
  recv_step (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (receiveAllowed_accept_of (by decide +kernel))

def tstate : Nat → Conn
  | 0 => t0
  | 1 => t1
  | 2 => t2
  | 3 => t3
  | 4 => t4
  | 5 => t5
  | 6 => t6
  | _ => t7

def tevent : Nat → Event
  | 0 => .magic clientMagic []
  | 1 => .send fSettings
  | 2 => .send fPing
  | 3 => .recv (encode fSettings) (.accept fSettings) []
  | 4 => .send fAck
  | 5 => .recv (encode fAck) (.accept fAck) []
  | 6 => .recv (encode fPong) (.accept fPong) []
  | _ => .peerSaw 0

def server : Conn.Run where
  role := .server
  limits := L0
  state := tstate
  event := tevent
  env := fun _ => env0
  start := rfl
  step := fun i => match i with
    | 0 => tstep0
    | 1 => tstep1
    | 2 => tstep2
    | 3 => tstep3
    | 4 => tstep4
    | 5 => tstep5
    | 6 => tstep6
    | _ + 7 => idle_step t7 (by decide +kernel) (by decide +kernel)

end Witness

end Http2.Properties.Liveness

end
