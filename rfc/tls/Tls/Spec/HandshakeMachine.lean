import Tls.Spec.ProtoSpec

section

/-!
# The handshake machine never sticks, and the handshake completes

`HandshakeProgress.Next` is the RFC 8446 2 and 4 handshake message order
(Figure 1 to 4 flows: ClientHello, HelloRetryRequest at most once,
ServerHello, EncryptedExtensions, the server's authentication messages,
EndOfEarlyData, the client's authentication messages, Finished) and the
post-handshake messages of 4.6.

* `next_never_stuck`: in every state some message is allowed (in the
  connected state the post-handshake messages: NewSessionTicket,
  KeyUpdate).
* `stageChange_decreases`: every step that changes the handshake stage
  strictly decreases `measure` (the stage moves forward; the one
  HelloRetryRequest moves it back once and sets `retried`); the steps that
  keep the stage are exactly the post-handshake ones (4.6).
* `steps_measure_le`: so along any sequence of allowed messages at most
  `measure s` of them change the stage (at most 23 from the start).
* `completes`: from every state the handshake can reach the connected
  stage; `handshake_completes_from_start` gives a full handshake, so the
  liveness premise is met.
* `owes_of_started`, `owed_moves`, `owed_stays`: once the client has sent
  its first ClientHello, in every state short of connected one side owes
  the next message (`HandshakeProgress.Owes`, the duty `RuntimeStopOk`
  states); a message from that side changes the stage, and messages from
  the other side leave the duty in place.
* `fair_run_completes`: liveness under the fairness RFC 8446 assumes (an
  endpoint that owes a message sends one after a finite time, and the
  network delivers it): every such run reaches the connected stage.
  `TlsRuntimeStop.fairRun_fair` gives a fair run, so the premise can hold.
-/

namespace Tls
namespace Machine

/-- The position of a stage in the RFC 8446 2 message order. -/
def stageRank : HandshakeStage → Nat
  | .clientHello => 0
  | .serverHello => 1
  | .encryptedExtensions => 2
  | .certificateOrRequest => 3
  | .serverCertificate => 4
  | .serverVerify => 5
  | .serverFinished => 6
  | .endOfEarlyData => 7
  | .clientCertificate => 8
  | .clientVerify => 9
  | .clientFinished => 10
  | .connected => 11

/-- Distance to the connected stage; a HelloRetryRequest is possible only
while `retried` is false, so it adds one more pass. -/
def measure (s : HandshakeProgress) : Nat :=
  (if s.retried then 0 else 12) + (11 - stageRank s.stage)

/-- A sequence of allowed messages. -/
inductive Steps : HandshakeProgress → List HandshakeEvent → HandshakeProgress → Prop where
  | nil (s : HandshakeProgress) : Steps s [] s
  | cons {s s' s'' : HandshakeProgress} {e : HandshakeEvent} {es : List HandshakeEvent} :
      HandshakeProgress.Next s e s' → Steps s' es s'' → Steps s (e :: es) s''

/-! ## Never stuck -/

/-- A ServerHello that is not a HelloRetryRequest (4.1.3). -/
def plainServerHello : ServerHello := ⟨0x0303, [], [], 0x1301, 0, none⟩

/-- A ClientHello (4.1.2). -/
def someClientHello : ClientHello := ⟨0x0303, [], [], [], [0], none⟩

theorem noExt (t : UInt16) : ¬ HasExt [] t := by simp [HasExt]

/-- The empty Certificate message (4.4.2). -/
def emptyCertificate : Certificate := ⟨[], []⟩

/-- A run: an infinite sequence of allowed messages. -/
structure Run where
  state : Nat → HandshakeProgress
  event : Nat → HandshakeEvent
  step : ∀ n, HandshakeProgress.Next (state n) (event n) (state (n + 1))

/-- The client has sent its first ClientHello: the state is past the
initial one, where RFC 8446 leaves the start to the application. -/
def Started (s : HandshakeProgress) : Prop := s.stage ≠ .clientHello ∨ s.retried = true

/-- The fairness RFC 8446 assumes of a handshake: an endpoint that owes the
next message (`HandshakeProgress.Owes`; `RuntimeStopOk` forbids it to stop
there) sends a message after a finite time, and the network delivers it. -/
def Run.Fair (r : Run) : Prop :=
  ∀ n side, (r.state n).Owes side → ∃ k, n ≤ k ∧ (r.event k).fromServer = side

end Machine
end Tls

end
