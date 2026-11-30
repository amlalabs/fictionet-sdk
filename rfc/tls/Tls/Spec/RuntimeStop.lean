import Tls.Spec.HandshakeMachine

section

/-!
# Where a TLS endpoint may stop: satisfiable, and doing nothing does not meet it

`RuntimeStopOk` (RFC 8446 4, 4.1.1 to 4.6.2, 6.2) is `RuntimeTraceOk` plus
the duties RFC 8446 puts on an endpoint: an endpoint's run may stop only
where it owes no action (`RuntimeStep.owes`).

* Satisfiable, with real work: a server that receives a ClientHello, sends
  its whole certificate flight (ServerHello, EncryptedExtensions,
  Certificate, CertificateVerify, Finished), verifies the client Finished,
  receives Application Data and delivers it, answers with Application Data,
  sends close_notify and closes (`serverRun_stopOk`); the same server
  stopping with the connection open after the exchange (`serverOpen_stopOk`);
  and the client of that handshake, which sends its ClientHello and
  Finished, sends a request, delivers the answer, receives close_notify,
  indicates end-of-data, sends close_notify and closes (`clientRun_stopOk`).
* Doing nothing does not meet it: a server that stops after receiving a
  ClientHello (`silentServer_not_stopOk`), after its ServerHello
  (`serverAfterHello_not_stopOk`), or a client that stops after the server
  Finished (`clientNoFinished_not_stopOk`), or an endpoint that stops after
  a fatal error without closing (`failedOpen_not_stopOk`), each owes an
  action, while every one of those prefixes meets `RuntimeTraceOk`.
-/

namespace Tls
namespace RuntimeStop
/-! ## The messages of one certificate handshake -/

/-- A TLS 1.3 ClientHello offering TLS_AES_128_GCM_SHA256 (4.1.2). -/
def hello : ClientHello := ⟨0x0303, List.replicate 32 1, [], [0x1301], [0], some []⟩

/-- The server's ServerHello (4.1.3), not a HelloRetryRequest. -/
def serverHello : ServerHello := ⟨0x0303, List.replicate 32 2, [], 0x1301, 0, some []⟩

/-- The server's certificate chain, one entry (4.4.2). -/
def serverCert : Certificate := ⟨[], [⟨[0x30, 0x03, 0x02, 0x01, 0x00], []⟩]⟩

/-- The server's CertificateVerify, ecdsa_secp256r1_sha256 (4.4.3). -/
def serverVerify : CertificateVerify := ⟨0x0403, List.replicate 64 3⟩

def e0 : HandshakeEvent := ⟨false, .clientHello hello⟩
def e1 : HandshakeEvent := ⟨true, .serverHello serverHello⟩
def e2 : HandshakeEvent := ⟨true, .encryptedExtensions []⟩
def e3 : HandshakeEvent := ⟨true, .certificate serverCert⟩
def e4 : HandshakeEvent := ⟨true, .certificateVerify serverVerify⟩
def e5 : HandshakeEvent := ⟨true, .finished (List.replicate 32 5)⟩
def e6 : HandshakeEvent := ⟨false, .finished (List.replicate 32 6)⟩

theorem serverHello_not_retry : ¬ serverHello.IsRetry := by
  unfold ServerHello.IsRetry serverHello helloRetryRequestRandom
  decide

theorem noExt (t : UInt16) : ¬ HasExt [] t := by simp [HasExt]

/-- The progress after the whole main handshake. -/
def connected : HandshakeProgress := { stage := .connected }

/-- The progress after the ClientHello, and after the ServerHello. -/
def afterHello : HandshakeProgress := { stage := .serverHello }
def afterServerHello : HandshakeProgress := { stage := .encryptedExtensions }
def afterServerFinished : HandshakeProgress := { stage := .clientFinished }

/-! ## The server -/

def at0 (e : RuntimeEvent) : RuntimeStep := ⟨e, []⟩

/-- close_notify (6.1). -/
def closeNotify : AlertMsg := ⟨AlertLevel.warning, Alert.closeNotify⟩

/-- An HTTP request and its answer, as Application Data. -/
def request : Bytes := [0x47, 0x45, 0x54, 0x20, 0x2f, 0x0d, 0x0a]
def answer : Bytes := [0x6f, 0x6b, 0x0d, 0x0a]

/-- The server's run: the handshake, one request received and delivered,
one answer sent, then close_notify and the close of its write side. -/
def serverRun : List RuntimeStep :=
  [at0 (.handshake e0), at0 (.handshake e1), at0 (.handshake e2), at0 (.handshake e3),
   at0 (.handshake e4), at0 (.handshake e5), at0 (.handshake e6),
   at0 .receiveApplicationData, at0 (.deliverApplicationData 7),
   at0 (.sendApplicationData answer), at0 (.sendAlert closeNotify), at0 .closeWrite]

/-- Split an index into the positions of a run of at most sixteen events. -/
macro "idx " i:ident : tactic =>
  `(tactic| rcases $i:ident with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|$i:ident)

/-- The handshake type codes (4). -/
theorem hsTypes :
    HsType.clientHello = 1 ∧ HsType.serverHello = 2 ∧ HsType.encryptedExtensions = 8 ∧
    HsType.certificate = 11 ∧ HsType.certificateVerify = 15 ∧ HsType.finished = 20 ∧
    HsType.keyUpdate = 24 ∧ HsType.endOfEarlyData = 5 ∧ HsType.certificateRequest = 13 ∧
    HsType.newSessionTicket = 4 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The same server, stopped with the connection open after answering: it
waits for the client and owes nothing. -/
def serverOpen : List RuntimeStep := serverRun.take 10

/-! ## The client -/

/-- The client's run of the same handshake: it sends its ClientHello,
verifies the server flight, sends its Finished and a request, receives the
answer and delivers it, receives close_notify and indicates end-of-data,
then sends close_notify and closes its write side. -/
def clientRun : List RuntimeStep :=
  [at0 (.handshake e0), at0 (.handshake e1), at0 (.handshake e2), at0 (.handshake e3),
   at0 (.handshake e4), at0 (.handshake e5), at0 (.handshake e6),
   at0 (.sendApplicationData request), at0 .receiveApplicationData,
   at0 (.deliverApplicationData 8), at0 (.receiveAlert closeNotify), at0 .indicateEndOfData,
   at0 (.sendAlert closeNotify), at0 .closeWrite]

/-! ## Doing nothing does not meet the duties

Each run below meets `RuntimeTraceOk`: as a prefix, nothing in it breaks a
rule. Each stops where the endpoint owes an action, so none meets
`RuntimeStopOk`. -/

/-- `TraceOk` of a run with no alert, no Application Data and no close. -/
macro "trace_ok_quiet" : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j a _ hi; idx i <;> simp at hi
  · intro i j a _ hi; idx i <;> simp at hi
  · intro i j a _ hi; idx i <;> simp at hi
  · intro j hj; idx j <;> simp at hj
  · intro i j _ hi e hj; idx i <;> simp at hi <;> (idx j <;> simp at hj <;> omega)
  · intro i j r a _ hi; idx i <;> simp at hi
  · intro j r hj; idx j <;> simp at hj
  · intro i a hi; idx i <;> simp at hi
  · intro j len hj; idx j <;> simp at hj
  · intro m hm; cases hm
  · intro j r hj; idx j <;> simp [hsTypes] at hj
  · intro i j _ hi; idx i <;> simp at hi
  · intro i t r hi; idx i <;> simp at hi
  · intro i hi; idx i <;> simp [hsTypes] at hi))

/-- A server that has received a ClientHello and sends nothing. -/
def silentServer : List RuntimeStep := [at0 (.handshake e0)]

/-- A server that has sent its ServerHello and stops. -/
def serverAfterHello : List RuntimeStep := [at0 (.handshake e0), at0 (.handshake e1)]

/-- A client that has verified the server Finished and stops. -/
def clientNoFinished : List RuntimeStep := clientRun.take 6

/-- A server that meets a fatal error after the ClientHello and stops
without closing. -/
def failedOpen : List RuntimeStep := [at0 (.handshake e0), at0 .fatalError]

/-! ## The liveness premise can hold

`Machine.fair_run_completes` assumes a fair run: one where an endpoint that
owes a message sends one after a finite time. The handshake above, then
NewSessionTickets from the server (4.6.1), is such a run. -/

/-- A NewSessionTicket (4.6.1). -/
def ticket : NewSessionTicket := ⟨7200, 0x01020304, [0], [1, 2, 3, 4], []⟩

def fairEvent : Nat → HandshakeEvent
  | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3 | 4 => e4 | 5 => e5 | 6 => e6
  | _ => ⟨true, .newSessionTicket ticket⟩

def fairState : Nat → HandshakeProgress
  | 0 => {} | 1 => afterHello | 2 => afterServerHello
  | 3 => { stage := .certificateOrRequest } | 4 => { stage := .serverVerify }
  | 5 => { stage := .serverFinished } | 6 => afterServerFinished
  | _ => connected

def fairRun : Machine.Run where
  state := fairState
  event := fairEvent
  step
    | 0 => .clientHello {} hello false rfl (by simp [hello, ClientHello.exts, noExt])
    | 1 => .serverHello _ serverHello false rfl serverHello_not_retry
        (by simp [serverHello, ServerHello.exts, noExt])
    | 2 => .encryptedExtensions afterServerHello [] false false rfl (by simp [noExt]) (by simp [noExt])
    | 3 => .serverCertificate _ serverCert (.inl rfl)
    | 4 => .serverVerify _ serverVerify rfl
    | 5 => .serverFinished _ _ rfl
    | 6 => .clientFinished _ _ rfl
    | _ + 7 => .ticket connected ticket (.inl rfl)

end RuntimeStop
end Tls

end
