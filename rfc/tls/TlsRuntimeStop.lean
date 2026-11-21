import TlsProtoSpec
import TlsHandshakeMachine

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

/-! ## The handshake order is deterministic -/

theorem bool_of_iff {p q : Bool} {P : Prop} (hp : p = true ↔ P) (hq : q = true ↔ P) : p = q := by
  cases p <;> cases q <;> simp_all

/-- One message moves the progress to one state. -/
theorem next_det {s a b : HandshakeProgress} {e : HandshakeEvent}
    (ha : HandshakeProgress.Next s e a) (hb : HandshakeProgress.Next s e b) : a = b := by
  cases ha <;> cases hb <;> simp_all
  case clientHello.clientHello =>
    rename_i p₁ h₁ p₂ _ h₂; exact bool_of_iff h₁ h₂
  case serverHello.serverHello =>
    rename_i p₁ h₁ p₂ _ _ h₂; exact bool_of_iff h₁ h₂
  case encryptedExtensions.encryptedExtensions =>
    rename_i e₁ q₁ he₁ hq₁ e₂ q₂ _ he₂ hq₂
    exact ⟨bool_of_iff he₁ he₂, bool_of_iff hq₁ hq₂⟩
  case postFinished.postFinished =>
    rename_i o₁ h₁ o₂ _ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₁] at h₂ <;> cases h₂ <;> rfl

theorem history_inv {h : List HandshakeEvent} {a : HandshakeProgress} (H : HandshakeHistory h a) :
    (h = [] ∧ a = {}) ∨
      ∃ h' e s, h = h' ++ [e] ∧ HandshakeHistory h' s ∧ HandshakeProgress.Next s e a := by
  cases H with
  | start => exact .inl ⟨rfl, rfl⟩
  | step h' s _ e hh hn => exact .inr ⟨h', e, s, rfl, hh, hn⟩

/-- The progress a message history reaches is unique. -/
theorem history_det {h : List HandshakeEvent} {a b : HandshakeProgress}
    (ha : HandshakeHistory h a) (hb : HandshakeHistory h b) : a = b := by
  induction ha generalizing b with
  | start =>
    rcases history_inv hb with ⟨_, rfl⟩ | ⟨h', e, _, eq, _, _⟩
    · rfl
    · exact absurd eq.symm (by simp)
  | step h₁ s₁ n₁ e₁ _ hn₁ ih =>
    rcases history_inv hb with ⟨eq, _⟩ | ⟨h₂, e₂, s₂, eq, hh₂, hn₂⟩
    · exact absurd eq (by simp)
    · obtain ⟨rfl, he⟩ := List.append_inj' eq rfl
      cases he
      cases ih hh₂
      exact next_det hn₁ hn₂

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

theorem hist0 : HandshakeHistory [e0] afterHello :=
  .step [] {} _ e0 .start (.clientHello {} hello false rfl (by simp [hello, ClientHello.exts, noExt]))

theorem hist1 : HandshakeHistory [e0, e1] afterServerHello :=
  .step [e0] _ _ e1 hist0
    (.serverHello _ serverHello false rfl serverHello_not_retry
      (by simp [serverHello, ServerHello.exts, noExt]))

theorem hist5 : HandshakeHistory [e0, e1, e2, e3, e4, e5] afterServerFinished := by
  have h2 := HandshakeHistory.step [e0, e1] _ _ e2 hist1
    (.encryptedExtensions afterServerHello [] false false rfl (by simp [noExt]) (by simp [noExt]))
  have h3 := HandshakeHistory.step _ _ _ e3 h2 (.serverCertificate _ serverCert (.inl rfl))
  have h4 := HandshakeHistory.step _ _ _ e4 h3 (.serverVerify _ serverVerify rfl)
  exact HandshakeHistory.step _ _ _ e5 h4 (.serverFinished _ _ rfl)

theorem hist6 : HandshakeHistory [e0, e1, e2, e3, e4, e5, e6] connected :=
  .step _ _ _ e6 hist5 (.clientFinished _ _ rfl)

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

theorem serverRun_history : runtimeHistory serverRun = [e0, e1, e2, e3, e4, e5, e6] := rfl

theorem serverRun_wire : runtimeWireEvents true serverRun =
    [.recvHandshake HsType.clientHello none, .sendHandshake HsType.serverHello none,
     .sendHandshake HsType.encryptedExtensions none, .sendHandshake HsType.certificate none,
     .sendHandshake HsType.certificateVerify none, .sendHandshake HsType.finished none,
     .recvHandshake HsType.finished none, .recvApplicationData, .deliver 7,
     .sendApplicationData answer.length, .sendAlert closeNotify, .closeWrite] := rfl

/-- Split an index into the positions of a run of at most sixteen events. -/
macro "idx " i:ident : tactic =>
  `(tactic| rcases $i:ident with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|$i:ident)

/-- The handshake type codes (4). -/
theorem hsTypes :
    HsType.clientHello = 1 ∧ HsType.serverHello = 2 ∧ HsType.encryptedExtensions = 8 ∧
    HsType.certificate = 11 ∧ HsType.certificateVerify = 15 ∧ HsType.finished = 20 ∧
    HsType.keyUpdate = 24 ∧ HsType.endOfEarlyData = 5 ∧ HsType.certificateRequest = 13 ∧
    HsType.newSessionTicket = 4 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem closeNotify_not_error : ¬ Alert.IsError closeNotify.description := by
  simp [closeNotify, Alert.IsError, Alert.IsClosure]

theorem closeNotify_sendOk : AlertSendOk closeNotify := by
  refine ⟨fun h => ?_, .inl rfl⟩
  simp [closeNotify, Alert.ListedInErrorSection] at h
  revert h; decide

theorem serverWire_ok : TraceOk false none (runtimeWireEvents true serverRun) := by
  rw [serverRun_wire]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j a hij hi herr e hj
    idx i <;> simp at hi
    subst hi; exact absurd herr closeNotify_not_error
  · intro i j a hij hi
    idx i <;> simp at hi
  · intro i j a hij hi _ e hj
    idx i <;> simp at hi
    idx j <;> simp at hj <;> first | omega | (subst hj; simp [Ev.IsSend])
  · intro j hj
    idx j <;> simp at hj
    exact .inr ⟨10, closeNotify, by omega, .inl ⟨rfl, .inl rfl⟩⟩
  · intro i j hij hi
    idx i <;> simp at hi
  · intro i j r a hij hi
    idx i <;> simp at hi
  · intro j r hj
    idx j <;> simp at hj
    subst hj; exact ⟨by omega, rfl⟩
  · intro i a hi
    idx i <;> simp at hi
    subst hi; exact closeNotify_sendOk
  · intro j len hj
    idx j <;> simp at hj
    exact .inl ⟨5, by omega, rfl⟩
  · intro m hm; cases hm
  · intro j r hj
    idx j <;> simp [hsTypes] at hj
  · intro i j hij hi
    idx i <;> simp at hi
  · intro i t r hi
    idx i <;> simp at hi
  · intro i hi
    idx i <;> simp [hsTypes] at hi

theorem serverRun_traceOk (transportContinues : Bool) (client : ClientPolicy) :
    RuntimeTraceOk true transportContinues client serverRun := by
  refine ⟨?_, ⟨_, by rw [serverRun_history]; exact hist6⟩, false, none, ?_, fun _ => rfl,
    by simp, serverWire_ok⟩
  · intro i step h
    idx i <;> simp [serverRun] at h <;> subst h <;>
      simp [serverRun, at0, e0, e1, e2, e3, e4, e5, e6, RuntimeEvent.Fails]
  · simp

/-- The server run may stop where it ends: it has closed its write side. -/
theorem serverRun_stopOk (transportContinues : Bool) (client : ClientPolicy) :
    RuntimeStopOk true transportContinues client serverRun :=
  ⟨serverRun_traceOk transportContinues client, fun ⟨open_, _⟩ =>
    open_ (at0 .closeWrite) (by simp [serverRun]) rfl⟩

/-- The same server, stopped with the connection open after answering: it
waits for the client and owes nothing. -/
def serverOpen : List RuntimeStep := serverRun.take 10

theorem serverOpen_wire : runtimeWireEvents true serverOpen =
    [.recvHandshake HsType.clientHello none, .sendHandshake HsType.serverHello none,
     .sendHandshake HsType.encryptedExtensions none, .sendHandshake HsType.certificate none,
     .sendHandshake HsType.certificateVerify none, .sendHandshake HsType.finished none,
     .recvHandshake HsType.finished none, .recvApplicationData, .deliver 7,
     .sendApplicationData answer.length] := rfl

theorem serverOpen_traceOk (transportContinues : Bool) (client : ClientPolicy) :
    RuntimeTraceOk true transportContinues client serverOpen := by
  refine ⟨?_, ⟨_, by exact hist6⟩, false, none, by simp, fun _ => rfl, by simp, ?_⟩
  · intro i step h
    idx i <;> simp [serverOpen, serverRun] at h <;> subst h <;>
      simp [serverOpen, serverRun, at0, e0, e1, e2, e3, e4, e5, e6, RuntimeEvent.Fails]
  · rw [serverOpen_wire]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j a _ hi
      idx i <;> simp at hi
    · intro i j a _ hi
      idx i <;> simp at hi
    · intro i j a _ hi
      idx i <;> simp at hi
    · intro j hj
      idx j <;> simp at hj
    · intro i j _ hi
      idx i <;> simp at hi
    · intro i j r a _ hi
      idx i <;> simp at hi
    · intro j r hj
      idx j <;> simp at hj
      subst hj; exact ⟨by omega, rfl⟩
    · intro i a hi
      idx i <;> simp at hi
    · intro j len hj
      idx j <;> simp at hj
      exact .inl ⟨5, by omega, rfl⟩
    · intro m hm; cases hm
    · intro j r hj
      idx j <;> simp [hsTypes] at hj
    · intro i j _ hi
      idx i <;> simp at hi
    · intro i t r hi
      idx i <;> simp at hi
    · intro i hi
      idx i <;> simp [hsTypes] at hi

theorem serverOpen_not_owes : ¬ RuntimeStep.owes true serverOpen := by
  rintro ⟨_, ⟨step, mem, fails⟩ | ⟨s, hs, ho⟩⟩
  · simp [serverOpen, serverRun, at0] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [RuntimeEvent.Fails] at fails
  · cases history_det hs hist6
    simp [HandshakeProgress.Owes, connected] at ho

theorem serverOpen_stopOk (transportContinues : Bool) (client : ClientPolicy) :
    RuntimeStopOk true transportContinues client serverOpen :=
  ⟨serverOpen_traceOk transportContinues client, serverOpen_not_owes⟩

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

theorem clientRun_history : runtimeHistory clientRun = [e0, e1, e2, e3, e4, e5, e6] := rfl

theorem clientRun_wire : runtimeWireEvents false clientRun =
    [.sendHandshake HsType.clientHello none, .recvHandshake HsType.serverHello none,
     .recvHandshake HsType.encryptedExtensions none, .recvHandshake HsType.certificate none,
     .recvHandshake HsType.certificateVerify none, .recvHandshake HsType.finished none,
     .sendHandshake HsType.finished none, .sendApplicationData request.length,
     .recvApplicationData, .deliver 8, .recvAlert closeNotify, .sendAlert closeNotify,
     .closeWrite] := rfl

theorem clientWire_ok : TraceOk false none (runtimeWireEvents false clientRun) := by
  rw [clientRun_wire]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j a hij hi herr e hj
    idx i <;> simp at hi
    subst hi; exact absurd herr closeNotify_not_error
  · intro i j a hij hi herr e hj
    idx i <;> simp at hi
    subst hi; exact absurd herr closeNotify_not_error
  · intro i j a hij hi _ e hj
    idx i <;> simp at hi
    idx j <;> simp at hj <;> first | omega | (subst hj; simp [Ev.IsSend])
  · intro j hj
    idx j <;> simp at hj
    exact .inr ⟨11, closeNotify, by omega, .inl ⟨rfl, .inl rfl⟩⟩
  · intro i j hij hi
    idx i <;> simp at hi
  · intro i j r a hij hi _ hj
    idx i <;> simp at hi
    idx j <;> simp at hj
    omega
  · intro j r hj
    idx j <;> simp at hj
    subst hj; exact ⟨by omega, rfl⟩
  · intro i a hi
    idx i <;> simp at hi
    subst hi; exact closeNotify_sendOk
  · intro j len hj
    idx j <;> simp at hj
    exact .inl ⟨6, by omega, rfl⟩
  · intro m hm; cases hm
  · intro j r hj
    idx j <;> simp [hsTypes] at hj
  · intro i j hij hi
    idx i <;> simp at hi
  · intro i t r hi
    idx i <;> simp at hi
  · intro i hi
    idx i <;> simp [hsTypes] at hi

theorem clientRun_traceOk (transportContinues : Bool) (client : ClientPolicy) :
    RuntimeTraceOk false transportContinues client clientRun := by
  refine ⟨?_, ⟨_, by rw [clientRun_history]; exact hist6⟩, false, none, ?_, fun _ => rfl,
    by simp, clientWire_ok⟩
  · intro i step h
    idx i <;> simp [clientRun] at h <;> subst h <;>
      simp [clientRun, at0, e0, e1, e2, e3, e4, e5, e6, RuntimeEvent.Fails, closeNotify,
        runtimeHistory]
  · rw [clientRun_history]
    simp [historyClientHellos, e0, e1, e2, e3, e4, e5, e6, hello, ClientHello.exts, noExt]

/-- The client run may stop where it ends: it has closed its write side. -/
theorem clientRun_stopOk (transportContinues : Bool) (client : ClientPolicy) :
    RuntimeStopOk false transportContinues client clientRun :=
  ⟨clientRun_traceOk transportContinues client, fun ⟨open_, _⟩ =>
    open_ (at0 .closeWrite) (by simp [clientRun]) rfl⟩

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

theorem silentServer_traceOk (transportContinues : Bool) (client : ClientPolicy) :
    RuntimeTraceOk true transportContinues client silentServer := by
  refine ⟨?_, ⟨_, by exact hist0⟩, false, none, by simp, fun _ => rfl, by simp, ?_⟩
  · intro i step h
    idx i <;> simp [silentServer] at h
    subst h; simp [silentServer, at0, e0, RuntimeEvent.Fails]
  · show TraceOk false none [.recvHandshake HsType.clientHello none]
    trace_ok_quiet

/-- RFC 8446 4.1.1, 4.1.3: the server owes its ServerHello or
HelloRetryRequest (or an abort). -/
theorem silentServer_owes : RuntimeStep.owes true silentServer :=
  ⟨by simp [silentServer, at0], .inr ⟨afterHello, hist0, rfl⟩⟩

theorem silentServer_not_stopOk (transportContinues : Bool) (client : ClientPolicy) :
    ¬ RuntimeStopOk true transportContinues client silentServer :=
  fun h => h.2 silentServer_owes

/-- A server that has sent its ServerHello and stops. -/
def serverAfterHello : List RuntimeStep := [at0 (.handshake e0), at0 (.handshake e1)]

theorem serverAfterHello_traceOk (transportContinues : Bool) (client : ClientPolicy) :
    RuntimeTraceOk true transportContinues client serverAfterHello := by
  refine ⟨?_, ⟨_, by exact hist1⟩, false, none, by simp, fun _ => rfl, by simp, ?_⟩
  · intro i step h
    idx i <;> simp [serverAfterHello] at h <;> subst h <;>
      simp [serverAfterHello, at0, e0, e1, RuntimeEvent.Fails]
  · show TraceOk false none
      [.recvHandshake HsType.clientHello none, .sendHandshake HsType.serverHello none]
    trace_ok_quiet

/-- RFC 8446 4.3.1: the server owes EncryptedExtensions "immediately after
the ServerHello message". -/
theorem serverAfterHello_owes : RuntimeStep.owes true serverAfterHello :=
  ⟨by simp [serverAfterHello, at0], .inr ⟨afterServerHello, hist1, rfl⟩⟩

theorem serverAfterHello_not_stopOk (transportContinues : Bool) (client : ClientPolicy) :
    ¬ RuntimeStopOk true transportContinues client serverAfterHello :=
  fun h => h.2 serverAfterHello_owes

/-- A client that has verified the server Finished and stops. -/
def clientNoFinished : List RuntimeStep := clientRun.take 6

theorem clientNoFinished_traceOk (transportContinues : Bool) (client : ClientPolicy) :
    RuntimeTraceOk false transportContinues client clientNoFinished := by
  refine ⟨?_, ⟨_, by exact hist5⟩, false, none, ?_, fun _ => rfl, by simp, ?_⟩
  · intro i step h
    idx i <;> simp [clientNoFinished, clientRun] at h <;> subst h <;>
      simp [clientNoFinished, clientRun, at0, e0, e1, e2, e3, e4, e5, RuntimeEvent.Fails]
  · show (false = true ↔ _)
    simp [clientNoFinished, clientRun, at0, runtimeHistory, historyClientHellos, e0, e1, e2, e3,
      e4, e5, hello, ClientHello.exts, noExt]
  · show TraceOk false none
      [.sendHandshake HsType.clientHello none, .recvHandshake HsType.serverHello none,
       .recvHandshake HsType.encryptedExtensions none, .recvHandshake HsType.certificate none,
       .recvHandshake HsType.certificateVerify none, .recvHandshake HsType.finished none]
    trace_ok_quiet

/-- RFC 8446 4.4.2: "A Finished message MUST be sent regardless of whether
the Certificate message is empty"; the client owes its Finished. -/
theorem clientNoFinished_owes : RuntimeStep.owes false clientNoFinished :=
  ⟨by simp [clientNoFinished, clientRun, at0], .inr ⟨afterServerFinished, hist5, rfl⟩⟩

theorem clientNoFinished_not_stopOk (transportContinues : Bool) (client : ClientPolicy) :
    ¬ RuntimeStopOk false transportContinues client clientNoFinished :=
  fun h => h.2 clientNoFinished_owes

/-- A server that meets a fatal error after the ClientHello and stops
without closing. -/
def failedOpen : List RuntimeStep := [at0 (.handshake e0), at0 .fatalError]

theorem failedOpen_traceOk (transportContinues : Bool) (client : ClientPolicy) :
    RuntimeTraceOk true transportContinues client failedOpen := by
  refine ⟨?_, ⟨_, by exact hist0⟩, false, none, by simp, fun _ => rfl, by simp, ?_⟩
  · intro i step h
    idx i <;> simp [failedOpen] at h <;> subst h <;>
      simp [failedOpen, at0, e0, RuntimeEvent.Fails]
  · show TraceOk false none [.recvHandshake HsType.clientHello none, .fatalError]
    trace_ok_quiet

/-- RFC 8446 6.2: after a fatal error the endpoint "MUST close the
connection"; it owes the close. -/
theorem failedOpen_owes : RuntimeStep.owes true failedOpen :=
  ⟨by simp [failedOpen, at0], .inl ⟨at0 .fatalError, by simp [failedOpen], trivial⟩⟩

theorem failedOpen_not_stopOk (transportContinues : Bool) (client : ClientPolicy) :
    ¬ RuntimeStopOk true transportContinues client failedOpen :=
  fun h => h.2 failedOpen_owes

/-- RFC 8446 leaves when to connect to the application, and a server that
has received nothing has nothing to answer: the empty run may stop, for
either side. -/
theorem nil_stopOk (fromServer transportContinues : Bool) (client : ClientPolicy) :
    RuntimeStopOk fromServer transportContinues client [] := by
  refine ⟨⟨fun i step h => by simp at h, ⟨_, .start⟩, false, none, ?_, fun _ => rfl, by simp, ?_⟩, ?_⟩
  · simp [runtimeHistory, historyClientHellos]
  · show TraceOk false none []
    trace_ok_quiet
  · rintro ⟨_, ⟨step, mem, _⟩ | ⟨s, hs, ho⟩⟩
    · simp at mem
    · cases history_det hs .start
      cases fromServer <;> simp [HandshakeProgress.Owes] at ho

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

theorem fairRun_fair : fairRun.Fair := by
  intro n side ho
  match n with
  | 0 => simp [fairRun, fairState, HandshakeProgress.Owes] at ho
  | 1 => exact ⟨1, Nat.le_refl _, by simp [fairRun, fairState, afterHello, HandshakeProgress.Owes] at ho; subst ho; rfl⟩
  | 2 => exact ⟨2, Nat.le_refl _, by simp [fairRun, fairState, afterServerHello, HandshakeProgress.Owes] at ho; subst ho; rfl⟩
  | 3 => exact ⟨3, Nat.le_refl _, by simp [fairRun, fairState, HandshakeProgress.Owes] at ho; subst ho; rfl⟩
  | 4 => exact ⟨4, Nat.le_refl _, by simp [fairRun, fairState, HandshakeProgress.Owes] at ho; subst ho; rfl⟩
  | 5 => exact ⟨5, Nat.le_refl _, by simp [fairRun, fairState, HandshakeProgress.Owes] at ho; subst ho; rfl⟩
  | 6 => exact ⟨6, Nat.le_refl _, by simp [fairRun, fairState, afterServerFinished, HandshakeProgress.Owes] at ho; subst ho; rfl⟩
  | _ + 7 => simp [fairRun, fairState, connected, HandshakeProgress.Owes] at ho

theorem fairRun_connects : ∃ n, (fairRun.state n).stage = .connected :=
  Machine.fair_run_completes fairRun fairRun_fair

end RuntimeStop
end Tls
