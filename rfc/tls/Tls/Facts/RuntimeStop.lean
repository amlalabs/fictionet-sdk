import Tls.Facts.HandshakeMachine
import Tls.Spec.RuntimeStop

section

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

theorem serverRun_history : runtimeHistory serverRun = [e0, e1, e2, e3, e4, e5, e6] := rfl

theorem serverRun_wire : runtimeWireEvents true serverRun =
    [.recvHandshake HsType.clientHello none, .sendHandshake HsType.serverHello none,
     .sendHandshake HsType.encryptedExtensions none, .sendHandshake HsType.certificate none,
     .sendHandshake HsType.certificateVerify none, .sendHandshake HsType.finished none,
     .recvHandshake HsType.finished none, .recvApplicationData, .deliver 7,
     .sendApplicationData answer.length, .sendAlert closeNotify, .closeWrite] := rfl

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

end
