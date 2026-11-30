import Tls.Facts.CertificateValidation
import Tls.Facts.RuntimeStop
import Tls.Spec.ConnectionRun

section

/-!
# A connection owes on the wire what its runtime trace owes

`ConnectionOk` (`TlsConnectionRun`) is the wire run of a connection
(`ConnectionRunOk`, with the messages sent after the last read) joined to
the runtime trace of the same execution, which must meet `RuntimeStopOk`.

* `connectionOk_owes_nothing`: an endpoint that has not closed stops only
  where the messages of its wire run, sent and received, reach a handshake
  progress in which it owes no message (`HandshakeProgress.Owes`), and only
  if nothing in its runtime trace failed.
* `owing_closes`: an endpoint whose wire run reaches a progress in which
  it owes the next message has closed its write side.
* Doing nothing does not meet it: a server that has received a ClientHello
  on the wire and sent nothing must have closed
  (`silentServer_closes`); a server that sent its ServerHello and nothing
  after it must have closed (`serverAfterHello_closes`); a client that has
  received the server Finished and sent nothing after it must have closed
  (`clientAfterServerFinished_closes`). Each holds for every wire run and
  runtime trace, with any inputs.
* `rejecting_closes`: an endpoint whose last read record was rejected has
  closed (6.2).
-/

namespace Tls
namespace ConnectionStop

open RuntimeStop

/-- The duty of `RuntimeStopOk`, read on the wire run: while the endpoint
has not closed its write side, nothing failed and the wire run's messages
reach a progress in which it owes nothing. -/
theorem connectionOk_owes_nothing {env : HandshakeEnvironment} {client : ClientPolicy}
    {serverFor : Bool → ServerPolicy} {ages : Nat → Nat} {policy : ReceivePolicy}
    {fromServer transportContinues : Bool} {rc : ReadCrypto}
    {encrypt : TrafficKey → Bytes → Bytes → Bytes → Bytes} {iv : TrafficKey → Bytes}
    {run : List ReceiveFrame} {after : List SendEv} {afterMessages : List HandshakeEvent}
    {tr : List RuntimeStep} {gen : SecureRandom} {validation : CertificateValidation}
    {schedule : ScheduleInputs} {validated : Option ReferenceIdentifier}
    (h : ConnectionOk env client serverFor ages policy fromServer transportContinues rc encrypt iv
      run after afterMessages tr gen validation schedule validated)
    (open_ : ∀ step ∈ tr, step.event ≠ .closeWrite) :
    (∀ step ∈ tr, ¬ step.event.Fails) ∧
    ∀ s, HandshakeHistory (receiveRunHistory run ++ afterMessages) s → ¬ s.Owes (!fromServer) := by
  obtain ⟨_, hist, _, _, stop⟩ := h
  refine ⟨fun step mem fails => stop ⟨open_, .inl ⟨step, mem, fails⟩⟩, fun s hs ho => ?_⟩
  rw [← hist] at hs
  exact stop ⟨open_, .inr ⟨s, hs, ho⟩⟩

/-- An endpoint whose wire run reaches a progress in which it owes the next
message has closed its write side: it cannot stop owing. -/
theorem owing_closes {env : HandshakeEnvironment} {client : ClientPolicy}
    {serverFor : Bool → ServerPolicy} {ages : Nat → Nat} {policy : ReceivePolicy}
    {fromServer transportContinues : Bool} {rc : ReadCrypto}
    {encrypt : TrafficKey → Bytes → Bytes → Bytes → Bytes} {iv : TrafficKey → Bytes}
    {run : List ReceiveFrame} {after : List SendEv} {afterMessages : List HandshakeEvent}
    {tr : List RuntimeStep} {gen : SecureRandom} {validation : CertificateValidation}
    {schedule : ScheduleInputs} {validated : Option ReferenceIdentifier} {s : HandshakeProgress}
    (h : ConnectionOk env client serverFor ages policy fromServer transportContinues rc encrypt iv
      run after afterMessages tr gen validation schedule validated)
    (hs : HandshakeHistory (receiveRunHistory run ++ afterMessages) s)
    (ho : s.Owes (!fromServer)) :
    ∃ step ∈ tr, step.event = .closeWrite :=
  Classical.byContradiction fun hc =>
    (connectionOk_owes_nothing h fun step mem he => hc ⟨step, mem, he⟩).2 s hs ho

/-- RFC 8446 4.1.1, 4.1.3: a server whose wire run holds only the
ClientHello it received has closed its write side. -/
theorem silentServer_closes {env : HandshakeEnvironment} {client : ClientPolicy}
    {serverFor : Bool → ServerPolicy} {ages : Nat → Nat} {policy : ReceivePolicy}
    {transportContinues : Bool} {rc : ReadCrypto}
    {encrypt : TrafficKey → Bytes → Bytes → Bytes → Bytes} {iv : TrafficKey → Bytes}
    {run : List ReceiveFrame} {after : List SendEv} {afterMessages : List HandshakeEvent}
    {tr : List RuntimeStep} {gen : SecureRandom} {validation : CertificateValidation}
    {schedule : ScheduleInputs} {validated : Option ReferenceIdentifier} {ch : ClientHello}
    (h : ConnectionOk env client serverFor ages policy false transportContinues rc encrypt iv
      run after afterMessages tr gen validation schedule validated)
    (wire : receiveRunHistory run ++ afterMessages = [⟨false, .clientHello ch⟩]) :
    ∃ step ∈ tr, step.event = .closeWrite := by
  obtain ⟨post, hp⟩ : ∃ post : Bool, (post = true ↔ HasExt ch.exts ExtType.postHandshakeAuth) := by
    by_cases hx : HasExt ch.exts ExtType.postHandshakeAuth
    · exact ⟨true, by simp [hx]⟩
    · exact ⟨false, by simp [hx]⟩
  have hs := HandshakeHistory.step [] {} _ ⟨false, .clientHello ch⟩ .start
    (.clientHello {} ch post rfl hp)
  rw [← wire] at hs
  exact owing_closes h hs (by simp [HandshakeProgress.Owes])

/-- RFC 8446 4.3.1: a server whose wire run ends with the ServerHello it
sent (not a HelloRetryRequest) has closed its write side: it owes
EncryptedExtensions "immediately after the ServerHello message". -/
theorem serverAfterHello_closes {env : HandshakeEnvironment} {client : ClientPolicy}
    {serverFor : Bool → ServerPolicy} {ages : Nat → Nat} {policy : ReceivePolicy}
    {transportContinues : Bool} {rc : ReadCrypto}
    {encrypt : TrafficKey → Bytes → Bytes → Bytes → Bytes} {iv : TrafficKey → Bytes}
    {run : List ReceiveFrame} {after : List SendEv} {afterMessages : List HandshakeEvent}
    {tr : List RuntimeStep} {gen : SecureRandom} {validation : CertificateValidation}
    {schedule : ScheduleInputs} {validated : Option ReferenceIdentifier}
    {before : List HandshakeEvent} {sh : ServerHello}
    (h : ConnectionOk env client serverFor ages policy false transportContinues rc encrypt iv
      run after afterMessages tr gen validation schedule validated)
    (wire : receiveRunHistory run ++ afterMessages = before ++ [⟨true, .serverHello sh⟩])
    (notRetry : ¬ sh.IsRetry) :
    ∃ step ∈ tr, step.event = .closeWrite := by
  obtain ⟨_, ⟨s, hs⟩, _⟩ := h.2.2.2.1
  rw [h.2.1, wire] at hs
  rcases history_inv hs with ⟨he, _⟩ | ⟨h', e, s₀, eq, _, hn⟩
  · exact absurd he (by simp)
  · obtain ⟨rfl, he⟩ := List.append_inj' eq rfl
    simp only [List.cons.injEq, and_true] at he
    subst he
    rw [← wire] at hs
    refine owing_closes h hs ?_
    cases hn with
    | retry _ _ _ hr => exact absurd hr notRetry
    | serverHello => simp [HandshakeProgress.Owes]

/-- RFC 8446 4.4.2 "A Finished message MUST be sent regardless": a client
whose wire run ends with the server Finished it received has closed its
write side. -/
theorem clientAfterServerFinished_closes {env : HandshakeEnvironment} {client : ClientPolicy}
    {serverFor : Bool → ServerPolicy} {ages : Nat → Nat} {policy : ReceivePolicy}
    {transportContinues : Bool} {rc : ReadCrypto}
    {encrypt : TrafficKey → Bytes → Bytes → Bytes → Bytes} {iv : TrafficKey → Bytes}
    {run : List ReceiveFrame} {after : List SendEv} {afterMessages : List HandshakeEvent}
    {tr : List RuntimeStep} {gen : SecureRandom} {validation : CertificateValidation}
    {schedule : ScheduleInputs} {validated : Option ReferenceIdentifier}
    {before : List HandshakeEvent} {v : Bytes}
    (h : ConnectionOk env client serverFor ages policy true transportContinues rc encrypt iv
      run after afterMessages tr gen validation schedule validated)
    (wire : receiveRunHistory run ++ afterMessages = before ++ [⟨true, .finished v⟩]) :
    ∃ step ∈ tr, step.event = .closeWrite := by
  obtain ⟨_, ⟨s, hs⟩, _⟩ := h.2.2.2.1
  rw [h.2.1, wire] at hs
  rcases history_inv hs with ⟨he, _⟩ | ⟨h', e, s₀, eq, _, hn⟩
  · exact absurd he (by simp)
  · obtain ⟨rfl, he⟩ := List.append_inj' eq rfl
    simp only [List.cons.injEq, and_true] at he
    subst he
    rw [← wire] at hs
    refine owing_closes h hs ?_
    cases hn with
    | serverFinished =>
      have hst : s₀.afterServerFinished = .endOfEarlyData ∨
          s₀.afterServerFinished = .clientCertificate ∨
          s₀.afterServerFinished = .clientFinished := by
        unfold HandshakeProgress.afterServerFinished
        split
        · exact .inl rfl
        · split
          · exact .inr (.inl rfl)
          · exact .inr (.inr rfl)
      rcases hst with hst | hst | hst <;> simp [HandshakeProgress.Owes, hst]

/-- RFC 8446 6.2: an endpoint whose last read record was rejected has
closed its write side: the rejection is a failure, and after a failure the
endpoint owes the close. -/
theorem rejecting_closes {env : HandshakeEnvironment} {client : ClientPolicy}
    {serverFor : Bool → ServerPolicy} {ages : Nat → Nat} {policy : ReceivePolicy}
    {fromServer transportContinues : Bool} {rc : ReadCrypto}
    {encrypt : TrafficKey → Bytes → Bytes → Bytes → Bytes} {iv : TrafficKey → Bytes}
    {run : List ReceiveFrame} {after : List SendEv} {afterMessages : List HandshakeEvent}
    {tr : List RuntimeStep} {gen : SecureRandom} {validation : CertificateValidation}
    {schedule : ScheduleInputs} {validated : Option ReferenceIdentifier} {f : ReceiveFrame}
    (h : ConnectionOk env client serverFor ages policy fromServer transportContinues rc encrypt iv
      run after afterMessages tr gen validation schedule validated)
    (last : run.getLast? = some f) (rejected : f.outcome = .close ∨ ∃ a, f.outcome = .reject a) :
    ∃ step ∈ tr, step.event = .closeWrite := by
  obtain ⟨step, mem, fails⟩ := h.2.2.1 f last rejected
  exact Classical.byContradiction fun hc =>
    (connectionOk_owes_nothing h fun s m he => hc ⟨s, m, he⟩).1 step mem fails

end ConnectionStop
end Tls

end
