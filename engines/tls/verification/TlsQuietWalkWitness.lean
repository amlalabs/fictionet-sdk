import TlsQuietWalk
import TlsQuicH3Example

/-! # A witness for `quiet_client_position` at a real walk (R6)

`h3Service` is a checked QUIC client walk that negotiates `h3`. Its position
8 holds the server's Finished and not the client's own (`clientState6`). Every
hypothesis of `quiet_client_position` is a fact of the service: `h3Supported`,
the client side, `zeroRtt = false`, and the position's own flags. No state
invariant is assumed (`h3_quiet_hypotheses`).

`h3_quiet_position` names the events: from position 8 the client reports its
two 1-RTT secrets and then hands QUIC its Finished at the Handshake level
(RFC 9001 sections 4.1.3 and 4.1.4), ending at `clientState7`, the walk's own
last state. `OwnEvents` asks that every secret the state holds is reported
before a message is sent, so the client 1-RTT secret, held from the server's
Finished on (RFC 8446 section 7.1), comes before the Finished here; the walk
itself reports it after. -/

namespace TlsEngine.QuicExample.H3

open HandshakeExample

/-- `quiet_client_position` applies at position 8 of `h3Service`. -/
theorem h3_quiet_hypotheses :
    ∃ events d, EventPath h3Codec certCrypto h3ClientConfig clientState6 events d ∧
      OwnEvents h3Codec certCrypto h3ClientConfig clientState6 (h3Events.take 8) events ∧
      QuietAfter h3ClientConfig (h3Events.take 8 ++ events) d ∧
      d.clientFinished = true ∧ d.failed = false ∧
      ∀ pre l m post, events = pre ++ .sent l m :: post → l ≠ .initial →
        ∃ s, QuicEvent.secret l true s ∈ h3Events.take 8 ++ pre := by
  have six := clientState6_is
  exact quiet_client_position h3Service h3Supported rfl rfl (p := 8) (c := clientState6) rfl
    ⟨six.2.2.2.2.2.2.1, six.2.2.2.2.2.1⟩ six.2.2.2.2.2.2.2.2.2.1

/-- The client's own events from position 8: its two 1-RTT secrets, then its
Finished at the Handshake level. -/
noncomputable def ownTail : List QuicEvent :=
  [.secret .oneRtt true clientState6.clientApplicationSecret,
   .secret .oneRtt false clientState6.serverApplicationSecret,
   .sent .handshake (.finished QuicExample.clientFin)]

/-- RFC 8446 sections 4.4.4 and 7.1: once the client holds the server's
Finished it reads no more Handshake records, so the server handshake secret
is erased; the client handshake secret stays for its own Finished. -/
theorem clientState6_handshake :
    clientState6.serverHandshakeSecret = [] ∧
      clientState6.clientHandshakeSecret = clientState2.clientHandshakeSecret := by
  obtain ⟨_, _, _, _, _, _, _, ch⟩ := clientState5_fields
  have p5 : clientState5.phase = .serverFinished := clientState5_is.1
  constructor <;>
    simp [clientState6, commitMessage, applyMessage, append, p5, installApplication, setTraffic,
      ch, h3ClientConfig, certQuicConfig, quicConfig, config]

/-- The client's Finished keeps the client application secret. -/
theorem clientState7_clientApplication :
    clientState7.clientApplicationSecret = clientState6.clientApplicationSecret := by
  have p6 : clientState6.phase = .clientStart := clientState6_is.1
  simp [clientState7, commitMessage, applyMessage, append, p6, setTraffic, h3ClientConfig,
    certQuicConfig, quicConfig, config]

/-- The walk's own Finished step, at index 9. -/
theorem finished_step :
    EventStep h3Codec certCrypto h3ClientConfig clientState6
      (.sent .handshake (.finished QuicExample.clientFin)) clientState7 := by
  obtain ⟨c, d, atC, atD, step⟩ := QuicTlsService.event_step h3Service (i := 9)
    (e := .sent .handshake (.finished QuicExample.clientFin)) (by simp [h3Service, h3Events])
  simp only [h3Service, h3States, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at atC atD
  subst atC atD
  exact step

/-- R6 with the events named: from position 8 of `h3Service`, the client
reports its 1-RTT secrets and sends its Finished at the Handshake level,
reaching the walk's last state `clientState7`, which has sent its Finished,
has not failed and owes QUIC nothing after the history. Each event is the
engine's own (`OwnEvents`), and the Handshake secret of the Finished's level
and direction is in the history before it (`keysFirst`). -/
theorem h3_quiet_position :
    EventPath h3Codec certCrypto h3ClientConfig clientState6 ownTail clientState7 ∧
      OwnEvents h3Codec certCrypto h3ClientConfig clientState6 (h3Events.take 8) ownTail ∧
      QuietAfter h3ClientConfig (h3Events.take 8 ++ ownTail) clientState7 ∧
      clientState7.clientFinished = true ∧ clientState7.failed = false ∧
      ∀ pre l m post, ownTail = pre ++ .sent l m :: post → l ≠ .initial →
        ∃ s, QuicEvent.secret l true s ∈ h3Events.take 8 ++ pre := by
  obtain ⟨_, ew, er, _, _, _, _, sa, ca, failed, _⟩ := clientState6_is
  obtain ⟨phase7, _, _, cf7, _, _⟩ := clientState7_is
  obtain ⟨sh7, ch7, sa7⟩ := clientState7_fields
  obtain ⟨sh6, ch6⟩ := clientState6_handshake
  have two := clientState2_secrets
  have reported : EventPath h3Codec certCrypto h3ClientConfig clientState6
      [.secret .oneRtt true clientState6.clientApplicationSecret,
       .secret .oneRtt false clientState6.serverApplicationSecret] clientState6 :=
    .cons (EventStep.secret (by simp [levelSecret, ca]))
      (.cons (EventStep.secret (by simp [levelSecret, sa])) (.nil _))
  have path : EventPath h3Codec certCrypto h3ClientConfig clientState6 ownTail clientState7 :=
    reported.append (.cons finished_step (.nil _))
  refine ⟨path, ⟨?_, ?_, ?_⟩, ⟨fun _ connected => absurd phase7 connected, ?_⟩, cf7,
    by rw [clientState7, commit_failed]; exact failed, ?_⟩
  · intro ev mem
    simp only [ownTail, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> trivial
  · intro ev mem l f s eq
    subst eq
    simp only [ownTail, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with h | h | h <;> simp_all [h3Events]
  · intro pre l m post eq
    rcases pre with _ | ⟨a, _ | ⟨b, _ | ⟨x, rest⟩⟩⟩ <;> simp [ownTail] at eq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq
    refine ⟨clientState6, reported, fun level fromClient s held => ?_⟩
    cases level <;> cases fromClient <;>
      simp [levelSecret, ew, er, sh6, ch6, two.2] at held <;>
      obtain ⟨_, rfl⟩ := held <;> simp [h3Events]
  · intro level fromClient s held
    cases level <;> cases fromClient <;>
      simp [levelSecret, clientState7_is.2.1, clientState7_is.2.2.1, sh7, ch7, sa7,
        clientState7_clientApplication] at held <;>
      obtain ⟨_, rfl⟩ := held <;> simp [ownTail]
  · intro pre l m post eq _
    rcases pre with _ | ⟨a, _ | ⟨b, _ | ⟨x, rest⟩⟩⟩ <;> simp [ownTail] at eq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq
    exact ⟨clientState2.clientHandshakeSecret, by simp [h3Events]⟩

#print axioms h3_quiet_hypotheses
#print axioms h3_quiet_position

end TlsEngine.QuicExample.H3
