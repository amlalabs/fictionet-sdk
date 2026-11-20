import QuicConnProtocol
import QuicConnProgress
import QuicPacketEngineSpec

/-! # The connection engine against the protocol's state rules

`QuicPacketEngineSpec` states the RFC's rules on packets and frames over its
own contexts (`QuicSpec.RecvConn`, `QuicSpec.VnMustDiscard`,
`QuicSpec.IntegWithin`, ...). `QuicConnEngineSpec` states the connection
engine over `Machine`. This file states that the engine's rules are the
protocol's, rule by rule, as the refinement obligations of the connection
engine. `QuicConnProtocol` holds the wire-grammar half (frames and packet
numbers).

| RFC | Protocol rule | Engine rule | Statement |
| --- | --- | --- | --- |
| 9001 6.6 | `QuicSpec.IntegWithin` | `ExceedsIntegrity`, `AuthenticationLimit` | `exceeds_integrity_iff`, `integrity_refines` |
| 9001 6.6 | `QuicSpec.ConfWithin` | `ExceedsConfidentiality` | `exceeds_confidentiality_iff` |
| 9001 6.6 | one count of failed packets, `QuicSpec.RecvConn.authFailures` | `Machine.authFailures`, `Step.forged`, `Step.integrityLimit` | `FailureCountRefines` |
| 8999 6; 9000 6.2; 9368 2.1, 4 | `QuicSpec.VnMustDiscard` | `VersionIgnored` | `VersionNegotiationRefines`, `version_negotiation_refines` |
| 9000 12.2 | `QuicSpec.OnePacketPerLevel` | `SendOk.onePerLevel` | `OneLevelRefines` |
| 9000 8.2.1 | `QuicSpec.OnePathChallenge` | `SendOk.oneChallenge` | `one_challenge_refines` |
-/

namespace QuicConnSpec

/-- The protocol's name for each AEAD of the connection engine. -/
def protocolAead : Aead → QuicSpec.Aead
  | .aes128Gcm => .aes128gcm
  | .aes256Gcm => .aes256gcm
  | .chacha20Poly1305 => .chacha20poly1305
  | .aes128Ccm => .aes128ccm

/-- RFC 9001 section 6.6 and Appendix B: the engine's integrity limit is the
protocol's. -/
theorem exceeds_integrity_iff (small : Bool) (aead : Aead) (n : Nat) :
    ExceedsIntegrity small aead n ↔ ¬ QuicSpec.IntegWithin (protocolAead aead) small n := by
  cases aead <;> cases small <;>
    simp [ExceedsIntegrity, QuicSpec.IntegWithin, QuicSpec.AtMostHalfPow, protocolAead]

/-- RFC 9001 section 6.6 and Appendix B: the engine's confidentiality limit
is the protocol's. -/
theorem exceeds_confidentiality_iff (small : Bool) (aead : Aead) (n : Nat) :
    ExceedsConfidentiality small aead n ↔ ¬ QuicSpec.ConfWithin (protocolAead aead) small n := by
  cases aead <;> cases small <;>
    simp [ExceedsConfidentiality, QuicSpec.ConfWithin, QuicSpec.AtMostHalfPow, protocolAead]

/-- RFC 9001 section 6.6: the engine closes with AEAD_LIMIT_REACHED exactly
when one more failure takes the connection's count past the protocol's
integrity limit for the selected AEAD. -/
theorem integrity_refines (s : Machine) :
    AuthenticationLimit s ↔
      ¬ QuicSpec.IntegWithin (protocolAead s.aead) s.config.smallPackets (s.authFailures + 1) :=
  exceeds_integrity_iff _ _ _

/-- RFC 9001 section 6.6: "endpoints MUST count the number of received
packets that fail authentication during the lifetime of a connection ...
across all keys". Every step leaves the count where it was or adds one, adds
one exactly on a routable packet that fails authentication at a live
connection, and no step lowers or resets it. This is the protocol's
`RecvConn.authFailures` accounting (`QuicSpec.CoalescedChecks`). -/
def FailureCountRefines : Prop :=
  ∀ s event out t, Step s event out t →
    (t.authFailures = s.authFailures ∨ t.authFailures = s.authFailures + 1) ∧
    (∀ p, event = .packet p → Live s.phase → Routable s p → p.authenticated = false →
      t.authFailures = s.authFailures + 1 ∧
      (¬ QuicSpec.IntegWithin (protocolAead s.aead) s.config.smallPackets (s.authFailures + 1) →
        t.phase = .closing ∧ t.closeError = .aeadLimit))

/-- RFC 8999 section 6; RFC 9000 section 6.2; RFC 9368 sections 2.1 and 4: at
a client in its handshake, for a Version Negotiation packet whose connection
IDs pass the protocol's echo checks, the engine ignores the packet exactly
when the protocol says it must be discarded. `processedAny` is the engine's
record of a processed packet, a processed Retry or an attempt that already
acted on Version Negotiation. -/
def VersionNegotiationRefines : Prop :=
  ∀ (s : Machine) (selected : QuicSpec.Version) (dcidMatches : QuicSpec.Bytes → Prop)
    (firstDcid dcid scid : QuicSpec.Bytes) (unused : Nat) (versions : List Nat),
    s.role = .client → s.phase = .handshaking → selected.wire = s.config.originalVersion →
    dcidMatches dcid → scid = firstDcid →
    (VersionIgnored s versions ↔
      QuicSpec.VnMustDiscard
        (s.authenticated = true ∨ s.retryId ≠ none ∨ s.config.actedOnVn ≠ none)
        selected dcidMatches firstDcid (.versionNegotiation unused dcid scid versions))

theorem version_negotiation_refines : VersionNegotiationRefines := by
  intro s selected dcidMatches firstDcid dcid scid unused versions client phase wire ids echo
  simp only [VersionIgnored, QuicSpec.VnMustDiscard, client, phase, wire, true_and]
  constructor
  · rintro (empty | ignored)
    · exact .inl empty
    · by_cases auth : s.authenticated = true
      · exact .inr (.inl (.inl auth))
      · by_cases retry : s.retryId = none
        · by_cases acted : s.config.actedOnVn = none
          · by_cases listed : s.config.originalVersion ∈ versions
            · exact .inr (.inr (.inl listed))
            · exact absurd ⟨by simpa using auth, retry, acted, listed⟩ ignored
          · exact .inr (.inl (.inr (.inr acted)))
        · exact .inr (.inl (.inr (.inl retry)))
  · rintro (empty | processed | listed | unmatched | changed)
    · exact .inl empty
    · refine .inr fun ⟨auth, retry, acted, _⟩ => ?_
      rcases processed with yes | no | no
      · rw [auth] at yes; cases yes
      · exact no retry
      · exact no acted
    · exact .inr fun ⟨_, _, _, absent⟩ => absent listed
    · exact absurd ids unmatched
    · exact absurd echo changed

/-- RFC 9000 section 12.2: the engine's datagram holds at most one packet of
each number space, which is the protocol's `OnePacketPerLevel` for the 1-RTT,
Handshake and Initial packets it sends (it sends no 0-RTT). -/
def OneLevelRefines : Prop :=
  ∀ s, Reachable s → (s.datagram.map (·.space)).Nodup

/-- RFC 9000 section 8.2.1: a packet the engine may send carries at most one
PATH_CHALLENGE frame, as the protocol's `OnePathChallenge` asks of the frames
it maps to. -/
theorem one_challenge_refines {s : Machine} {space : Space} {number after bytes : Nat}
    {header : Header} {frames : List Frame}
    (ok : SendOk s space number after bytes header frames) :
    (frames.filter fun f => match f with | .pathChallenge _ => true | _ => false).length ≤ 1 :=
  ok.oneChallenge

#print axioms exceeds_integrity_iff
#print axioms exceeds_confidentiality_iff
#print axioms integrity_refines
#print axioms version_negotiation_refines
#print axioms one_challenge_refines

end QuicConnSpec
