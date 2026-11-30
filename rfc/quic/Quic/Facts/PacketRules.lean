import Quic.Facts.Core
import Quic.Spec.PacketRules

section

namespace QuicSpec
/- RFC 9000 §12.3, verbatim:

   The packet number is an integer in the range 0 to 2^62-1.  This
   number is used in determining the cryptographic nonce for packet
   protection.  Each endpoint maintains a separate packet number for
   sending and receiving.
-/
theorem decoded_number_bound
    (decoded : Decoded rc P suite hpKey aead wire p pt full gen opened) : full < 2 ^ 62 := by
  obtain ⟨_, _, _, _, _, _, _, bounded, _⟩ := decoded
  exact bounded

/- RFC 9000 §8.2.1, verbatim:

   Unlike other cases where datagrams are expanded, endpoints MUST NOT
   discard datagrams that appear to be too small when they contain
   PATH_CHALLENGE or PATH_RESPONSE.
-/
/-- 8.2.1: "Unlike other cases where datagrams are expanded, endpoints MUST
NOT discard datagrams that appear to be too small when they contain
PATH_CHALLENGE or PATH_RESPONSE." The only datagram size rule in
`RecvAllowed` is the 14.1 rule for Initial packets, and PATH_CHALLENGE and
PATH_RESPONSE are never permitted in Initial packets (12.4, `Frame.pkts`).
So for every packet that is not an Initial, the datagram length does not
change whether discarding it is allowed. -/
theorem discard_ignores_datagram_len (rc : RecvConn) (n : Nat) (gcm : AesGcm128) (P : HpPrims)
    (suite : Aead) (hpKey : HpKeys) (aead : AeadOpen) (st : RecvState)
    (dcidSeq : Option Nat) (wire : Bytes) (h : ¬ ∃ v, longTypeOf? wire = some (v, .initial)) :
    RecvAllowed { rc with datagramLen := n } gcm P suite hpKey aead st dcidSeq wire .discard ↔
      RecvAllowed rc gcm P suite hpKey aead st dcidSeq wire .discard := by
  have hm : MustDiscardHeader { rc with datagramLen := n } gcm wire ↔ MustDiscardHeader rc gcm wire := by
    simp only [MustDiscardHeader, h, false_and, and_false, false_or]
    exact Iff.rfl
  simp only [RecvAllowed, RecvOutcomeOk, RecvOutcomeExact, MustTreatAsReset, IntegrityCrossed, AuthFails, hm]
  exact Iff.rfl

/- RFC 8999 §6, verbatim:

   After the Source Connection ID field, the Version Negotiation packet
   contains a list of Supported Version fields, each identifying a
   version that the endpoint sending the packet supports.  A Version
   Negotiation packet contains no other fields.  An endpoint MUST ignore
   a packet that contains no Supported Version fields or contains a
   truncated Supported Version value.
-/
/-- RFC 8999 section 6: a Version Negotiation packet with no Supported
Version field is ignored, whatever else holds: a client that supports one
version may not abandon its attempt on it. -/
theorem vn_without_versions_discarded {role : Role} {processedAny : Prop}
    {selected : Version} {supported : Version → Prop} {dcidMatches : Bytes → Prop}
    {firstDcid wire : Bytes}
    {outcome : VnOutcome}
    (empty : ∀ p, VnDecode wire p → ∃ unused dcid scid, p = .versionNegotiation unused dcid scid [])
    (allowed : VnRecvAllowed role processedAny selected supported dcidMatches
      firstDcid wire outcome) :
    outcome = .discard := by
  cases outcome with
  | discard => rfl
  | abandon =>
      obtain ⟨_, p, reading, keep, _⟩ := allowed
      obtain ⟨_, _, _, rfl⟩ := empty p reading
      exact absurd (.inl rfl) keep
  | negotiate =>
      obtain ⟨_, p, reading, keep, _⟩ := allowed
      obtain ⟨_, _, _, rfl⟩ := empty p reading
      exact absurd (.inl rfl) keep

/-- RFC 9000 6.2: "A client that supports only this version of QUIC MUST
abandon the current connection attempt if it receives a Version Negotiation
packet, with the following two exceptions": a client whose only supported
version is the one it selected, receiving a Version Negotiation packet it
may not discard, can only abandon. -/
theorem vn_single_version_abandons {processedAny : Prop} {selected : Version}
    {dcidMatches : Bytes → Prop} {firstDcid wire : Bytes} {outcome : VnOutcome}
    (allowed : VnRecvAllowed .client processedAny selected (fun v => v = selected) dcidMatches
      firstDcid wire outcome)
    (decodes : ∃ p, VnDecode wire p)
    (kept : ∀ p, VnDecode wire p → ¬ VnMustDiscard processedAny selected dcidMatches firstDcid p) :
    outcome = .abandon := by
  have unlisted : ∀ p, ¬ VnMustDiscard processedAny selected dcidMatches firstDcid p →
      ¬ VnListsSupported (fun v => v = selected) p := by
    intro p keep listed
    cases p with
    | versionNegotiation unused dcid scid versions =>
      obtain ⟨v, rfl, m⟩ := listed
      exact keep (.inr (.inr (.inl m)))
    | _ => exact listed
  cases outcome with
  | abandon => rfl
  | discard =>
    rcases allowed with server | nodec | ⟨p, reading, must⟩
    · cases server
    · exfalso
      exact nodec decodes
    · exact absurd must (kept p reading)
  | negotiate =>
    obtain ⟨_, p, _, keep, listed⟩ := allowed
    exact absurd listed (unlisted p keep)

/- RFC 9001 §6.3, verbatim:

   Endpoints responding to an apparent key update MUST NOT generate a
   timing side-channel signal that might indicate that the Key Phase bit
   was invalid (see Section 9.5).  Endpoints can use randomized packet
   protection keys in place of discarded keys when key updates are not
   yet permitted.  Using randomized keys ensures that attempting to
   remove packet protection does not result in timing variations, and
   results in packets with an invalid Key Phase bit being rejected.
-/
/-- RFC 9001 6.3: under `SideChannelFree`, a 1-RTT packet that fails with
the current Key Phase bit and one that fails with the other bit cost the
same to reject, so the cost does not say whether the bit was valid. -/
theorem key_phase_cost_same {cost : ProtectionCost} {gcm : AesGcm128} {P : HpPrims}
    {suite : Aead} {hpKey : HpKeys} {aead : AeadOpen}
    (free : SideChannelFree cost gcm P suite hpKey aead)
    {rc : RecvConn} {current other : Bytes} (length : current.length = other.length)
    (short : ¬ IsLong current) (shortOther : ¬ IsLong other)
    (fails : OpeningFails rc gcm P suite hpKey aead current)
    (failsOther : OpeningFails rc gcm P suite hpKey aead other) :
    cost.opening rc current = cost.opening rc other :=
  free.1 rc current other .oneRtt length (.inl ⟨short, rfl⟩) (.inl ⟨shortOther, rfl⟩) fails failsOther

/- RFC 9000 §10.3, verbatim:

   The resulting minimum size of 21 bytes does not guarantee that a
   Stateless Reset is difficult to distinguish from other packets if the
   recipient requires the use of a connection ID.  To achieve that end,
   the endpoint SHOULD ensure that all packets it sends are at least 22
   bytes longer than the minimum connection ID length that it requests
   the peer to include in its packets, adding PADDING frames as
   necessary.  This ensures that any Stateless Reset sent by the peer is
   indistinguishable from a valid packet sent to the endpoint.  An
   endpoint that sends a Stateless Reset in response to a packet that is
   43 bytes or shorter SHOULD send a Stateless Reset that is one byte
   shorter than the packet it responds to.

   Endpoints MUST discard packets that are too small to be valid QUIC
   packets.  To give an example, with the set of AEAD functions defined
   in [QUIC-TLS], short header packets that are smaller than 21 bytes
   are never valid.
-/
theorem short_trigger_gets_no_reset {unassociated loopState : Prop} {trigger token dg : Bytes}
    (short : trigger.length ≤ 21)
    (sent : StatelessResetSendRecommended unassociated loopState trigger token dg) : False := by
  obtain ⟨⟨_, ⟨_, least, _⟩, _⟩, size⟩ := sent
  have := size (by omega)
  omega

end QuicSpec

end
