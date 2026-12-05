import Tls.Spec.SentRecords

section
namespace Tls

/-! ## Records -/

/- RFC text (verbatim):
RFC 8446 5.1:
   This document describes TLS 1.3, which uses the version 0x0304.  This
   version value is historical, deriving from the use of 0x0301 for
   TLS 1.0 and 0x0300 for SSL 3.0.  In order to maximize backward
   compatibility, a record containing an initial ClientHello SHOULD have
   version 0x0301 (reflecting TLS 1.0) and a record containing a second
   ClientHello or a ServerHello MUST have version 0x0303 (reflecting
   TLS 1.2).  When negotiating prior versions of TLS, endpoints follow
   the procedure and requirements provided in Appendix D.
-/
/-- §5.1: the unprotected records of a client's initial ClientHello carry
legacy_record_version 0x0301 (the records `SentRecordsWitnessOk` calls
`initialClientHello`). -/
def InitialHelloRecordShould (fromServer : Bool) (tr : List SendEv) (content : Nat → Bytes)
    (msgs : List Handshake) : Prop :=
  fromServer = false → ∀ j c wire (r : TLSPlaintext) m,
    tr[j]? = some (.record .plaintext c wire) → msgs.head? = some m →
    m.msgType = HsType.clientHello →
    (sentHandshakeBytes tr content j).length < (handshakeG.enc m).length →
    (∃ ms, c = .handshake ms) → tlsPlaintextG.Parses wire r →
    r.legacyRecordVersion = Version.tls10

/- No RFC rule: the plaintext octets a sender protected under key `k`. -/
def plaintextUnder (tr : List SendEv) (content : Nat → Bytes) (k : TrafficKey) : Nat :=
  ((List.range tr.length).filterMap fun j => match (tr[j]? : Option SendEv) with
    | some (SendEv.record key _ _) => if key = k then some (content j).length else none
    | _ => none).sum

/- RFC text (verbatim):
RFC 8446 5.5:
   There are cryptographic limits on the amount of plaintext which can
   be safely encrypted under a given set of keys.  [AEAD-LIMITS]
   provides an analysis of these limits under the assumption that the
   underlying primitive (AES or ChaCha20) has no weaknesses.
   Implementations SHOULD do a key update as described in Section 4.6.3
   prior to reaching these limits.

RFC 8446 5.5:
   For AES-GCM, up to 2^24.5 full-size records (about 24 million) may be
   encrypted on a given connection while keeping a safety margin of
   approximately 2^-57 for Authenticated Encryption (AE) security.  For
   ChaCha20/Poly1305, the record sequence number would wrap before the
   safety limit is reached.
-/
/-- §5.5: under an AES-GCM key, the sender updates the key before it has
protected the plaintext of 2^24.5 full-size (2^14-octet, §5.1) records:
the octets protected under one key are at most 2^24.5 · 2^14, stated as
their square at most 2^77. -/
def AesGcmKeyLimitShould (keySuite : TrafficKey → UInt16) (tr : List SendEv)
    (content : Nat → Bytes) : Prop :=
  ∀ k, k ≠ .plaintext →
    (keySuite k = Suite.aes128GcmSha256 ∨ keySuite k = Suite.aes256GcmSha384) →
    plaintextUnder tr content k * plaintextUnder tr content k ≤ 2 ^ 77

/- RFC text (verbatim):
RFC 8446 Appendix A.1:
   Note that with the transitions as shown above, clients may send
   alerts that derive from post-ServerHello messages in the clear or
   with the early data keys.  If clients need to send such alerts, they
   SHOULD first rekey to the handshake keys if possible.
-/
/-- Appendix A.1: after the ServerHello a client alert is never sent in the
clear, and uses the early key only while the server reads early data (it
accepted 0-RTT); otherwise the client has rekeyed to its handshake keys. -/
def ClientAlertRekeyShould (fromServer : Bool) (tr : List SendEv) : Prop :=
  fromServer = false →
    (∀ j wire, tr[j]? = some (.record .early .alert wire) →
      HappenedBefore tr j .recvServerHello →
      ∃ quic, HappenedBefore tr j (.recvEncryptedExtensions true quic)) ∧
    (∀ j wire, tr[j]? = some (.record .plaintext .alert wire) →
      ¬ HappenedBefore tr j .recvServerHello)

/- RFC text (verbatim):
RFC 8446 5.1:
   This document describes TLS 1.3, which uses the version 0x0304.  This
   version value is historical, deriving from the use of 0x0301 for
   TLS 1.0 and 0x0300 for SSL 3.0.  In order to maximize backward
   compatibility, a record containing an initial ClientHello SHOULD have
   version 0x0301 (reflecting TLS 1.0) and a record containing a second
   ClientHello or a ServerHello MUST have version 0x0303 (reflecting
   TLS 1.2).  When negotiating prior versions of TLS, endpoints follow
   the procedure and requirements provided in Appendix D.

RFC 8446 5.5:
   There are cryptographic limits on the amount of plaintext which can
   be safely encrypted under a given set of keys.  [AEAD-LIMITS]
   provides an analysis of these limits under the assumption that the
   underlying primitive (AES or ChaCha20) has no weaknesses.
   Implementations SHOULD do a key update as described in Section 4.6.3
   prior to reaching these limits.

RFC 8446 Appendix A.1:
   Note that with the transitions as shown above, clients may send
   alerts that derive from post-ServerHello messages in the clear or
   with the early data keys.  If clients need to send such alerts, they
   SHOULD first rekey to the handshake keys if possible.
-/
/-- The SHOULD rules on a sender's records. -/
def SentRecordsShould (fromServer : Bool) (keySuite : TrafficKey → UInt16) (tr : List SendEv)
    (content : Nat → Bytes) (msgs : List Handshake) : Prop :=
  InitialHelloRecordShould fromServer tr content msgs ∧ AesGcmKeyLimitShould keySuite tr content ∧
  ClientAlertRekeyShould fromServer tr

end Tls
end
