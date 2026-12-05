import Tls.Spec.Alerts
import Tls.Spec.RecordKeys
import Tls.Spec.SendingRecords
import Tls.Spec.SignatureVerify
import Tls.Spec.Transcript

section
namespace Tls

/- RFC text (verbatim):
RFC 8446 4:
  The handshake protocol is used to negotiate the security parameters
  of a connection.  Handshake messages are supplied to the TLS record
  layer, where they are encapsulated within one or more TLSPlaintext or
  TLSCiphertext structures which are processed and transmitted as
  specified by the current active connection state.

RFC 8446 4.4.1:
   Many of the cryptographic computations in TLS make use of a
   transcript hash.  This value is computed by hashing the concatenation
   of each included handshake message, including the handshake message
   header carrying the handshake message type and length fields, but not
   including record layer headers.  I.e.,

    Transcript-Hash(M1, M2, ... Mn) = Hash(M1 || M2 || ... || Mn)

   As an exception to this general rule, when the server responds to a
   ClientHello with a HelloRetryRequest, the value of ClientHello1 is
   replaced with a special synthetic handshake message of handshake type
   "message_hash" containing Hash(ClientHello1).  I.e.,

  Transcript-Hash(ClientHello1, HelloRetryRequest, ... Mn) =
      Hash(message_hash ||        /* Handshake type */
           00 00 Hash.length  ||  /* Handshake message length (bytes) */
           Hash(ClientHello1) ||  /* Hash of ClientHello1 */
           HelloRetryRequest  || ... || Mn)
-/
/-- The handshake stream offset before message `i`. Offsets count the
handshake headers as required by §4 and §5.1. -/
def handshakeOffset (msgs : List Handshake) (i : Nat) : Nat :=
  ((msgs.take i).flatMap handshakeG.enc).length

/- RFC text (verbatim):
RFC 8446 4:
  The handshake protocol is used to negotiate the security parameters
  of a connection.  Handshake messages are supplied to the TLS record
  layer, where they are encapsulated within one or more TLSPlaintext or
  TLSCiphertext structures which are processed and transmitted as
  specified by the current active connection state.

RFC 8446 5.1:
  Handshake messages MAY be coalesced into a single TLSPlaintext record
  or fragmented across several records, provided that:

  -  Handshake messages MUST NOT be interleaved with other record
     types.  That is, if a handshake message is split over two or more
     records, there MUST NOT be any other records between them.

  -  Handshake messages MUST NOT span key changes.  Implementations
     MUST verify that all messages immediately preceding a key change
     align with a record boundary; if not, then they MUST terminate the
     connection with an "unexpected_message" alert.  Because the
     ClientHello, EndOfEarlyData, ServerHello, Finished, and KeyUpdate
     messages can immediately precede a key change, implementations
     MUST send these messages in alignment with a record boundary.
-/
/-- §4.4.1, §5.1: the handshake bytes sent before event `j`. Non-handshake records and
receive notifications do not contribute bytes. -/
def sentHandshakeBytes (tr : List SendEv) (content : Nat → Bytes) (j : Nat) : Bytes :=
  ((List.range j).filterMap fun i => match tr[i]? with
    | some (SendEv.record _ (.handshake _) _) => some (content i)
    | _ => none).flatten

/- RFC text (verbatim):
RFC 8446 4.1.3:
  For reasons of backward compatibility with middleboxes (see
  Appendix D.4), the HelloRetryRequest message uses the same structure
  as the ServerHello, but with Random set to the special value of the
  SHA-256 of "HelloRetryRequest":

    CF 21 AD 74 E5 9A 61 11 BE 1D 8C 02 1E 65 B8 91
    C2 A2 11 16 7A BB 8C 5E 07 9E 09 E2 C8 A8 33 9C
-/
/-- §4.1.3: the kind is decoded from the actual handshake header and Random. -/
def Handshake.kind (m : Handshake) : HsKind :=
  if m.isRetry then .retry else .msg m.msgType

/- RFC text (verbatim):
RFC 8446 5.1:
  Handshake messages MAY be coalesced into a single TLSPlaintext record
  or fragmented across several records, provided that:

  -  Handshake messages MUST NOT be interleaved with other record
     types.  That is, if a handshake message is split over two or more
     records, there MUST NOT be any other records between them.

  -  Handshake messages MUST NOT span key changes.  Implementations
     MUST verify that all messages immediately preceding a key change
     align with a record boundary; if not, then they MUST terminate the
     connection with an "unexpected_message" alert.  Because the
     ClientHello, EndOfEarlyData, ServerHello, Finished, and KeyUpdate
     messages can immediately precede a key change, implementations
     MUST send these messages in alignment with a record boundary.
-/
/-- §5.1: messages whose bytes overlap a record's half-open stream interval. -/
def overlappingKinds (msgs : List Handshake) (start stop : Nat) : List HsKind :=
  ((List.range msgs.length).filter fun i =>
    decide (handshakeOffset msgs i < stop ∧ start < handshakeOffset msgs (i + 1))).filterMap
      fun i => (msgs[i]?).map Handshake.kind

/- RFC text (verbatim):
RFC 8446 5.1:
  Handshake messages MAY be coalesced into a single TLSPlaintext record
  or fragmented across several records, provided that:

  -  Handshake messages MUST NOT be interleaved with other record
     types.  That is, if a handshake message is split over two or more
     records, there MUST NOT be any other records between them.

  -  Handshake messages MUST NOT span key changes.  Implementations
     MUST verify that all messages immediately preceding a key change
     align with a record boundary; if not, then they MUST terminate the
     connection with an "unexpected_message" alert.  Because the
     ClientHello, EndOfEarlyData, ServerHello, Finished, and KeyUpdate
     messages can immediately precede a key change, implementations
     MUST send these messages in alignment with a record boundary.

RFC 8446 4.4.4:
  Any records following a Finished message MUST be encrypted under the
  appropriate application traffic key as described in Section 7.2.  In
  particular, this includes any alerts sent by the server in response
  to client Certificate and CertificateVerify messages.

RFC 8446 4.6.3:
  The KeyUpdate handshake message is used to indicate that the sender
  is updating its sending cryptographic keys.  This message can be sent
  by either peer after it has sent a Finished message.  Implementations
  that receive a KeyUpdate message prior to receiving a Finished
  message MUST terminate the connection with an "unexpected_message"
  alert.  After sending a KeyUpdate message, the sender SHALL send all
  its traffic using the next generation of keys, computed as described
  in Section 7.2.  Upon receiving a KeyUpdate, the receiver MUST update
  its receiving keys.
-/
/-- Messages completed by this record. A fragmented Finished or KeyUpdate
changes keys only when its last byte has been sent (§4.4.4, §4.6.3). -/
def completedKinds (msgs : List Handshake) (start stop : Nat) : List HsKind :=
  ((List.range msgs.length).filter fun i =>
    decide (start < handshakeOffset msgs (i + 1) ∧
      handshakeOffset msgs (i + 1) ≤ stop)).filterMap
      fun i => (msgs[i]?).map Handshake.kind

/- RFC text (verbatim):
RFC 8446 4.4.4:
  Any records following a Finished message MUST be encrypted under the
  appropriate application traffic key as described in Section 7.2.  In
  particular, this includes any alerts sent by the server in response
  to client Certificate and CertificateVerify messages.

RFC 8446 4.6.3:
  The KeyUpdate handshake message is used to indicate that the sender
  is updating its sending cryptographic keys.  This message can be sent
  by either peer after it has sent a Finished message.  Implementations
  that receive a KeyUpdate message prior to receiving a Finished
  message MUST terminate the connection with an "unexpected_message"
  alert.  After sending a KeyUpdate message, the sender SHALL send all
  its traffic using the next generation of keys, computed as described
  in Section 7.2.  Upon receiving a KeyUpdate, the receiver MUST update
  its receiving keys.

RFC 8446 4.6.3:
  Both sender and receiver MUST encrypt their KeyUpdate messages with
  the old keys.  Additionally, both sides MUST enforce that a KeyUpdate
  with the old key is received before accepting any messages encrypted
  with the new key.  Failure to do so may allow message truncation
  attacks.
-/
/-- §4.4.4, §4.6.3: replace overlapping message labels by completion labels when computing
the key for the next record. The records, keys and received events remain
the same; only the label used to count completed handshake messages changes. -/
def completedSendTrace (tr : List SendEv) (content : Nat → Bytes)
    (msgs : List Handshake) : List SendEv :=
  tr.zipIdx.map fun (ev, j) => match (ev : SendEv) with
    | .record key (.handshake _) wire =>
      SendEv.record key (.handshake (completedKinds msgs
        (sentHandshakeBytes tr content j).length
        (sentHandshakeBytes tr content (j + 1)).length)) wire
    | e => e

/- RFC text (verbatim):
RFC 8446 5.1:
  The record layer fragments information blocks into TLSPlaintext
  records carrying data in chunks of 2^14 bytes or less.  Message
  boundaries are handled differently depending on the underlying
  ContentType.  Any future content types MUST specify appropriate
  rules.  Note that these rules are stricter than what was enforced in
  TLS 1.2.

RFC 8446 5.1:
  Handshake messages MAY be coalesced into a single TLSPlaintext record
  or fragmented across several records, provided that:

  -  Handshake messages MUST NOT be interleaved with other record
     types.  That is, if a handshake message is split over two or more
     records, there MUST NOT be any other records between them.

  -  Handshake messages MUST NOT span key changes.  Implementations
     MUST verify that all messages immediately preceding a key change
     align with a record boundary; if not, then they MUST terminate the
     connection with an "unexpected_message" alert.  Because the
     ClientHello, EndOfEarlyData, ServerHello, Finished, and KeyUpdate
     messages can immediately precede a key change, implementations
     MUST send these messages in alignment with a record boundary.

RFC 8446 5.1:
  Alert messages (Section 6) MUST NOT be fragmented across records, and
  multiple alert messages MUST NOT be coalesced into a single
  TLSPlaintext record.  In other words, a record with an Alert type
  MUST contain exactly one message.
-/
/-- §5.1: the labels attached to records describe their actual bytes.
The sent stream may end partway through its final handshake message, so
finite prefixes remain meaningful. Every included message has at least one
byte on the wire; later unsent messages cannot manufacture a Finished or a
KeyUpdate. The same byte offsets enforce fragmentation and key boundaries. -/
def SentHandshakeLayout (tr : List SendEv) (content : Nat → Bytes)
    (msgs : List Handshake) : Prop :=
  (∀ m ∈ msgs, handshakeG.syn m) ∧
  (sentHandshakeBytes tr content tr.length).IsPrefix (msgs.flatMap handshakeG.enc) ∧
  (∀ i, i < msgs.length → handshakeOffset msgs i <
    (sentHandshakeBytes tr content tr.length).length) ∧
  (∀ j key ms wire, tr[j]? = some (.record key (.handshake ms) wire) →
    ms = overlappingKinds msgs (sentHandshakeBytes tr content j).length
      (sentHandshakeBytes tr content (j + 1)).length) ∧
  (∀ j key c wire, tr[j]? = some (.record key c wire) →
    (∀ ms, c ≠ .handshake ms) →
    ∃ i, i ≤ msgs.length ∧ handshakeOffset msgs i =
      (sentHandshakeBytes tr content j).length) ∧
  (∀ i m, msgs[i]? = some m → MustEndRecord m.msgType →
    handshakeOffset msgs (i + 1) ≤ (sentHandshakeBytes tr content tr.length).length →
    ∃ j, j ≤ tr.length ∧ handshakeOffset msgs (i + 1) =
      (sentHandshakeBytes tr content j).length)

/- RFC text (verbatim):
RFC 8446 5:
  The TLS record protocol takes messages to be transmitted, fragments
  the data into manageable blocks, protects the records, and transmits
  the result.  Received data is verified, decrypted, reassembled, and
  then delivered to higher-level clients.

  TLS records are typed, which allows multiple higher-level protocols
  to be multiplexed over the same record layer.  This document
  specifies four content types: handshake, application_data, alert, and
  change_cipher_spec.  The change_cipher_spec record is used only for
  compatibility purposes (see Appendix D.4).

RFC 8446 5.1:
  legacy_record_version:  MUST be set to 0x0303 for all records
     generated by a TLS 1.3 implementation other than an initial
     ClientHello (i.e., one not generated after a HelloRetryRequest),
     where it MAY also be 0x0301 for compatibility purposes.  This
     field is deprecated and MUST be ignored for all purposes.
     Previous versions of TLS would use other values in this field
     under some circumstances.

RFC 8446 5.2:
  The record protection functions translate a TLSPlaintext structure
  into a TLSCiphertext structure.  The deprotection functions reverse
  the process.  In TLS 1.3, as opposed to previous versions of TLS, all
  ciphers are modeled as "Authenticated Encryption with Associated
  Data" (AEAD) [RFC5116].  AEAD functions provide a unified encryption
  and authentication operation which turns plaintext into authenticated
  ciphertext and back again.  Each encrypted record consists of a
  plaintext header followed by an encrypted body, which itself contains
  a type and optional padding.

RFC 8446 5.3:
  A 64-bit sequence number is maintained separately for reading and
  writing records.  The appropriate sequence number is incremented by
  one after reading or writing each record.  Each sequence number is
  set to zero at the beginning of a connection and whenever the key is
  changed; the first record transmitted under a particular traffic key
  MUST use sequence number 0.

RFC 8446 5.1:
  Alert messages (Section 6) MUST NOT be fragmented across records, and
  multiple alert messages MUST NOT be coalesced into a single
  TLSPlaintext record.  In other words, a record with an Alert type
  MUST contain exactly one message.

RFC 8446 5.1:
  Application Data messages contain data that is opaque to TLS.
  Application Data messages are always protected.  Zero-length
  fragments of Application Data MAY be sent, as they are potentially
  useful as a traffic analysis countermeasure.  Application Data
  fragments MAY be split across multiple records or coalesced into a
  single record.
-/
/-- §5: every record a sender writes, with its key and its wire bytes.
`aead k` and `iv k` are the AEAD encryption and write IV of key `k` (inputs
from §7). An unprotected record is a valid `PlainRecordOk` record; a
protected one is a `ProtectedRecordOk` record under the key's AEAD and IV
with the key's next sequence number. `earlyOffered` is whether this sender
is a client whose first ClientHello carried "early_data". -/
def SentRecordsWitnessOk (fromServer earlyOffered : Bool)
    (aead : TrafficKey → Bytes → Bytes → Bytes → Bytes) (iv : TrafficKey → Bytes)
    (tr : List SendEv) (content : Nat → Bytes) (msgs : List Handshake) : Prop :=
  SentHandshakeLayout tr content msgs ∧
  ∀ j key c wire, tr[j]? = some (.record key c wire) →
    RecordKeyOk fromServer earlyOffered (completedSendTrace tr content msgs) j key c ∧
    (c.ctype = ContentType.alert → ∃ alert,
      alertG.Parses (content j) alert ∧ AlertSendOk alert) ∧
    (key = .plaintext →
      ∃ (r : TLSPlaintext) (initialClientHello : Bool), tlsPlaintextG.Parses wire r ∧
        r.ctype = c.ctype ∧ r.fragment = content j ∧
        (initialClientHello = true ↔
          fromServer = false ∧ ∃ m, msgs.head? = some m ∧ m.msgType = HsType.clientHello ∧
            (sentHandshakeBytes tr content j).length < (handshakeG.enc m).length ∧
            ∃ ms, c = .handshake ms) ∧
        PlainRecordOk initialClientHello r) ∧
    (key ≠ .plaintext →
      ∃ r padding, tlsCiphertextG.Parses wire r ∧
        ProtectedRecordOk (aead key) (iv key) (seqBefore tr j key) (content j) c.ctype padding r)

/- RFC text (verbatim):
RFC 8446 5:
  The TLS record protocol takes messages to be transmitted, fragments
  the data into manageable blocks, protects the records, and transmits
  the result.  Received data is verified, decrypted, reassembled, and
  then delivered to higher-level clients.

  TLS records are typed, which allows multiple higher-level protocols
  to be multiplexed over the same record layer.  This document
  specifies four content types: handshake, application_data, alert, and
  change_cipher_spec.  The change_cipher_spec record is used only for
  compatibility purposes (see Appendix D.4).

RFC 8446 5.2:
  The record protection functions translate a TLSPlaintext structure
  into a TLSCiphertext structure.  The deprotection functions reverse
  the process.  In TLS 1.3, as opposed to previous versions of TLS, all
  ciphers are modeled as "Authenticated Encryption with Associated
  Data" (AEAD) [RFC5116].  AEAD functions provide a unified encryption
  and authentication operation which turns plaintext into authenticated
  ciphertext and back again.  Each encrypted record consists of a
  plaintext header followed by an encrypted body, which itself contains
  a type and optional padding.

RFC 8446 5.3:
  A 64-bit sequence number is maintained separately for reading and
  writing records.  The appropriate sequence number is incremented by
  one after reading or writing each record.  Each sequence number is
  set to zero at the beginning of a connection and whenever the key is
  changed; the first record transmitted under a particular traffic key
  MUST use sequence number 0.
-/
/-- §5.1–§5.3: cleartext witnesses are shared with connection-level receive runs
when binding their outgoing messages to the actual records. -/
def SentRecordsOk (fromServer earlyOffered : Bool)
    (aead : TrafficKey → Bytes → Bytes → Bytes → Bytes) (iv : TrafficKey → Bytes)
    (tr : List SendEv) : Prop :=
  ∃ content msgs, SentRecordsWitnessOk fromServer earlyOffered aead iv tr content msgs

/- RFC text (verbatim):
RFC 8446 Appendix D.4:
  -  The server sends a dummy change_cipher_spec record immediately
     after its first handshake message.  This may either be after a
     ServerHello or a HelloRetryRequest.

RFC 8446 Appendix D.4:
  When put together, these changes make the TLS 1.3 handshake resemble
  TLS 1.2 session resumption, which improves the chance of successfully
  connecting through middleboxes.  This "compatibility mode" is
  partially negotiated: the client can opt to provide a session ID or
  not, and the server has to echo it.  Either side can send
  change_cipher_spec at any time during the handshake, as they must be
  ignored by the peer, but if the client sends a non-empty session ID,
  the server MUST send the change_cipher_spec as described in this
  appendix.
-/
/-- Appendix D.4: "if the client sends a non-empty session ID, the server
MUST send the change_cipher_spec as described in this appendix": "The
server sends a dummy change_cipher_spec record immediately after its first
handshake message. This may either be after a ServerHello or a
HelloRetryRequest." `first` is the server's first handshake message and
`recs` its records in order. -/
def ServerCompatCcsOk (ch : ClientHello) (first : Handshake) (recs : List SentRecord) : Prop :=
  ch.legacySessionId ≠ [] →
  ∃ j, (((recs.take j).filterMap fun r => match r with
      | .handshake s => some s
      | .other _ => none).flatten.length = (handshakeG.enc first).length) ∧
    -- the record before is the one that ended the message, so the
    -- change_cipher_spec comes next
    (∃ s, recs[j - 1]? = some (.handshake s)) ∧ 0 < j ∧
    recs[j]? = some (.other ContentType.changeCipherSpec)

end Tls
end
