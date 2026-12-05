import Tls.Spec.RecordContext
import Tls.Spec.VersionAndTypes

section
namespace Tls

/-! ## Which traffic key protects each record (§2, §4.4.4, §4.5, §4.6, §5, §6)

The key derivation is §7; which key a sender uses for each record is a rule
of §2 (Figures 1 and 4: "() Indicates messages protected using keys derived
from a client_early_traffic_secret", "{} ... [sender]_handshake_traffic_secret",
"[] ... [sender]_application_traffic_secret_N"), §4.4.4, §4.5, §4.6, §4.6.3,
§5 and §6, and is stated here. -/

/- RFC text (verbatim):
RFC 8446 4.1.3:
  For reasons of backward compatibility with middleboxes (see
  Appendix D.4), the HelloRetryRequest message uses the same structure
  as the ServerHello, but with Random set to the special value of the
  SHA-256 of "HelloRetryRequest":

    CF 21 AD 74 E5 9A 61 11 BE 1D 8C 02 1E 65 B8 91
    C2 A2 11 16 7A BB 8C 5E 07 9E 09 E2 C8 A8 33 9C
-/
/-- A handshake message as a sender's record layer sees it; a
HelloRetryRequest is told apart from a ServerHello. -/
inductive HsKind where
  /- No RFC rule: names the HelloRetryRequest kind; the rule that tells it apart is on `inductive HsKind` -/
  | retry
  /- No RFC rule: names a handshake type; no rule of its own -/
  | msg (t : UInt8)
  deriving DecidableEq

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
  The record layer fragments information blocks into TLSPlaintext
  records carrying data in chunks of 2^14 bytes or less.  Message
  boundaries are handled differently depending on the underlying
  ContentType.  Any future content types MUST specify appropriate
  rules.  Note that these rules are stricter than what was enforced in
  TLS 1.2.
-/
/-- What one sent record carries: for a handshake record, the messages
whose bytes are in it, in order. -/
inductive RecContent where
  /- No RFC rule: names a record kind; no rule of its own -/
  | ccs
  /- No RFC rule: names a record kind; no rule of its own -/
  | alert
  /- No RFC rule: names a record kind; no rule of its own -/
  | appData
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
  | handshake (msgs : List HsKind)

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
-/
/-- The content type of each kind of record (§5.1). -/
def RecContent.ctype : RecContent → UInt8
  | .ccs => ContentType.changeCipherSpec
  | .alert => ContentType.alert
  | .appData => ContentType.applicationData
  | .handshake _ => ContentType.handshake

/- RFC text (verbatim):
RFC 8446 2:
  {} Indicates messages protected using keys
     derived from a [sender]_handshake_traffic_secret.

  [] Indicates messages protected using keys
     derived from [sender]_application_traffic_secret_N.

RFC 8446 2.3:
  () Indicates messages protected using keys
     derived from a client_early_traffic_secret.

  {} Indicates messages protected using keys
     derived from a [sender]_handshake_traffic_secret.

  [] Indicates messages protected using keys
     derived from [sender]_application_traffic_secret_N.

RFC 8446 6:
  TLS provides an Alert content type to indicate closure information
  and errors.  Like other messages, alert messages are encrypted as
  specified by the current connection state.

RFC 8446 Appendix A.1:
                             START <----+
              Send ClientHello |        | Recv HelloRetryRequest
         [K_send = early data] |        |
                               v        |
          /                 WAIT_SH ----+
          |                    | Recv ServerHello
          |                    | K_recv = handshake
      Can |                    V
     send |                 WAIT_EE
    early |                    | Recv EncryptedExtensions
     data |           +--------+--------+
          |     Using |                 | Using certificate
          |       PSK |                 v
          |           |            WAIT_CERT_CR
          |           |        Recv |       | Recv CertificateRequest
          |           | Certificate |       v
          |           |             |    WAIT_CERT
          |           |             |       | Recv Certificate
          |           |             v       v
          |           |              WAIT_CV
          |           |                 | Recv CertificateVerify
          |           +> WAIT_FINISHED <+
          |                  | Recv Finished
          \                  | [Send EndOfEarlyData]
                             | K_send = handshake
                             | [Send Certificate [+ CertificateVerify]]
   Can send                  | Send Finished
   app data   -->            | K_send = K_recv = application
   after here                v
                         CONNECTED

  Note that with the transitions as shown above, clients may send
  alerts that derive from post-ServerHello messages in the clear or
  with the early data keys.  If clients need to send such alerts, they
  SHOULD first rekey to the handshake keys if possible.
-/
/-- A sender's events: the records it writes (with the key and the bytes on
the wire), and, for a client, what it has received that decides its keys. -/
inductive SendEv where
  /- RFC text (verbatim):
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
  | record (key : TrafficKey) (c : RecContent) (wire : Bytes)
  /- RFC text (verbatim):
  RFC 8446 Appendix A.1:
                               START <----+
                Send ClientHello |        | Recv HelloRetryRequest
           [K_send = early data] |        |
                                 v        |
            /                 WAIT_SH ----+
            |                    | Recv ServerHello
            |                    | K_recv = handshake
        Can |                    V
       send |                 WAIT_EE
      early |                    | Recv EncryptedExtensions
       data |           +--------+--------+
            |     Using |                 | Using certificate
            |       PSK |                 v
            |           |            WAIT_CERT_CR
            |           |        Recv |       | Recv CertificateRequest
            |           | Certificate |       v
            |           |             |    WAIT_CERT
            |           |             |       | Recv Certificate
            |           |             v       v
            |           |              WAIT_CV
            |           |                 | Recv CertificateVerify
            |           +> WAIT_FINISHED <+
            |                  | Recv Finished
            \                  | [Send EndOfEarlyData]
                               | K_send = handshake
                               | [Send Certificate [+ CertificateVerify]]
     Can send                  | Send Finished
     app data   -->            | K_send = K_recv = application
     after here                v
                           CONNECTED

    Note that with the transitions as shown above, clients may send
    alerts that derive from post-ServerHello messages in the clear or
    with the early data keys.  If clients need to send such alerts, they
    SHOULD first rekey to the handshake keys if possible.
  -/
  /-- Client: received a ServerHello that is not a HelloRetryRequest. -/
  | recvServerHello
  /- RFC text (verbatim):
  RFC 8446 Appendix A.1:
                               START <----+
                Send ClientHello |        | Recv HelloRetryRequest
           [K_send = early data] |        |
                                 v        |
            /                 WAIT_SH ----+
            |                    | Recv ServerHello
            |                    | K_recv = handshake
        Can |                    V
       send |                 WAIT_EE
      early |                    | Recv EncryptedExtensions
       data |           +--------+--------+
            |     Using |                 | Using certificate
            |       PSK |                 v
            |           |            WAIT_CERT_CR
            |           |        Recv |       | Recv CertificateRequest
            |           | Certificate |       v
            |           |             |    WAIT_CERT
            |           |             |       | Recv Certificate
            |           |             v       v
            |           |              WAIT_CV
            |           |                 | Recv CertificateVerify
            |           +> WAIT_FINISHED <+
            |                  | Recv Finished
            \                  | [Send EndOfEarlyData]
                               | K_send = handshake
                               | [Send Certificate [+ CertificateVerify]]
     Can send                  | Send Finished
     app data   -->            | K_send = K_recv = application
     after here                v
                           CONNECTED

    Note that with the transitions as shown above, clients may send
    alerts that derive from post-ServerHello messages in the clear or
    with the early data keys.  If clients need to send such alerts, they
    SHOULD first rekey to the handshake keys if possible.

  RFC 8446 4.2.10:
    A server which receives an "early_data" extension MUST behave in one
    of three ways:

    -  Ignore the extension and return a regular 1-RTT response.  The
       server then skips past early data by attempting to deprotect
       received records using the handshake traffic key, discarding
       records which fail deprotection (up to the configured
       max_early_data_size).  Once a record is deprotected successfully,
       it is treated as the start of the client's second flight and the
       server proceeds as with an ordinary 1-RTT handshake.

    -  Request that the client send another ClientHello by responding
       with a HelloRetryRequest.  A client MUST NOT include the
       "early_data" extension in its followup ClientHello.  The server
       then ignores early data by skipping all records with an external
       content type of "application_data" (indicating that they are
       encrypted), up to the configured max_early_data_size.

    -  Return its own "early_data" extension in EncryptedExtensions,
       indicating that it intends to process the early data.  It is not
       possible for the server to accept only a subset of the early data
       messages.  Even though the server sends a message accepting early
       data, the actual early data itself may already be in flight by the
       time the server generates this message.
  -/
  /-- Client: received a HelloRetryRequest. -/
  | recvRetry
  /- RFC text (verbatim):
  RFC 8446 4.5:
    If the server sent an "early_data" extension in EncryptedExtensions,
    the client MUST send an EndOfEarlyData message after receiving the
    server Finished.  If the server does not send an "early_data"
    extension in EncryptedExtensions, then the client MUST NOT send an
    EndOfEarlyData message.  This message indicates that all 0-RTT
    application_data messages, if any, have been transmitted and that the
    following records are protected under handshake traffic keys.
    Servers MUST NOT send this message, and clients receiving it MUST
    terminate the connection with an "unexpected_message" alert.  This
    message is encrypted under keys derived from the
    client_early_traffic_secret.

  RFC 8446 Appendix A.1:
                               START <----+
                Send ClientHello |        | Recv HelloRetryRequest
           [K_send = early data] |        |
                                 v        |
            /                 WAIT_SH ----+
            |                    | Recv ServerHello
            |                    | K_recv = handshake
        Can |                    V
       send |                 WAIT_EE
      early |                    | Recv EncryptedExtensions
       data |           +--------+--------+
            |     Using |                 | Using certificate
            |       PSK |                 v
            |           |            WAIT_CERT_CR
            |           |        Recv |       | Recv CertificateRequest
            |           | Certificate |       v
            |           |             |    WAIT_CERT
            |           |             |       | Recv Certificate
            |           |             v       v
            |           |              WAIT_CV
            |           |                 | Recv CertificateVerify
            |           +> WAIT_FINISHED <+
            |                  | Recv Finished
            \                  | [Send EndOfEarlyData]
                               | K_send = handshake
                               | [Send Certificate [+ CertificateVerify]]
     Can send                  | Send Finished
     app data   -->            | K_send = K_recv = application
     after here                v
                           CONNECTED

    Note that with the transitions as shown above, clients may send
    alerts that derive from post-ServerHello messages in the clear or
    with the early data keys.  If clients need to send such alerts, they
    SHOULD first rekey to the handshake keys if possible.

  RFC 9001 8.2:
    Negotiating the quic_transport_parameters extension causes the
    EndOfEarlyData to be removed; see Section 8.3.
  -/
  /-- Client: received EncryptedExtensions, with or without "early_data",
  and with or without quic_transport_parameters (`quic`, RFC 9001 §8.2). -/
  | recvEncryptedExtensions (earlyAccepted quic : Bool)
  /- RFC text (verbatim):
  RFC 8446 Appendix A.1:
                               START <----+
                Send ClientHello |        | Recv HelloRetryRequest
           [K_send = early data] |        |
                                 v        |
            /                 WAIT_SH ----+
            |                    | Recv ServerHello
            |                    | K_recv = handshake
        Can |                    V
       send |                 WAIT_EE
      early |                    | Recv EncryptedExtensions
       data |           +--------+--------+
            |     Using |                 | Using certificate
            |       PSK |                 v
            |           |            WAIT_CERT_CR
            |           |        Recv |       | Recv CertificateRequest
            |           | Certificate |       v
            |           |             |    WAIT_CERT
            |           |             |       | Recv Certificate
            |           |             v       v
            |           |              WAIT_CV
            |           |                 | Recv CertificateVerify
            |           +> WAIT_FINISHED <+
            |                  | Recv Finished
            \                  | [Send EndOfEarlyData]
                               | K_send = handshake
                               | [Send Certificate [+ CertificateVerify]]
     Can send                  | Send Finished
     app data   -->            | K_send = K_recv = application
     after here                v
                           CONNECTED

    Note that with the transitions as shown above, clients may send
    alerts that derive from post-ServerHello messages in the clear or
    with the early data keys.  If clients need to send such alerts, they
    SHOULD first rekey to the handshake keys if possible.
  -/
  /-- Client: received the server's Finished. Appendix A.1: the client then
  sets "K_send = handshake" (after any EndOfEarlyData). -/
  | recvServerFinished

/- No RFC rule: a record carries a message of a kind; a helper for the key rules -/
/-- The record carries (part of) a message of this kind. -/
def SendEv.Carries (e : SendEv) (m : HsKind) : Prop :=
  ∃ key ms wire, e = .record key (.handshake ms) wire ∧ m ∈ ms

/- No RFC rule: an earlier record carried a message of a kind; a helper for the key rules -/
/-- A message of this kind was sent in a record before position `j`. -/
def SentBefore (tr : List SendEv) (j : Nat) (m : HsKind) : Prop :=
  ∃ i e, i < j ∧ tr[i]? = some e ∧ e.Carries m

/- No RFC rule: an event occurs earlier in the trace; a helper for the key rules -/
/-- The event `e` happened before position `j`. -/
def HappenedBefore (tr : List SendEv) (j : Nat) (e : SendEv) : Prop :=
  ∃ i, i < j ∧ tr[i]? = some e

/- No RFC rule: a record carries a KeyUpdate; the generation rule is on `keyUpdatesBefore` -/
def SendEv.carriesKeyUpdate : SendEv → Bool
  | .record _ (.handshake ms) _ => ms.contains (.msg HsType.keyUpdate)
  | _ => false

/- No RFC rule: a record is under a given key; the sequence rule is on `seqBefore` -/
def SendEv.keyIs (k : TrafficKey) : SendEv → Bool
  | .record key _ _ => key == k
  | _ => false

/- RFC text (verbatim):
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
/-- §4.6.3 "After sending a KeyUpdate message, the sender SHALL send all
its traffic using the next generation of keys" and "Both sender and
receiver MUST encrypt their KeyUpdate messages with the old keys": the
generation in use at position `j` is the number of KeyUpdates sent before
it. (A KeyUpdate ends its record, §5.1, so records and KeyUpdates count
alike.) -/
def keyUpdatesBefore (tr : List SendEv) (j : Nat) : Nat :=
  ((tr.take j).filter SendEv.carriesKeyUpdate).length

/- RFC text (verbatim):
RFC 8446 5.3:
  A 64-bit sequence number is maintained separately for reading and
  writing records.  The appropriate sequence number is incremented by
  one after reading or writing each record.  Each sequence number is
  set to zero at the beginning of a connection and whenever the key is
  changed; the first record transmitted under a particular traffic key
  MUST use sequence number 0.
-/
/-- §5.3: "Each sequence number is set to zero at the beginning of a
connection and whenever the key is changed; the first record transmitted
under a particular traffic key MUST use sequence number 0", incremented
"by one after reading or writing each record": the records written before
position `j` under the same key. -/
def seqBefore (tr : List SendEv) (j : Nat) (k : TrafficKey) : Nat :=
  ((tr.take j).filter (SendEv.keyIs k)).length

end Tls
end
