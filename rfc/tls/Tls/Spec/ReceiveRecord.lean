import Tls.Spec.MessageOrder
import Tls.Spec.PlainRecordFaults
import Tls.Spec.ProtectedRecordFaults

section
namespace Tls

/- RFC text (verbatim):
RFC 8446 5:
  The TLS record protocol takes messages to be transmitted, fragments
  the data into manageable blocks, protects the records, and transmits
  the result.  Received data is verified, decrypted, reassembled, and
  then delivered to higher-level clients.

RFC 8446 5:
  An implementation may receive an unencrypted record of type
  change_cipher_spec consisting of the single byte value 0x01 at any
  time after the first ClientHello message has been sent or received
  and before the peer's Finished message has been received and MUST
  simply drop it without further processing.  Note that this record may
  appear at a point at the handshake where the implementation is
  expecting protected records, and so it is necessary to detect this
  condition prior to attempting to deprotect the record.  An
  implementation which receives any other change_cipher_spec value or
  which receives a protected change_cipher_spec record MUST abort the
  handshake with an "unexpected_message" alert.  If an implementation
  detects a change_cipher_spec record received before the first
  ClientHello message or after the peer's Finished message, it MUST be
  treated as an unexpected record type (though stateless servers may
  not be able to distinguish these cases from allowed cases).

RFC 8446 5:
  Implementations MUST NOT send record types not defined in this
  document unless negotiated by some extension.  If a TLS
  implementation receives an unexpected record type, it MUST terminate
  the connection with an "unexpected_message" alert.  New record
  content type values are assigned by IANA in the TLS ContentType
  registry as described in Section 11.

RFC 8446 6:
  Note: TLS defines two generic alerts (see Section 6) to use upon
  failure to parse a message.  Peers which receive a message which
  cannot be parsed according to the syntax (e.g., have a length
  extending beyond the message boundary or contain an out-of-range
  length) MUST terminate the connection with a "decode_error" alert.
  Peers which receive a message which is syntactically correct but
  semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
  MUST terminate the connection with an "illegal_parameter" alert.

RFC 8446 6.2:
  Whenever an implementation encounters a fatal error condition, it
  SHOULD send an appropriate fatal alert and MUST close the connection
  without sending or receiving any additional data.  In the rest of
  this specification, when the phrases "terminate the connection" and
  "abort the handshake" are used without a specific alert it means that
  the implementation SHOULD send the alert indicated by the
  descriptions below.  The phrases "terminate the connection with an X
  alert" and "abort the handshake with an X alert" mean that the
  implementation MUST send alert X if it sends any alert.  All alerts
  defined below in this section, as well as all unknown alerts, are
  universally considered fatal as of TLS 1.3 (see Section 6).  The
  implementation SHOULD provide a way to facilitate logging the sending
  and receiving of alerts.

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
/-- The allowed outcomes for one record's bytes. -/
def ReceiveRecord (ctx : RecordCtx) (rc : ReadCrypto) (b : Bytes) :
    RecordOutcome → Prop
  | .deliver t content =>
    if ctx.readProtected then
      ∃ r pt, tlsCiphertextG.Parses b r ∧ r.opaqueType = ContentType.applicationData ∧
        deprotectWith rc ctx r = some pt ∧ splitInner pt = some (content, t) ∧
        ∀ a, ¬ ProtectedRecordFault ctx rc r .must a
    else
      ∃ r, tlsPlaintextG.Parses b r ∧ r.ctype = t ∧ r.fragment = content ∧
        ¬ (t = ContentType.applicationData ∧ ctx.skippingEarlyCiphertext = true) ∧
        t ≠ ContentType.changeCipherSpec ∧ ∀ a, ¬ PlainRecordFault ctx r .must a
  | .drop =>
    if ctx.readProtected then
      ∃ r, tlsCiphertextG.Parses b r ∧ (∀ a, ¬ ProtectedRecordFault ctx rc r .must a) ∧
        ((r.opaqueType = ContentType.changeCipherSpec ∧ r.encryptedRecord = [0x01] ∧
            ctx.ccsWindow = true) ∨
         (r.opaqueType = ContentType.applicationData ∧ deprotectWith rc ctx r = none ∧
            (ctx.skippingEarlyFailures = true ∨ ctx.skippingEarlyCiphertext = true)))
    else
      ∃ r, tlsPlaintextG.Parses b r ∧ (∀ a, ¬ PlainRecordFault ctx r .must a) ∧
        ((r.ctype = ContentType.changeCipherSpec ∧ r.fragment = [0x01]) ∨
         (r.ctype = ContentType.applicationData ∧ ctx.skippingEarlyCiphertext = true))
  | .reject a =>
    Alert.IsError a ∧ if ctx.readProtected then
      ((¬ ∃ r, tlsCiphertextG.Parses b r) ∧ a = Alert.decodeError) ∨
      (∃ r, tlsCiphertextG.Parses b r ∧ ∃ s, ProtectedRecordFault ctx rc r s a)
    else
      ((¬ ∃ r, tlsPlaintextG.Parses b r) ∧ a = Alert.decodeError) ∨
      (∃ r, tlsPlaintextG.Parses b r ∧ ∃ s, PlainRecordFault ctx r s a)
  | .close =>
    if ctx.readProtected then
      (¬ ∃ r, tlsCiphertextG.Parses b r) ∨
      (∃ r, tlsCiphertextG.Parses b r ∧ ∃ s a, ProtectedRecordFault ctx rc r s a)
    else
      (¬ ∃ r, tlsPlaintextG.Parses b r) ∨
      (∃ r, tlsPlaintextG.Parses b r ∧ ∃ s a, PlainRecordFault ctx r s a)

/- RFC text (verbatim):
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
/-- §4.2.10: skipping undecryptable early data ends at the first record
that deprotects: "Once a record is deprotected successfully, it is treated
as the start of the client's second flight". -/
def RecordCtx.afterRecord (ctx : RecordCtx) (deprotected : Bool) : RecordCtx :=
  if deprotected then { ctx with skippingEarlyFailures := false } else ctx

/- RFC text (verbatim):
RFC 8446 2:
  {} Indicates messages protected using keys
     derived from a [sender]_handshake_traffic_secret.

  [] Indicates messages protected using keys
     derived from [sender]_application_traffic_secret_N.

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
/-- The server's key a client reads with, by the client's receive state.
Before the ServerHello the server writes unprotected (§2 Figure 1). After
it, "{} Indicates messages protected using keys derived from a
[sender]_handshake_traffic_secret": EncryptedExtensions through the server
Finished. After the server Finished, §4.4.4 "Any records following a
Finished message MUST be encrypted under the appropriate application
traffic key", of generation `n`, the number of KeyUpdates the client has
received: §4.6.3 "Upon receiving a KeyUpdate, the receiver MUST update its
receiving keys", and "both sides MUST enforce that a KeyUpdate with the old
key is received before accepting any messages encrypted with the new key".
The record carrying a KeyUpdate is read under the old generation, and
every later record under the new one, so a record under the new key that
arrives before the KeyUpdate fails deprotection. -/
def ClientReadKey (s : ClientState) (n : Nat) : TrafficKey :=
  match s with
  | .waitServerHello _ => .plaintext
  | .connected _ => .application n
  | _ => .handshake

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

RFC 9001 8.3:
  The TLS EndOfEarlyData message is not used with QUIC.  QUIC does not
  rely on this message to mark the end of 0-RTT data or to signal the
  change to Handshake keys.

  Clients MUST NOT send the EndOfEarlyData message.  A server MUST
  treat receipt of a CRYPTO frame in a 0-RTT packet as a connection
  error of type PROTOCOL_VIOLATION.
-/
/-- The client's key a server reads with, by the server's receive state:
unprotected ClientHellos; the client's early key for accepted 0-RTT data
up to EndOfEarlyData (RFC 8446 §4.5 "the following records are protected
under handshake traffic keys"; §2 Figure 4), a state never reached
over QUIC (`HandshakeProgress.afterServerFinished`) (RFC 9001 §8.3: QUIC does not rely on EndOfEarlyData "to signal
the change to Handshake keys"); the client's handshake key for its
Certificate, CertificateVerify and Finished (§2 Figure 1, also after
rejected 0-RTT, §4.2.10, and after 0-RTT accepted over QUIC); and after
the client Finished its application key
of generation `n`, the number of KeyUpdates the server has received
(§4.4.4, §4.6.3 as for `ClientReadKey`). -/
def ServerReadKey (s : ServerState) (n : Nat) : TrafficKey :=
  match s with
  | .waitClientHello _ => .plaintext
  | .waitEndOfEarlyData _ => .early
  | .connected _ => .application n
  | _ => .handshake

/- No RFC rule: the record of what a receiver's record layer did with one record, the input of ReadRunOk -/
/-- One record as a receiver's record layer took it: the context it was
received with, and whether it was protected and deprotected successfully
(`deprotectWith rc ctx r = some _` for its parsed TLSCiphertext `r` with
outer type application_data). -/
structure ReadRec where
  /- No RFC rule: the receive context of the record (bookkeeping for ReadRunOk) -/
  ctx : RecordCtx
  /- No RFC rule: the record's bytes as received (bookkeeping for ReadRunOk) -/
  wire : Bytes
  /- No RFC rule: whether the record was deprotected; its meaning is fixed by ReadRunOk -/
  deprotected : Bool

/- RFC text (verbatim):
RFC 8446 5.3:
  A 64-bit sequence number is maintained separately for reading and
  writing records.  The appropriate sequence number is incremented by
  one after reading or writing each record.  Each sequence number is
  set to zero at the beginning of a connection and whenever the key is
  changed; the first record transmitted under a particular traffic key
  MUST use sequence number 0.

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
/-- §5.3 on the read side, over the records a receiver reads, in order.
Record `i` is read with the key `key i` (`ClientReadKey` or
`ServerReadKey` of the receive state and KeyUpdate count when it arrives)
and with the read sequence number the RFC fixes: "A 64-bit sequence number
is maintained separately for reading and writing records. The appropriate
sequence number is incremented by one after reading or writing each record.
Each sequence number is set to zero at the beginning of a connection and
whenever the key is changed". Read keys only move forward (plaintext,
early, handshake, application 0, 1, ...), so the records read since the
last key change are exactly the earlier records deprotected under the same
key. A record that is not deprotected (unprotected, a dropped
change_cipher_spec, skipped early data that failed deprotection) was not
read under the key and does not advance it. -/
def ReadRunOk (rc : ReadCrypto) (key : Nat → TrafficKey) (run : List ReadRec) : Prop :=
  ∀ i x, run[i]? = some x →
    x.ctx.readKey = key i ∧
    x.ctx.readSeq =
      ((run.take i).filter fun y => y.deprotected && y.ctx.readKey == x.ctx.readKey).length ∧
    (x.deprotected = true ↔
      x.ctx.readProtected = true ∧
      ∃ r pt, tlsCiphertextG.Parses x.wire r ∧ r.opaqueType = ContentType.applicationData ∧
        deprotectWith rc x.ctx r = some pt)

/- RFC text (verbatim):
RFC 8446 5.3:
  A 64-bit sequence number is maintained separately for reading and
  writing records.  The appropriate sequence number is incremented by
  one after reading or writing each record.  Each sequence number is
  set to zero at the beginning of a connection and whenever the key is
  changed; the first record transmitted under a particular traffic key
  MUST use sequence number 0.

RFC 8446 4.6.3:
  Both sender and receiver MUST encrypt their KeyUpdate messages with
  the old keys.  Additionally, both sides MUST enforce that a KeyUpdate
  with the old key is received before accepting any messages encrypted
  with the new key.  Failure to do so may allow message truncation
  attacks.
-/
/-- `ReadRunOk` for a client: `state i` and `keyUpdates i` are its receive
state and the number of KeyUpdates it has accepted when record `i`
arrives. -/
def ClientReadRunOk (rc : ReadCrypto) (state : Nat → ClientState) (keyUpdates : Nat → Nat)
    (run : List ReadRec) : Prop :=
  ReadRunOk rc (fun i => ClientReadKey (state i) (keyUpdates i)) run

/- RFC text (verbatim):
RFC 8446 5.3:
  A 64-bit sequence number is maintained separately for reading and
  writing records.  The appropriate sequence number is incremented by
  one after reading or writing each record.  Each sequence number is
  set to zero at the beginning of a connection and whenever the key is
  changed; the first record transmitted under a particular traffic key
  MUST use sequence number 0.

RFC 8446 4.6.3:
  Both sender and receiver MUST encrypt their KeyUpdate messages with
  the old keys.  Additionally, both sides MUST enforce that a KeyUpdate
  with the old key is received before accepting any messages encrypted
  with the new key.  Failure to do so may allow message truncation
  attacks.
-/
/-- `ReadRunOk` for a server. -/
def ServerReadRunOk (rc : ReadCrypto) (state : Nat → ServerState) (keyUpdates : Nat → Nat)
    (run : List ReadRec) : Prop :=
  ReadRunOk rc (fun i => ServerReadKey (state i) (keyUpdates i)) run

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
/-- §5.1: "Handshake messages MUST NOT span key changes. Implementations
MUST verify that all messages immediately preceding a key change align
with a record boundary; if not, then they MUST terminate the connection
with an "unexpected_message" alert." `keyChangeAfter` says the receiver's
read key changes after this message (client: ServerHello, server Finished,
KeyUpdate; server: a ClientHello answered with a ServerHello,
EndOfEarlyData, client Finished, KeyUpdate). `restOfRecord` is what the
record holds after the message. -/
inductive KeyChangeFault (keyChangeAfter : Bool) (restOfRecord : Bytes) :
    Strength → UInt8 → Prop where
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
  | spansKeyChange :
      keyChangeAfter = true → restOfRecord ≠ [] →
      KeyChangeFault keyChangeAfter restOfRecord .must Alert.unexpectedMessage

end Tls
end
