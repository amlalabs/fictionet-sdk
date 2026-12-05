import Tls.Spec.ReceiverOutcomes
import Tls.Spec.RecordContext
import Tls.Spec.VersionAndTypes

section
namespace Tls

/- RFC text (verbatim):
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

RFC 8446 5.2:
  In order to decrypt and verify, the cipher takes as input the key,
  nonce, additional data, and the AEADEncrypted value.  The output is
  either the plaintext or an error indicating that the decryption
  failed.  There is no separate integrity check.  Symbolically,

     plaintext of encrypted_record =
         AEAD-Decrypt(peer_write_key, nonce,
                      additional_data, AEADEncrypted)

RFC 8446 5.2:
  If the decryption fails, the receiver MUST terminate the connection
  with a "bad_record_mac" alert.

RFC 8446 5.2:
  length:  The length (in bytes) of the following
     TLSCiphertext.encrypted_record, which is the sum of the lengths of
     the content and the padding, plus one for the inner content type,
     plus any expansion added by the AEAD algorithm.  The length
     MUST NOT exceed 2^14 + 256 bytes.  An endpoint that receives a
     record that exceeds this length MUST terminate the connection with
     a "record_overflow" alert.

RFC 8446 5.4:
  The padding sent is automatically verified by the record protection
  mechanism; upon successful decryption of a
  TLSCiphertext.encrypted_record, the receiving implementation scans
  the field from the end toward the beginning until it finds a non-zero
  octet.  This non-zero octet is the content type of the message.  This
  padding scheme was selected because it allows padding of any
  encrypted TLS record by an arbitrary size (from zero up to TLS record
  size limits) without introducing new content types.  The design also
  enforces all-zero padding octets, which allows for quick detection of
  padding errors.

RFC 8446 5.4:
  Implementations MUST limit their scanning to the cleartext returned
  from the AEAD decryption.  If a receiving implementation does not
  find a non-zero octet in the cleartext, it MUST terminate the
  connection with an "unexpected_message" alert.

RFC 8446 5.4:
  Application Data records may contain a zero-length
  TLSInnerPlaintext.content if the sender desires.  This permits
  generation of plausibly sized cover traffic in contexts where the
  presence or absence of activity may be sensitive.  Implementations
  MUST NOT send Handshake and Alert records that have a zero-length
  TLSInnerPlaintext.content; if such a message is received, the
  receiving implementation MUST terminate the connection with an
  "unexpected_message" alert.

RFC 8446 5.4:
  The presence of padding does not change the overall record size
  limitations: the full encoded TLSInnerPlaintext MUST NOT exceed 2^14
  + 1 octets.  If the maximum fragment length is reduced -- as, for
  example, by the record_size_limit extension from [RFC8449] -- then
  the reduced limit applies to the full plaintext, including the
  content type and padding.
-/
/-- §5.2, §5.4: rules on a record received while the read side is
protected. The record is deprotected with `deprotectWith rc ctx r`: the
AEAD of the current read key with the nonce of the read sequence number
(§5.2 "The output is either the plaintext or an error indicating that the
decryption failed"). Only an application_data record is deprotected:
§5 says the unencrypted change_cipher_spec "may appear at a point at the
handshake where the implementation is expecting protected records, and so
it is necessary to detect this condition prior to attempting to deprotect
the record", so the rules on the plaintext apply only to records whose
outer type is application_data. -/
inductive ProtectedRecordFault (ctx : RecordCtx) (rc : ReadCrypto)
    (r : TLSCiphertext) : Strength → UInt8 → Prop where
  /- RFC text (verbatim):
  RFC 8446 5.2:
    opaque_type:  The outer opaque_type field of a TLSCiphertext record
       is always set to the value 23 (application_data) for outward
       compatibility with middleboxes accustomed to parsing previous
       versions of TLS.  The actual content type of the record is found
       in TLSInnerPlaintext.type after decryption.

  RFC 8446 5:
    Implementations MUST NOT send record types not defined in this
    document unless negotiated by some extension.  If a TLS
    implementation receives an unexpected record type, it MUST terminate
    the connection with an "unexpected_message" alert.  New record
    content type values are assigned by IANA in the TLS ContentType
    registry as described in Section 11.
  -/
  /-- §5.2: `opaque_type = application_data`; a protected record with any
  other outer type (other than the change_cipher_spec of §5) is an
  unexpected record type (§5). -/
  | outerType :
      r.opaqueType ≠ ContentType.applicationData →
      r.opaqueType ≠ ContentType.changeCipherSpec →
      ProtectedRecordFault ctx rc r .must Alert.unexpectedMessage
  /- RFC text (verbatim):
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
  -/
  /-- §5: an unprotected change_cipher_spec is dropped only if it is the
  single byte 0x01 inside the window; otherwise "unexpected_message". -/
  | ccs :
      r.opaqueType = ContentType.changeCipherSpec →
      (r.encryptedRecord ≠ [0x01] ∨ ctx.ccsWindow = false) →
      ProtectedRecordFault ctx rc r .must Alert.unexpectedMessage
  /- RFC text (verbatim):
  RFC 8446 Appendix D:
    Prior versions of TLS used the record layer version number
    (TLSPlaintext.legacy_record_version and
    TLSCiphertext.legacy_record_version) for various purposes.  As of
    TLS 1.3, this field is deprecated.  The value of
    TLSPlaintext.legacy_record_version MUST be ignored by all
    implementations.  The value of TLSCiphertext.legacy_record_version is
    included in the additional data for deprotection but MAY otherwise be
    ignored or MAY be validated to match the fixed constant value.

  RFC 8446 5.2:
    legacy_record_version:  The legacy_record_version field is always
       0x0303.  TLS 1.3 TLSCiphertexts are not generated until after
       TLS 1.3 has been negotiated, so there are no historical
       compatibility concerns where other values might be received.  Note
       that the handshake protocol, including the ClientHello and
       ServerHello messages, authenticates the protocol version, so this
       value is redundant.
  -/
  /-- Appendix D: TLSCiphertext.legacy_record_version "MAY otherwise be
  ignored or MAY be validated to match the fixed constant value". No alert
  is named. -/
  | version (a : UInt8) :
      r.opaqueType = ContentType.applicationData →
      r.legacyRecordVersion ≠ Version.tls12 →
      ProtectedRecordFault ctx rc r .may a
  /- RFC text (verbatim):
  RFC 8446 5.3:
    A 64-bit sequence number is maintained separately for reading and
    writing records.  The appropriate sequence number is incremented by
    one after reading or writing each record.  Each sequence number is
    set to zero at the beginning of a connection and whenever the key is
    changed; the first record transmitted under a particular traffic key
    MUST use sequence number 0.

  RFC 8446 5.3:
    Because the size of sequence numbers is 64-bit, they should not wrap.
    If a TLS implementation would need to wrap a sequence number, it MUST
    either rekey (Section 4.6.3) or terminate the connection.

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
  -/
  /-- §5.3: "Because the size of sequence numbers is 64-bit, they should
  not wrap. If a TLS implementation would need to wrap a sequence number,
  it MUST either rekey (Section 4.6.3) or terminate the connection." The
  read key is the peer's to change, so a receiver whose read sequence
  number under the current key has reached 2^64 cannot rekey it and must
  terminate. No alert is named. -/
  | seqWrap (a : UInt8) :
      r.opaqueType = ContentType.applicationData → 2 ^ 64 ≤ ctx.readSeq →
      ProtectedRecordFault ctx rc r .must a
  /- RFC text (verbatim):
  RFC 8446 5.2:
    length:  The length (in bytes) of the following
       TLSCiphertext.encrypted_record, which is the sum of the lengths of
       the content and the padding, plus one for the inner content type,
       plus any expansion added by the AEAD algorithm.  The length
       MUST NOT exceed 2^14 + 256 bytes.  An endpoint that receives a
       record that exceeds this length MUST terminate the connection with
       a "record_overflow" alert.

  RFC 8446 5.2:
    An AEAD algorithm used in TLS 1.3 MUST NOT produce an expansion
    greater than 255 octets.  An endpoint that receives a record from its
    peer with TLSCiphertext.length larger than 2^14 + 256 octets MUST
    terminate the connection with a "record_overflow" alert.  This limit
    is derived from the maximum TLSInnerPlaintext length of 2^14 octets +
    1 octet for ContentType + the maximum AEAD expansion of 255 octets.

  RFC 8446 6.2:
    record_overflow:  A TLSCiphertext record was received that had a
       length more than 2^14 + 256 bytes, or a record decrypted to a
       TLSPlaintext record with more than 2^14 bytes (or some other
       negotiated limit).  This alert should never be observed in
       communication between proper implementations, except when messages
       were corrupted in the network.
  -/
  /-- §5.2: "The length MUST NOT exceed 2^14 + 256 bytes. An endpoint that
  receives a record that exceeds this length MUST terminate the connection
  with a "record_overflow" alert." -/
  | overflow :
      r.opaqueType = ContentType.applicationData →
      2 ^ 14 + 256 < r.encryptedRecord.length →
      ProtectedRecordFault ctx rc r .must Alert.recordOverflow
  /- RFC text (verbatim):
  RFC 8446 5.2:
    If the decryption fails, the receiver MUST terminate the connection
    with a "bad_record_mac" alert.

  RFC 8446 6.2:
    bad_record_mac:  This alert is returned if a record is received which
       cannot be deprotected.  Because AEAD algorithms combine decryption
       and verification, and also to avoid side-channel attacks, this
       alert is used for all deprotection failures.  This alert should
       never be observed in communication between proper implementations,
       except when messages were corrupted in the network.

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

  RFC 8446 4.2.10:
    If the server chooses to accept the "early_data" extension, then it
    MUST comply with the same error-handling requirements specified for
    all records when processing early data records.  Specifically, if the
    server fails to decrypt a 0-RTT record following an accepted
    "early_data" extension, it MUST terminate the connection with a
    "bad_record_mac" alert as per Section 5.2.
  -/
  /-- §5.2: "If the decryption fails, the receiver MUST terminate the
  connection with a "bad_record_mac" alert", except while skipping
  rejected early data (§4.2.10). -/
  | badMac :
      r.opaqueType = ContentType.applicationData → deprotectWith rc ctx r = none →
      ctx.skippingEarlyFailures = false → ctx.skippingEarlyCiphertext = false →
      ProtectedRecordFault ctx rc r .must Alert.badRecordMac
  /- RFC text (verbatim):
  RFC 8446 5.4:
    The padding sent is automatically verified by the record protection
    mechanism; upon successful decryption of a
    TLSCiphertext.encrypted_record, the receiving implementation scans
    the field from the end toward the beginning until it finds a non-zero
    octet.  This non-zero octet is the content type of the message.  This
    padding scheme was selected because it allows padding of any
    encrypted TLS record by an arbitrary size (from zero up to TLS record
    size limits) without introducing new content types.  The design also
    enforces all-zero padding octets, which allows for quick detection of
    padding errors.

  RFC 8446 5.4:
    Implementations MUST limit their scanning to the cleartext returned
    from the AEAD decryption.  If a receiving implementation does not
    find a non-zero octet in the cleartext, it MUST terminate the
    connection with an "unexpected_message" alert.
  -/
  /-- §5.4: "If a receiving implementation does not find a non-zero octet
  in the cleartext, it MUST terminate the connection with an
  "unexpected_message" alert." -/
  | allZero (pt : Bytes) :
      r.opaqueType = ContentType.applicationData → deprotectWith rc ctx r = some pt →
        splitInner pt = none →
      ProtectedRecordFault ctx rc r .must Alert.unexpectedMessage
  /- RFC text (verbatim):
  RFC 8446 5.4:
    The presence of padding does not change the overall record size
    limitations: the full encoded TLSInnerPlaintext MUST NOT exceed 2^14
    + 1 octets.  If the maximum fragment length is reduced -- as, for
    example, by the record_size_limit extension from [RFC8449] -- then
    the reduced limit applies to the full plaintext, including the
    content type and padding.

  RFC 8446 6.2:
    record_overflow:  A TLSCiphertext record was received that had a
       length more than 2^14 + 256 bytes, or a record decrypted to a
       TLSPlaintext record with more than 2^14 bytes (or some other
       negotiated limit).  This alert should never be observed in
       communication between proper implementations, except when messages
       were corrupted in the network.
  -/
  /-- §5.4: "the full encoded TLSInnerPlaintext MUST NOT exceed 2^14 + 1
  octets"; §6.2 "record_overflow: ... a record decrypted to a TLSPlaintext
  record with more than 2^14 bytes". -/
  | innerOverflow (pt : Bytes) :
      r.opaqueType = ContentType.applicationData → deprotectWith rc ctx r = some pt →
        2 ^ 14 + 1 < pt.length →
      ProtectedRecordFault ctx rc r .must Alert.recordOverflow
  /- RFC text (verbatim):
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
  -/
  /-- §5: "An implementation which receives ... a protected
  change_cipher_spec record MUST abort the handshake with an
  "unexpected_message" alert", and an inner type that is not defined is an
  unexpected record type. -/
  | innerType (pt content : Bytes) (t : UInt8) :
      r.opaqueType = ContentType.applicationData → deprotectWith rc ctx r = some pt →
        splitInner pt = some (content, t) →
      (t = ContentType.changeCipherSpec ∨ ¬ ContentType.Defined t) →
      ProtectedRecordFault ctx rc r .must Alert.unexpectedMessage
  /- RFC text (verbatim):
  RFC 8446 5.4:
    Application Data records may contain a zero-length
    TLSInnerPlaintext.content if the sender desires.  This permits
    generation of plausibly sized cover traffic in contexts where the
    presence or absence of activity may be sensitive.  Implementations
    MUST NOT send Handshake and Alert records that have a zero-length
    TLSInnerPlaintext.content; if such a message is received, the
    receiving implementation MUST terminate the connection with an
    "unexpected_message" alert.
  -/
  /-- §5.4: "Implementations MUST NOT send Handshake and Alert records that
  have a zero-length TLSInnerPlaintext.content; if such a message is
  received, the receiving implementation MUST terminate the connection with
  an "unexpected_message" alert." -/
  | emptyContent (pt : Bytes) (t : UInt8) :
      r.opaqueType = ContentType.applicationData → deprotectWith rc ctx r = some pt →
        splitInner pt = some ([], t) →
      (t = ContentType.handshake ∨ t = ContentType.alert) →
      ProtectedRecordFault ctx rc r .must Alert.unexpectedMessage
  /- RFC text (verbatim):
  RFC 8446 5.1:
    Alert messages (Section 6) MUST NOT be fragmented across records, and
    multiple alert messages MUST NOT be coalesced into a single
    TLSPlaintext record.  In other words, a record with an Alert type
    MUST contain exactly one message.

  RFC 8446 6:
    struct {
        AlertLevel level;
        AlertDescription description;
    } Alert;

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
    decode_error:  A message could not be decoded because some field was
       out of the specified range or the length of the message was
       incorrect.  This alert is used for errors where the message does
       not conform to the formal protocol syntax.  This alert should
       never be observed in communication between proper implementations,
       except when messages were corrupted in the network.
  -/
  /-- §5.1: one alert per record (two bytes, §6). -/
  | alertLength (pt content : Bytes) :
      r.opaqueType = ContentType.applicationData → deprotectWith rc ctx r = some pt →
        splitInner pt = some (content, ContentType.alert) →
      content ≠ [] → content.length ≠ 2 →
      ProtectedRecordFault ctx rc r .must Alert.decodeError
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

  RFC 8446 5:
    Implementations MUST NOT send record types not defined in this
    document unless negotiated by some extension.  If a TLS
    implementation receives an unexpected record type, it MUST terminate
    the connection with an "unexpected_message" alert.  New record
    content type values are assigned by IANA in the TLS ContentType
    registry as described in Section 11.

  RFC 8446 6.2:
    unexpected_message:  An inappropriate message (e.g., the wrong
       handshake message, premature Application Data, etc.) was received.
       This alert should never be observed in communication between
       proper implementations.
  -/
  /-- §5.1 interleaving rule. -/
  | interleaved (pt content : Bytes) (t : UInt8) :
      r.opaqueType = ContentType.applicationData → deprotectWith rc ctx r = some pt →
        splitInner pt = some (content, t) →
      ctx.handshakePending = true → t ≠ ContentType.handshake →
      ProtectedRecordFault ctx rc r .must Alert.unexpectedMessage

end Tls
end
