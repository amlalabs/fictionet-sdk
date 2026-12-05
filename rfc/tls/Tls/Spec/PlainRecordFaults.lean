import Tls.Spec.ReceiverOutcomes
import Tls.Spec.RecordContext
import Tls.Spec.VersionAndTypes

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
/-- What a receiver does with one record. -/
inductive RecordOutcome where
  /- RFC text (verbatim):
  RFC 8446 5:
    The TLS record protocol takes messages to be transmitted, fragments
    the data into manageable blocks, protects the records, and transmits
    the result.  Received data is verified, decrypted, reassembled, and
    then delivered to higher-level clients.
  -/
  /-- Content of the given type, passed up. -/
  | deliver (ctype : UInt8) (content : Bytes)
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
  /-- Dropped without processing (allowed change_cipher_spec, skipped
  early data). -/
  | drop
  /- RFC text (verbatim):
  RFC 8446 6.2:
    Error handling in TLS is very simple.  When an error is detected, the
    detecting party sends a message to its peer.  Upon transmission or
    receipt of a fatal alert message, both parties MUST immediately close
    the connection.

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
  /-- Send this fatal alert and close the connection. -/
  | reject (alert : UInt8)
  /- RFC text (verbatim):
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
  /-- Close the connection without an alert (§6.2, see `Receive`). -/
  | close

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
  Implementations MUST NOT send zero-length fragments of Handshake
  types, even if those fragments contain padding.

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

RFC 8446 5.1:
  length:  The length (in bytes) of the following
     TLSPlaintext.fragment.  The length MUST NOT exceed 2^14 bytes.  An
     endpoint that receives a record that exceeds this length MUST
     terminate the connection with a "record_overflow" alert.
-/
/-- §5, §5.1: rules on a record received while the read side is
unprotected. -/
inductive PlainRecordFault (ctx : RecordCtx) (r : TLSPlaintext) : Strength → UInt8 → Prop where
  /- RFC text (verbatim):
  RFC 8446 5:
    Implementations MUST NOT send record types not defined in this
    document unless negotiated by some extension.  If a TLS
    implementation receives an unexpected record type, it MUST terminate
    the connection with an "unexpected_message" alert.  New record
    content type values are assigned by IANA in the TLS ContentType
    registry as described in Section 11.
  -/
  /-- §5: "If a TLS implementation receives an unexpected record type, it
  MUST terminate the connection with an "unexpected_message" alert." -/
  | undefinedType :
      ¬ ContentType.Defined r.ctype →
      PlainRecordFault ctx r .must Alert.unexpectedMessage
  /- RFC text (verbatim):
  RFC 8446 5.1:
    Application Data messages contain data that is opaque to TLS.
    Application Data messages are always protected.  Zero-length
    fragments of Application Data MAY be sent, as they are potentially
    useful as a traffic analysis countermeasure.  Application Data
    fragments MAY be split across multiple records or coalesced into a
    single record.

  RFC 8446 5.1:
    When record protection has not yet been engaged, TLSPlaintext
    structures are written directly onto the wire.  Once record
    protection has started, TLSPlaintext records are protected and sent
    as described in the following section.  Note that Application Data
    records MUST NOT be written to the wire unprotected (see Section 2
    for details).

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
  /-- §5.1: "Application Data messages are always protected"; §6.2
  "unexpected_message: An inappropriate message (e.g., the wrong handshake
  message, premature Application Data, etc.) was received." -/
  | plainApplicationData :
      r.ctype = ContentType.applicationData → ctx.skippingEarlyCiphertext = false →
      PlainRecordFault ctx r .must Alert.unexpectedMessage
  /- RFC text (verbatim):
  RFC 8446 5.1:
    length:  The length (in bytes) of the following
       TLSPlaintext.fragment.  The length MUST NOT exceed 2^14 bytes.  An
       endpoint that receives a record that exceeds this length MUST
       terminate the connection with a "record_overflow" alert.
  -/
  /-- §5.1: "The length MUST NOT exceed 2^14 bytes. An endpoint that
  receives a record that exceeds this length MUST terminate the connection
  with a "record_overflow" alert." -/
  | overflow :
      2 ^ 14 < r.fragment.length →
      ¬ (r.ctype = ContentType.applicationData ∧ ctx.skippingEarlyCiphertext = true) →
      PlainRecordFault ctx r .must Alert.recordOverflow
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

  RFC 8446 5.2:
    length:  The length (in bytes) of the following
       TLSCiphertext.encrypted_record, which is the sum of the lengths of
       the content and the padding, plus one for the inner content type,
       plus any expansion added by the AEAD algorithm.  The length
       MUST NOT exceed 2^14 + 256 bytes.  An endpoint that receives a
       record that exceeds this length MUST terminate the connection with
       a "record_overflow" alert.
  -/
  /-- A skipped early data record is a TLSCiphertext (§4.2.10: an external
  content type of application_data indicates "that they are encrypted"),
  whose limit is 2^14 + 256 (§5.2). -/
  | overflowSkipped :
      r.ctype = ContentType.applicationData → ctx.skippingEarlyCiphertext = true →
      2 ^ 14 + 256 < r.fragment.length →
      PlainRecordFault ctx r .must Alert.recordOverflow
  /- RFC text (verbatim):
  RFC 8446 5.1:
    Implementations MUST NOT send zero-length fragments of Handshake
    types, even if those fragments contain padding.

  RFC 8446 5.4:
    Application Data records may contain a zero-length
    TLSInnerPlaintext.content if the sender desires.  This permits
    generation of plausibly sized cover traffic in contexts where the
    presence or absence of activity may be sensitive.  Implementations
    MUST NOT send Handshake and Alert records that have a zero-length
    TLSInnerPlaintext.content; if such a message is received, the
    receiving implementation MUST terminate the connection with an
    "unexpected_message" alert.

  RFC 8446 6.2:
    unexpected_message:  An inappropriate message (e.g., the wrong
       handshake message, premature Application Data, etc.) was received.
       This alert should never be observed in communication between
       proper implementations.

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
  /-- §5.1: "Implementations MUST NOT send zero-length fragments of
  Handshake types". The RFC names no alert for an unprotected one; it is
  an inappropriate message (§6.2 "unexpected_message", the alert §5.4 uses
  for the protected case) and an out-of-range length (§6
  "decode_error"). -/
  | emptyHandshake (a : UInt8) :
      r.ctype = ContentType.handshake → r.fragment = [] →
      (a = Alert.unexpectedMessage ∨ a = Alert.decodeError) →
      PlainRecordFault ctx r .must a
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
  /-- §5.1: "a record with an Alert type MUST contain exactly one message",
  and an Alert is two bytes (§6). Any other length "cannot be parsed
  according to the syntax" (§6). -/
  | alertLength :
      r.ctype = ContentType.alert → r.fragment.length ≠ 2 →
      PlainRecordFault ctx r .must Alert.decodeError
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
  /-- §5: "An implementation which receives any other change_cipher_spec
  value ... MUST abort the handshake with an "unexpected_message"
  alert." -/
  | ccsValue :
      r.ctype = ContentType.changeCipherSpec → r.fragment ≠ [0x01] →
      PlainRecordFault ctx r .must Alert.unexpectedMessage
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

  RFC 8446 4.2.2:
    When a server is operating statelessly, it may receive an unprotected
    record of type change_cipher_spec between the first and second
    ClientHello (see Section 5).  Since the server is not storing any
    state, this will appear as if it were the first message to be
    received.  Servers operating statelessly MUST ignore these records.
  -/
  /-- §5: "If an implementation detects a change_cipher_spec record
  received before the first ClientHello message or after the peer's
  Finished message, it MUST be treated as an unexpected record type". -/
  | ccsOutsideWindow :
      r.ctype = ContentType.changeCipherSpec → ctx.ccsWindow = false →
      ctx.statelessServerStart = false →
      PlainRecordFault ctx r .must Alert.unexpectedMessage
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

  RFC 8446 6.2:
    unexpected_message:  An inappropriate message (e.g., the wrong
       handshake message, premature Application Data, etc.) was received.
       This alert should never be observed in communication between
       proper implementations.
  -/
  /-- §5.1: "if a handshake message is split over two or more records,
  there MUST NOT be any other records between them." A record of another
  type there is an inappropriate message (§6.2 "unexpected_message"). The
  exception is §5's change_cipher_spec of the single byte 0x01 inside
  its window or at stateless-server startup under §4.2.2. The receiver
  drops it without further processing, also during handshake reassembly. -/
  | interleaved :
      ctx.handshakePending = true → r.ctype ≠ ContentType.handshake →
      ¬ (r.ctype = ContentType.changeCipherSpec ∧ r.fragment = [0x01] ∧
          (ctx.ccsWindow = true ∨ ctx.statelessServerStart = true)) →
      PlainRecordFault ctx r .must Alert.unexpectedMessage

end Tls
end
