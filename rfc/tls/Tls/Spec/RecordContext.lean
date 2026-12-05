import Tls.Spec.RecordStructures

section
namespace Tls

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

RFC 8446 7.3:
  The traffic keying material is generated from an input traffic secret
  value using:

  [sender]_write_key = HKDF-Expand-Label(Secret, "key", "", key_length)
  [sender]_write_iv  = HKDF-Expand-Label(Secret, "iv", "", iv_length)

  [sender] denotes the sending side.  The value of Secret for each
  record type is shown in the table below.

      +-------------------+---------------------------------------+
      | Record Type       | Secret                                |
      +-------------------+---------------------------------------+
      | 0-RTT Application | client_early_traffic_secret           |
      |                   |                                       |
      | Handshake         | [sender]_handshake_traffic_secret     |
      |                   |                                       |
      | Application Data  | [sender]_application_traffic_secret_N |
      +-------------------+---------------------------------------+
-/
/-- The traffic keys of one direction: none (unprotected TLSPlaintext
records), the client's early key, the sender's handshake key, and
generation `n` of the sender's application key (§2 Figures 1 and 4: "()
Indicates messages protected using keys derived from a
client_early_traffic_secret", "{} ... [sender]_handshake_traffic_secret",
"[] ... [sender]_application_traffic_secret_N"; §7.3). -/
inductive TrafficKey where
  /- RFC text (verbatim):
  RFC 8446 5.1:
    When record protection has not yet been engaged, TLSPlaintext
    structures are written directly onto the wire.  Once record
    protection has started, TLSPlaintext records are protected and sent
    as described in the following section.  Note that Application Data
    records MUST NOT be written to the wire unprotected (see Section 2
    for details).
  -/
  | plaintext
  /- RFC text (verbatim):
  RFC 8446 2.3:
    () Indicates messages protected using keys
       derived from a client_early_traffic_secret.

    {} Indicates messages protected using keys
       derived from a [sender]_handshake_traffic_secret.

    [] Indicates messages protected using keys
       derived from [sender]_application_traffic_secret_N.

  RFC 8446 7.3:
    The traffic keying material is generated from an input traffic secret
    value using:

    [sender]_write_key = HKDF-Expand-Label(Secret, "key", "", key_length)
    [sender]_write_iv  = HKDF-Expand-Label(Secret, "iv", "", iv_length)

    [sender] denotes the sending side.  The value of Secret for each
    record type is shown in the table below.

        +-------------------+---------------------------------------+
        | Record Type       | Secret                                |
        +-------------------+---------------------------------------+
        | 0-RTT Application | client_early_traffic_secret           |
        |                   |                                       |
        | Handshake         | [sender]_handshake_traffic_secret     |
        |                   |                                       |
        | Application Data  | [sender]_application_traffic_secret_N |
        +-------------------+---------------------------------------+
  -/
  | early
  /- RFC text (verbatim):
  RFC 8446 2:
    {} Indicates messages protected using keys
       derived from a [sender]_handshake_traffic_secret.

    [] Indicates messages protected using keys
       derived from [sender]_application_traffic_secret_N.

  RFC 8446 7.3:
    The traffic keying material is generated from an input traffic secret
    value using:

    [sender]_write_key = HKDF-Expand-Label(Secret, "key", "", key_length)
    [sender]_write_iv  = HKDF-Expand-Label(Secret, "iv", "", iv_length)

    [sender] denotes the sending side.  The value of Secret for each
    record type is shown in the table below.

        +-------------------+---------------------------------------+
        | Record Type       | Secret                                |
        +-------------------+---------------------------------------+
        | 0-RTT Application | client_early_traffic_secret           |
        |                   |                                       |
        | Handshake         | [sender]_handshake_traffic_secret     |
        |                   |                                       |
        | Application Data  | [sender]_application_traffic_secret_N |
        +-------------------+---------------------------------------+
  -/
  | handshake
  /- RFC text (verbatim):
  RFC 8446 2:
    {} Indicates messages protected using keys
       derived from a [sender]_handshake_traffic_secret.

    [] Indicates messages protected using keys
       derived from [sender]_application_traffic_secret_N.

  RFC 8446 7.3:
    The traffic keying material is generated from an input traffic secret
    value using:

    [sender]_write_key = HKDF-Expand-Label(Secret, "key", "", key_length)
    [sender]_write_iv  = HKDF-Expand-Label(Secret, "iv", "", iv_length)

    [sender] denotes the sending side.  The value of Secret for each
    record type is shown in the table below.

        +-------------------+---------------------------------------+
        | Record Type       | Secret                                |
        +-------------------+---------------------------------------+
        | 0-RTT Application | client_early_traffic_secret           |
        |                   |                                       |
        | Handshake         | [sender]_handshake_traffic_secret     |
        |                   |                                       |
        | Application Data  | [sender]_application_traffic_secret_N |
        +-------------------+---------------------------------------+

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
  | application (generation : Nat)
  deriving DecidableEq

/- RFC text (verbatim):
RFC 8446 5.1:
  When record protection has not yet been engaged, TLSPlaintext
  structures are written directly onto the wire.  Once record
  protection has started, TLSPlaintext records are protected and sent
  as described in the following section.  Note that Application Data
  records MUST NOT be written to the wire unprotected (see Section 2
  for details).

RFC 8446 5.3:
  A 64-bit sequence number is maintained separately for reading and
  writing records.  The appropriate sequence number is incremented by
  one after reading or writing each record.  Each sequence number is
  set to zero at the beginning of a connection and whenever the key is
  changed; the first record transmitted under a particular traffic key
  MUST use sequence number 0.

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
/-- The receive-side state of the record layer. -/
structure RecordCtx where
  /- RFC text (verbatim):
  RFC 8446 5.1:
    When record protection has not yet been engaged, TLSPlaintext
    structures are written directly onto the wire.  Once record
    protection has started, TLSPlaintext records are protected and sent
    as described in the following section.  Note that Application Data
    records MUST NOT be written to the wire unprotected (see Section 2
    for details).

  RFC 8446 5.2:
    In order to decrypt and verify, the cipher takes as input the key,
    nonce, additional data, and the AEADEncrypted value.  The output is
    either the plaintext or an error indicating that the decryption
    failed.  There is no separate integrity check.  Symbolically,

       plaintext of encrypted_record =
           AEAD-Decrypt(peer_write_key, nonce,
                        additional_data, AEADEncrypted)
  -/
  /-- The peer's write key this endpoint reads with now; `plaintext`
  before record protection starts (§5.1: "Once record protection has
  started, TLSPlaintext records are protected"). Which key it is at each
  point is fixed by `ClientReadKey` / `ServerReadKey`. -/
  readKey : TrafficKey
  /- RFC text (verbatim):
  RFC 8446 5.3:
    A 64-bit sequence number is maintained separately for reading and
    writing records.  The appropriate sequence number is incremented by
    one after reading or writing each record.  Each sequence number is
    set to zero at the beginning of a connection and whenever the key is
    changed; the first record transmitted under a particular traffic key
    MUST use sequence number 0.
  -/
  /-- The read sequence number under `readKey` (§5.3, `ReadRunOk`). -/
  readSeq : Nat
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
  /-- §5: the window in which an unprotected change_cipher_spec is
  dropped: "at any time after the first ClientHello message has been sent
  or received and before the peer's Finished message has been received". -/
  ccsWindow : Bool
  /- RFC text (verbatim):
  RFC 8446 4.2.2:
    When a server is operating statelessly, it may receive an unprotected
    record of type change_cipher_spec between the first and second
    ClientHello (see Section 5).  Since the server is not storing any
    state, this will appear as if it were the first message to be
    received.  Servers operating statelessly MUST ignore these records.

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
  /-- §4.2.2: "Servers operating statelessly MUST ignore these records"
  (a change_cipher_spec before the second ClientHello of a stateless
  retry, which looks like the first message). -/
  statelessServerStart : Bool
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
  /-- A handshake message is partly received (§5.1 interleaving rule). -/
  handshakePending : Bool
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

  RFC 8446 4.2.10:
    If any of these checks fail, the server MUST NOT respond with the
    extension and must discard all the first-flight data using one of the
    first two mechanisms listed above (thus falling back to 1-RTT or
    2-RTT).  If the client attempts a 0-RTT handshake but the server
    rejects it, the server will generally not have the 0-RTT record
    protection keys and must instead use trial decryption (either with
    the 1-RTT handshake keys or by looking for a cleartext ClientHello in
    the case of a HelloRetryRequest) to find the first non-0-RTT message.
  -/
  /-- §4.2.10: the server rejected 0-RTT and is skipping early data:
  records whose deprotection fails are discarded (first bullet: "discarding records
  which fail deprotection (up to the configured max_early_data_size)").
  The configured bound is the server's choice; past it this flag is off. -/
  skippingEarlyFailures : Bool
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

  RFC 8446 4.2.10:
    If any of these checks fail, the server MUST NOT respond with the
    extension and must discard all the first-flight data using one of the
    first two mechanisms listed above (thus falling back to 1-RTT or
    2-RTT).  If the client attempts a 0-RTT handshake but the server
    rejects it, the server will generally not have the 0-RTT record
    protection keys and must instead use trial decryption (either with
    the 1-RTT handshake keys or by looking for a cleartext ClientHello in
    the case of a HelloRetryRequest) to find the first non-0-RTT message.
  -/
  /-- §4.2.10 second bullet: after a HelloRetryRequest that rejected 0-RTT
  the server skips "all records with an external content type of
  "application_data" (indicating that they are encrypted), up to the
  configured max_early_data_size". -/
  skippingEarlyCiphertext : Bool

/- RFC text (verbatim):
RFC 8446 5.1:
  When record protection has not yet been engaged, TLSPlaintext
  structures are written directly onto the wire.  Once record
  protection has started, TLSPlaintext records are protected and sent
  as described in the following section.  Note that Application Data
  records MUST NOT be written to the wire unprotected (see Section 2
  for details).
-/
/-- Record protection is engaged for this direction. -/
def RecordCtx.readProtected (ctx : RecordCtx) : Bool := ctx.readKey != .plaintext

/- RFC text (verbatim):
RFC 8446 5.2:
  AEAD algorithms take as input a single key, a nonce, a plaintext, and
  "additional data" to be included in the authentication check, as
  described in Section 2.1 of [RFC5116].  The key is either the
  client_write_key or the server_write_key, the nonce is derived from
  the sequence number and the client_write_iv or server_write_iv (see
  Section 5.3), and the additional data input is the record header.

RFC 8446 5.2:
  In order to decrypt and verify, the cipher takes as input the key,
  nonce, additional data, and the AEADEncrypted value.  The output is
  either the plaintext or an error indicating that the decryption
  failed.  There is no separate integrity check.  Symbolically,

     plaintext of encrypted_record =
         AEAD-Decrypt(peer_write_key, nonce,
                      additional_data, AEADEncrypted)

RFC 8446 5.3:
  Each AEAD algorithm will specify a range of possible lengths for the
  per-record nonce, from N_MIN bytes to N_MAX bytes of input [RFC5116].
  The length of the TLS per-record nonce (iv_length) is set to the
  larger of 8 bytes and N_MIN for the AEAD algorithm (see [RFC5116],
  Section 4).  An AEAD algorithm where N_MAX is less than 8 bytes
  MUST NOT be used with TLS.  The per-record nonce for the AEAD
  construction is formed as follows:

  1.  The 64-bit record sequence number is encoded in network byte
      order and padded to the left with zeros to iv_length.

  2.  The padded sequence number is XORed with either the static
      client_write_iv or server_write_iv (depending on the role).

  The resulting quantity (of length iv_length) is used as the
  per-record nonce.

RFC 8446 7.3:
  The traffic keying material is generated from an input traffic secret
  value using:

  [sender]_write_key = HKDF-Expand-Label(Secret, "key", "", key_length)
  [sender]_write_iv  = HKDF-Expand-Label(Secret, "iv", "", iv_length)

  [sender] denotes the sending side.  The value of Secret for each
  record type is shown in the table below.

      +-------------------+---------------------------------------+
      | Record Type       | Secret                                |
      +-------------------+---------------------------------------+
      | 0-RTT Application | client_early_traffic_secret           |
      |                   |                                       |
      | Handshake         | [sender]_handshake_traffic_secret     |
      |                   |                                       |
      | Application Data  | [sender]_application_traffic_secret_N |
      +-------------------+---------------------------------------+
-/
/-- The AEAD of each of the peer's traffic keys, inputs from §5.2 and §7.3:
`decrypt k nonce additional_data AEADEncrypted` is
"AEAD-Decrypt(peer_write_key, nonce, additional_data, AEADEncrypted)",
`none` when "decryption failed", and `iv k` is that key's write_iv. -/
structure ReadCrypto where
  /- RFC text (verbatim):
  RFC 8446 5.2:
    In order to decrypt and verify, the cipher takes as input the key,
    nonce, additional data, and the AEADEncrypted value.  The output is
    either the plaintext or an error indicating that the decryption
    failed.  There is no separate integrity check.  Symbolically,

       plaintext of encrypted_record =
           AEAD-Decrypt(peer_write_key, nonce,
                        additional_data, AEADEncrypted)
  -/
  decrypt : TrafficKey → Bytes → Bytes → Bytes → Option Bytes
  /- RFC text (verbatim):
  RFC 8446 7.3:
    The traffic keying material is generated from an input traffic secret
    value using:

    [sender]_write_key = HKDF-Expand-Label(Secret, "key", "", key_length)
    [sender]_write_iv  = HKDF-Expand-Label(Secret, "iv", "", iv_length)

    [sender] denotes the sending side.  The value of Secret for each
    record type is shown in the table below.

        +-------------------+---------------------------------------+
        | Record Type       | Secret                                |
        +-------------------+---------------------------------------+
        | 0-RTT Application | client_early_traffic_secret           |
        |                   |                                       |
        | Handshake         | [sender]_handshake_traffic_secret     |
        |                   |                                       |
        | Application Data  | [sender]_application_traffic_secret_N |
        +-------------------+---------------------------------------+

  RFC 8446 5.3:
    Each AEAD algorithm will specify a range of possible lengths for the
    per-record nonce, from N_MIN bytes to N_MAX bytes of input [RFC5116].
    The length of the TLS per-record nonce (iv_length) is set to the
    larger of 8 bytes and N_MIN for the AEAD algorithm (see [RFC5116],
    Section 4).  An AEAD algorithm where N_MAX is less than 8 bytes
    MUST NOT be used with TLS.  The per-record nonce for the AEAD
    construction is formed as follows:

    1.  The 64-bit record sequence number is encoded in network byte
        order and padded to the left with zeros to iv_length.

    2.  The padded sequence number is XORed with either the static
        client_write_iv or server_write_iv (depending on the role).

    The resulting quantity (of length iv_length) is used as the
    per-record nonce.
  -/
  iv : TrafficKey → Bytes
  /- RFC text (verbatim):
  RFC 8446 5.3:
    Each AEAD algorithm will specify a range of possible lengths for the
    per-record nonce, from N_MIN bytes to N_MAX bytes of input [RFC5116].
    The length of the TLS per-record nonce (iv_length) is set to the
    larger of 8 bytes and N_MIN for the AEAD algorithm (see [RFC5116],
    Section 4).  An AEAD algorithm where N_MAX is less than 8 bytes
    MUST NOT be used with TLS.  The per-record nonce for the AEAD
    construction is formed as follows:

    1.  The 64-bit record sequence number is encoded in network byte
        order and padded to the left with zeros to iv_length.

    2.  The padded sequence number is XORed with either the static
        client_write_iv or server_write_iv (depending on the role).

    The resulting quantity (of length iv_length) is used as the
    per-record nonce.
  -/
  /-- §5.3: AEAD nonce bounds and the actual IV length. -/
  nonceMin : TrafficKey → Nat
  /- RFC text (verbatim):
  RFC 8446 5.3:
    Each AEAD algorithm will specify a range of possible lengths for the
    per-record nonce, from N_MIN bytes to N_MAX bytes of input [RFC5116].
    The length of the TLS per-record nonce (iv_length) is set to the
    larger of 8 bytes and N_MIN for the AEAD algorithm (see [RFC5116],
    Section 4).  An AEAD algorithm where N_MAX is less than 8 bytes
    MUST NOT be used with TLS.  The per-record nonce for the AEAD
    construction is formed as follows:

    1.  The 64-bit record sequence number is encoded in network byte
        order and padded to the left with zeros to iv_length.

    2.  The padded sequence number is XORed with either the static
        client_write_iv or server_write_iv (depending on the role).

    The resulting quantity (of length iv_length) is used as the
    per-record nonce.
  -/
  nonceMax : TrafficKey → Nat
  /- RFC text (verbatim):
  RFC 8446 5.3:
    Each AEAD algorithm will specify a range of possible lengths for the
    per-record nonce, from N_MIN bytes to N_MAX bytes of input [RFC5116].
    The length of the TLS per-record nonce (iv_length) is set to the
    larger of 8 bytes and N_MIN for the AEAD algorithm (see [RFC5116],
    Section 4).  An AEAD algorithm where N_MAX is less than 8 bytes
    MUST NOT be used with TLS.  The per-record nonce for the AEAD
    construction is formed as follows:

    1.  The 64-bit record sequence number is encoded in network byte
        order and padded to the left with zeros to iv_length.

    2.  The padded sequence number is XORed with either the static
        client_write_iv or server_write_iv (depending on the role).

    The resulting quantity (of length iv_length) is used as the
    per-record nonce.
  -/
  nonceParameters : ∀ k, k ≠ .plaintext → AeadNonceParametersOk (nonceMin k) (nonceMax k)
  /- RFC text (verbatim):
  RFC 8446 5.3:
    Each AEAD algorithm will specify a range of possible lengths for the
    per-record nonce, from N_MIN bytes to N_MAX bytes of input [RFC5116].
    The length of the TLS per-record nonce (iv_length) is set to the
    larger of 8 bytes and N_MIN for the AEAD algorithm (see [RFC5116],
    Section 4).  An AEAD algorithm where N_MAX is less than 8 bytes
    MUST NOT be used with TLS.  The per-record nonce for the AEAD
    construction is formed as follows:

    1.  The 64-bit record sequence number is encoded in network byte
        order and padded to the left with zeros to iv_length.

    2.  The padded sequence number is XORed with either the static
        client_write_iv or server_write_iv (depending on the role).

    The resulting quantity (of length iv_length) is used as the
    per-record nonce.
  -/
  ivSize : ∀ k, k ≠ .plaintext → (iv k).length = ivLength (nonceMin k)

/- RFC text (verbatim):
RFC 8446 5.2:
  AEAD algorithms take as input a single key, a nonce, a plaintext, and
  "additional data" to be included in the authentication check, as
  described in Section 2.1 of [RFC5116].  The key is either the
  client_write_key or the server_write_key, the nonce is derived from
  the sequence number and the client_write_iv or server_write_iv (see
  Section 5.3), and the additional data input is the record header.

RFC 8446 5.2:
  I.e.,

     additional_data = TLSCiphertext.opaque_type ||
                       TLSCiphertext.legacy_record_version ||
                       TLSCiphertext.length

RFC 8446 5.2:
  In order to decrypt and verify, the cipher takes as input the key,
  nonce, additional data, and the AEADEncrypted value.  The output is
  either the plaintext or an error indicating that the decryption
  failed.  There is no separate integrity check.  Symbolically,

     plaintext of encrypted_record =
         AEAD-Decrypt(peer_write_key, nonce,
                      additional_data, AEADEncrypted)

RFC 8446 5.3:
  Each AEAD algorithm will specify a range of possible lengths for the
  per-record nonce, from N_MIN bytes to N_MAX bytes of input [RFC5116].
  The length of the TLS per-record nonce (iv_length) is set to the
  larger of 8 bytes and N_MIN for the AEAD algorithm (see [RFC5116],
  Section 4).  An AEAD algorithm where N_MAX is less than 8 bytes
  MUST NOT be used with TLS.  The per-record nonce for the AEAD
  construction is formed as follows:

  1.  The 64-bit record sequence number is encoded in network byte
      order and padded to the left with zeros to iv_length.

  2.  The padded sequence number is XORed with either the static
      client_write_iv or server_write_iv (depending on the role).

  The resulting quantity (of length iv_length) is used as the
  per-record nonce.
-/
/-- §5.2, §5.3: the deprotection of a received record: "plaintext of
encrypted_record = AEAD-Decrypt(peer_write_key, nonce, additional_data,
AEADEncrypted)" with the receiver's current read key, the per-record nonce
of its read sequence number ("XORed with either the static client_write_iv
or server_write_iv (depending on the role)"), and the record header as
additional_data. -/
def deprotectWith (rc : ReadCrypto) (ctx : RecordCtx) (r : TLSCiphertext) : Option Bytes :=
  rc.decrypt ctx.readKey (recordNonce (rc.iv ctx.readKey) ctx.readSeq) (additionalData r)
    r.encryptedRecord

end Tls
end
