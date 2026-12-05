import CryptoSpec.Tls13
import Tls.Spec.ExtensionBodies
import Tls.Spec.HandshakeMessages
import X509.Spec.Algorithms

section
namespace Tls

/-! ## §4.4.1 Transcript, §4.4.3 signed content, §4.2.11.2 Truncate -/

/- RFC text (verbatim):
RFC 8446 4.4.1:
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
/-- §4.4.1: the synthetic `message_hash` message that replaces ClientHello1
after a HelloRetryRequest: `message_hash || 00 00 Hash.length ||
Hash(ClientHello1)`. `digest` is `Hash(ClientHello1)`. -/
def messageHash (digest : Bytes) : Bytes :=
  handshakeG.enc ⟨HsType.messageHash, digest⟩

/- RFC text (verbatim):
RFC 8446 4.1.3:
  For reasons of backward compatibility with middleboxes (see
  Appendix D.4), the HelloRetryRequest message uses the same structure
  as the ServerHello, but with Random set to the special value of the
  SHA-256 of "HelloRetryRequest":

    CF 21 AD 74 E5 9A 61 11 BE 1D 8C 02 1E 65 B8 91
    C2 A2 11 16 7A BB 8C 5E 07 9E 09 E2 C8 A8 33 9C

  Upon receiving a message with type server_hello, implementations MUST
  first examine the Random value and, if it matches this value, process
  it as described in Section 4.1.4).

RFC 8446 4.1.4:
  The server will send this message in response to a ClientHello
  message if it is able to find an acceptable set of parameters but the
  ClientHello does not contain sufficient information to proceed with
  the handshake.  As discussed in Section 4.1.3, the HelloRetryRequest
  has the same format as a ServerHello message, and the legacy_version,
  legacy_session_id_echo, cipher_suite, and legacy_compression_method
  fields have the same meaning.  However, for convenience we discuss
  "HelloRetryRequest" throughout this document as if it were a distinct
  message.
-/
/-- §4.1.3, §4.1.4: an encoded handshake message is a HelloRetryRequest:
type server_hello whose Random (body bytes 2 to 33, after the two-byte
legacy_version) is the special value. -/
def Handshake.isRetry (m : Handshake) : Bool :=
  m.msgType == HsType.serverHello && (m.body.drop 2).take 32 == helloRetryRequestRandom

/- RFC text (verbatim):
RFC 8446 4.4.1:
  Many of the cryptographic computations in TLS make use of a
  transcript hash.  This value is computed by hashing the concatenation
  of each included handshake message, including the handshake message
  header carrying the handshake message type and length fields, but not
  including record layer headers.  I.e.,

   Transcript-Hash(M1, M2, ... Mn) = Hash(M1 || M2 || ... || Mn)

RFC 8446 4.4.1:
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
/-- §4.4.1: the bytes hashed by `Transcript-Hash(M1, ..., Mn)` for the
messages `msgs`, in order from the first ClientHello on: "the
concatenation of each included handshake message, including the handshake
message header carrying the handshake message type and length fields, but
not including record layer headers". `hash` is the Hash of the handshake.
"As an exception to this general rule, when the server responds to a
ClientHello with a HelloRetryRequest, the value of ClientHello1 is replaced
with a special synthetic handshake message of handshake type
"message_hash" containing Hash(ClientHello1)". -/
def transcriptBytes (hash : Bytes → Bytes) : List Handshake → Bytes
  | ch1 :: hrr :: rest =>
    if hrr.isRetry then
      messageHash (hash (handshakeG.enc ch1)) ++ (hrr :: rest).flatMap handshakeG.enc
    else (ch1 :: hrr :: rest).flatMap handshakeG.enc
  | msgs => msgs.flatMap handshakeG.enc

/- RFC text (verbatim):
RFC 8446 4.4.1:
  Many of the cryptographic computations in TLS make use of a
  transcript hash.  This value is computed by hashing the concatenation
  of each included handshake message, including the handshake message
  header carrying the handshake message type and length fields, but not
  including record layer headers.  I.e.,

   Transcript-Hash(M1, M2, ... Mn) = Hash(M1 || M2 || ... || Mn)

RFC 8446 4.4.1:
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
/-- §4.4.1 `Transcript-Hash(M1, ..., Mn) = Hash(M1 || M2 || ... || Mn)`,
with the message_hash exception (`transcriptBytes`). -/
def transcriptHash (hash : Bytes → Bytes) (msgs : List Handshake) : Bytes :=
  hash (transcriptBytes hash msgs)

/- RFC text (verbatim):
RFC 8446 4.4.1:
  For concreteness, the transcript hash is always taken from the
  following sequence of handshake messages, starting at the first
  ClientHello and including only those messages that were sent:
  ClientHello, HelloRetryRequest, ClientHello, ServerHello,
  EncryptedExtensions, server CertificateRequest, server Certificate,
  server CertificateVerify, server Finished, EndOfEarlyData, client
  Certificate, client CertificateVerify, client Finished.
-/
/-- §4.4.1: the order of messages in the transcript: "the transcript hash
is always taken from the following sequence of handshake messages,
starting at the first ClientHello and including only those messages that
were sent: ClientHello, HelloRetryRequest, ClientHello, ServerHello,
EncryptedExtensions, server CertificateRequest, server Certificate, server
CertificateVerify, server Finished, EndOfEarlyData, client Certificate,
client CertificateVerify, client Finished". -/
def transcriptOrder : List UInt8 :=
  [HsType.clientHello, HsType.serverHello, HsType.clientHello,
   HsType.serverHello, HsType.encryptedExtensions, HsType.certificateRequest,
   HsType.certificate, HsType.certificateVerify, HsType.finished,
   HsType.endOfEarlyData, HsType.certificate, HsType.certificateVerify,
   HsType.finished]

/- RFC text (verbatim):
RFC 8446 4.4:
  The computations for the Authentication messages all uniformly take
  the following inputs:

  -  The certificate and signing key to be used.

  -  A Handshake Context consisting of the set of messages to be
     included in the transcript hash.

  -  A Base Key to be used to compute a MAC key.

  Based on these inputs, the messages then contain:

  Certificate:  The certificate to be used for authentication, and any
     supporting certificates in the chain.  Note that certificate-based
     client authentication is not available in PSK handshake flows
     (including 0-RTT).

  CertificateVerify:  A signature over the value
     Transcript-Hash(Handshake Context, Certificate).

  Finished:  A MAC over the value Transcript-Hash(Handshake Context,
     Certificate, CertificateVerify) using a MAC key derived from the
     Base Key.

RFC 8446 4.4:
  The following table defines the Handshake Context and MAC Base Key
  for each scenario:

RFC 8446 4.4:
  +-----------+-------------------------+-----------------------------+
  | Mode      | Handshake Context       | Base Key                    |
  +-----------+-------------------------+-----------------------------+
  | Server    | ClientHello ... later   | server_handshake_traffic_   |
  |           | of EncryptedExtensions/ | secret                      |
  |           | CertificateRequest      |                             |
  |           |                         |                             |
  | Client    | ClientHello ... later   | client_handshake_traffic_   |
  |           | of server               | secret                      |
  |           | Finished/EndOfEarlyData |                             |
  |           |                         |                             |
  | Post-     | ClientHello ... client  | client_application_traffic_ |
  | Handshake | Finished +              | secret_N                    |
  |           | CertificateRequest      |                             |
  +-----------+-------------------------+-----------------------------+

RFC 8446 4.4.1:
  In general, implementations can implement the transcript by keeping a
  running transcript hash value based on the negotiated hash.  Note,
  however, that subsequent post-handshake authentications do not
  include each other, just the messages through the end of the main
  handshake.
-/
/-- §4.4: the messages an authentication message (CertificateVerify,
Finished) covers before itself. The §4.4 table: the Handshake Context is
"ClientHello ... later of EncryptedExtensions/CertificateRequest" for the
server, "ClientHello ... later of server Finished/EndOfEarlyData" for the
client, and "ClientHello ... client Finished + CertificateRequest" after the
handshake; then come the Certificate (for CertificateVerify, "A signature
over the value Transcript-Hash(Handshake Context, Certificate)") and the
Certificate and CertificateVerify (for Finished, "Transcript-Hash(Handshake
Context, Certificate*, CertificateVerify*)").

* `main msgs`: in the main handshake, every main-handshake message of the
  connection before this one, sent or received, in order. These are
  exactly the messages before it in the §4.4.1 sequence, and the four
  Handshake Contexts of the table followed by Certificate and
  CertificateVerify are such prefixes. KeyUpdate and NewSessionTicket are
  never in it (they are in no §4.4.1 sequence).
* `post main request answer`: a post-handshake authentication: the main
  handshake's messages through the client Finished, then the
  CertificateRequest it answers, then the client's messages of this answer
  before this one ("subsequent post-handshake authentications do not
  include each other, just the messages through the end of the main
  handshake", §4.4.1). -/
inductive AuthContext where
  /- RFC text (verbatim):
  RFC 8446 4.4:
    The following table defines the Handshake Context and MAC Base Key
    for each scenario:

  RFC 8446 4.4:
    +-----------+-------------------------+-----------------------------+
    | Mode      | Handshake Context       | Base Key                    |
    +-----------+-------------------------+-----------------------------+
    | Server    | ClientHello ... later   | server_handshake_traffic_   |
    |           | of EncryptedExtensions/ | secret                      |
    |           | CertificateRequest      |                             |
    |           |                         |                             |
    | Client    | ClientHello ... later   | client_handshake_traffic_   |
    |           | of server               | secret                      |
    |           | Finished/EndOfEarlyData |                             |
    |           |                         |                             |
    | Post-     | ClientHello ... client  | client_application_traffic_ |
    | Handshake | Finished +              | secret_N                    |
    |           | CertificateRequest      |                             |
    +-----------+-------------------------+-----------------------------+

  RFC 8446 4.4.1:
    For concreteness, the transcript hash is always taken from the
    following sequence of handshake messages, starting at the first
    ClientHello and including only those messages that were sent:
    ClientHello, HelloRetryRequest, ClientHello, ServerHello,
    EncryptedExtensions, server CertificateRequest, server Certificate,
    server CertificateVerify, server Finished, EndOfEarlyData, client
    Certificate, client CertificateVerify, client Finished.
  -/
  | main (msgs : List Handshake)
  /- RFC text (verbatim):
  RFC 8446 4.4:
    The following table defines the Handshake Context and MAC Base Key
    for each scenario:

  RFC 8446 4.4:
    +-----------+-------------------------+-----------------------------+
    | Mode      | Handshake Context       | Base Key                    |
    +-----------+-------------------------+-----------------------------+
    | Server    | ClientHello ... later   | server_handshake_traffic_   |
    |           | of EncryptedExtensions/ | secret                      |
    |           | CertificateRequest      |                             |
    |           |                         |                             |
    | Client    | ClientHello ... later   | client_handshake_traffic_   |
    |           | of server               | secret                      |
    |           | Finished/EndOfEarlyData |                             |
    |           |                         |                             |
    | Post-     | ClientHello ... client  | client_application_traffic_ |
    | Handshake | Finished +              | secret_N                    |
    |           | CertificateRequest      |                             |
    +-----------+-------------------------+-----------------------------+

  RFC 8446 4.4.1:
    In general, implementations can implement the transcript by keeping a
    running transcript hash value based on the negotiated hash.  Note,
    however, that subsequent post-handshake authentications do not
    include each other, just the messages through the end of the main
    handshake.
  -/
  | post (main : List Handshake) (request : Handshake) (answer : List Handshake)

/- No RFC rule: accessor: the messages a context covers, in order -/
/-- The messages `Transcript-Hash` covers for this context. -/
def AuthContext.msgs : AuthContext → List Handshake
  | .main m => m
  | .post m r a => m ++ [r] ++ a

/- RFC text (verbatim):
RFC 9001 8.2:
  Negotiating the quic_transport_parameters extension causes the
  EndOfEarlyData to be removed; see Section 8.3.

RFC 9001 8.3:
  The TLS EndOfEarlyData message is not used with QUIC.  QUIC does not
  rely on this message to mark the end of 0-RTT data or to signal the
  change to Handshake keys.

  Clients MUST NOT send the EndOfEarlyData message.  A server MUST
  treat receipt of a CRYPTO frame in a 0-RTT packet as a connection
  error of type PROTOCOL_VIOLATION.

  As a result, EndOfEarlyData does not appear in the TLS handshake
  transcript.
-/
/-- RFC 9001 §8.2: the transcript's EncryptedExtensions negotiates
quic_transport_parameters. -/
def TranscriptQuic (m : List Handshake) : Prop :=
  ∃ x ∈ m, x.msgType = HsType.encryptedExtensions ∧
    ∃ es, encryptedExtensionsG.Parses x.body es ∧ HasExt es ExtType.quicTransportParameters

/- RFC text (verbatim):
RFC 8446 4.4.1:
  For concreteness, the transcript hash is always taken from the
  following sequence of handshake messages, starting at the first
  ClientHello and including only those messages that were sent:
  ClientHello, HelloRetryRequest, ClientHello, ServerHello,
  EncryptedExtensions, server CertificateRequest, server Certificate,
  server CertificateVerify, server Finished, EndOfEarlyData, client
  Certificate, client CertificateVerify, client Finished.

RFC 8446 4.4.1:
  In general, implementations can implement the transcript by keeping a
  running transcript hash value based on the negotiated hash.  Note,
  however, that subsequent post-handshake authentications do not
  include each other, just the messages through the end of the main
  handshake.

RFC 8446 4.6.2:
  Note: Because client authentication could involve prompting the user,
  servers MUST be prepared for some delay, including receiving an
  arbitrary number of other messages between sending the
  CertificateRequest and receiving a response.  In addition, clients
  which receive multiple CertificateRequests in close succession MAY
  respond to them in a different order than they were received (the
  certificate_request_context value allows the server to disambiguate
  the responses).

RFC 9001 8.3:
  As a result, EndOfEarlyData does not appear in the TLS handshake
  transcript.
-/
/-- §4.4.1: the messages follow the §4.4.1 sequence; a post-handshake
context has a complete main handshake (ending at the client Finished), a
CertificateRequest, and an answer of Certificate then CertificateVerify
(§4.6.2). Over QUIC "EndOfEarlyData does not appear in the TLS handshake
transcript" (RFC 9001 §8.3). -/
def AuthContext.Ordered : AuthContext → Prop
  | .main m =>
    (m.map (·.msgType)).Sublist transcriptOrder ∧
    (m.map (·.msgType)).head? = some HsType.clientHello ∧
    (TranscriptQuic m → HsType.endOfEarlyData ∉ m.map (·.msgType)) ∧
    (∀ x ∈ m, handshakeG.syn x)
  | .post m r a =>
    (m.map (·.msgType)).Sublist transcriptOrder ∧
    (m.map (·.msgType)).head? = some HsType.clientHello ∧
    (TranscriptQuic m → HsType.endOfEarlyData ∉ m.map (·.msgType)) ∧
    (m.map (·.msgType)).getLast? = some HsType.finished ∧
    ((m.map (·.msgType)).filter (· == HsType.finished)).length = 2 ∧
    (∀ x ∈ m, handshakeG.syn x) ∧ handshakeG.syn r ∧
    r.msgType = HsType.certificateRequest ∧
    ((a.map (·.msgType)) = [HsType.certificate] ∨
      (a.map (·.msgType)) = [HsType.certificate, HsType.certificateVerify]) ∧
    (∀ x ∈ a, handshakeG.syn x)

/- RFC text (verbatim):
RFC 8446 7.1:
  The Hash function used by Transcript-Hash and HKDF is the cipher
  suite hash algorithm.  Hash.length is its output length in bytes.
  Messages is the concatenation of the indicated handshake messages,
  including the handshake message type and length fields, but not
  including record layer headers.  Note that in some cases a zero-
  length Context (indicated by "") is passed to HKDF-Expand-Label.  The
  labels specified in this document are all ASCII strings and do not
  include a trailing NUL byte.

RFC 8446 4.4.4:
  HMAC [RFC2104] uses the Hash algorithm for the handshake.  As noted
  above, the HMAC input can generally be implemented by a running hash,
  i.e., just the handshake hash at this point.

RFC 8446 7.1:
  HKDF-Expand-Label(Secret, Label, Context, Length) =
       HKDF-Expand(Secret, HkdfLabel, Length)

  Where HkdfLabel is specified as:

  struct {
      uint16 length = Length;
      opaque label<7..255> = "tls13 " + Label;
      opaque context<0..255> = Context;
  } HkdfLabel;
-/
/-- The Hash, HMAC [RFC 2104] and HKDF-Expand-Label (§7.1) of one hash
algorithm, inputs to this spec. -/
structure HashFns where
  /- No RFC rule: an input: the Hash of the selected hash algorithm -/
  hash : Bytes → Bytes
  /- No RFC rule: an input: HMAC with the selected hash algorithm -/
  /-- `hmac key message`. -/
  hmac : Bytes → Bytes → Bytes
  /- No RFC rule: an input: HKDF-Expand-Label of §7.1 -/
  /-- `expandLabel Secret Label Context Length`, §7.1
  `HKDF-Expand-Label(Secret, Label, Context, Length)`. -/
  expandLabel : Bytes → Bytes → Bytes → Nat → Bytes

/- RFC text (verbatim):
RFC 8446 7.1:
  The Hash function used by Transcript-Hash and HKDF is the cipher
  suite hash algorithm.  Hash.length is its output length in bytes.
  Messages is the concatenation of the indicated handshake messages,
  including the handshake message type and length fields, but not
  including record layer headers.  Note that in some cases a zero-
  length Context (indicated by "") is passed to HKDF-Expand-Label.  The
  labels specified in this document are all ASCII strings and do not
  include a trailing NUL byte.

RFC 8446 4.4.4:
  In previous versions of TLS, the verify_data was always 12 octets
  long.  In TLS 1.3, it is the size of the HMAC output for the Hash
  used for the handshake.

RFC 5869 2.3:
  L        length of output keying material in octets
           (<= 255*HashLen)
-/
/- No RFC rule: the octets of the crypto specification as this spec's octets -/
def ofWire (b : Wire.Bytes) : Bytes := b.map fun x => x.val.toUInt8

/- RFC text (verbatim):
RFC 8446 Appendix B.4:
  A symmetric cipher suite defines the pair of the AEAD algorithm and
  hash algorithm to be used with HKDF.  Cipher suite names follow the
  naming convention:

RFC 8446 Appendix B.4:
  The corresponding AEAD algorithms AEAD_AES_128_GCM, AEAD_AES_256_GCM,
  and AEAD_AES_128_CCM are defined in [RFC5116].
  AEAD_CHACHA20_POLY1305 is defined in [RFC8439].  AEAD_AES_128_CCM_8
  is defined in [RFC6655].  The corresponding hash algorithms are
  defined in [SHS].
-/
/-- Appendix B.4: SHA-256 and SHA-384 of [SHS] (FIPS 180-4), as the shared
crypto specification states them. -/
def HashAlg.reference : HashAlg → CryptoSpec.HashFn
  | .sha256 => CryptoSpec.sha256
  | .sha384 => CryptoSpec.sha384

/- RFC text (verbatim):
RFC 8446 7.1:
  The key derivation process makes use of the HKDF-Extract and
  HKDF-Expand functions as defined for HKDF [RFC5869], as well as the
  functions defined below:

      HKDF-Expand-Label(Secret, Label, Context, Length) =
           HKDF-Expand(Secret, HkdfLabel, Length)

RFC 8446 4.4.4:
  HMAC [RFC2104] uses the Hash algorithm for the handshake.  As noted
  above, the HMAC input can generally be implemented by a running hash,
  i.e., just the handshake hash at this point.
-/
/-- The functions of hash algorithm `h`: its Hash, HMAC [RFC 2104] with it,
and HKDF-Expand-Label (§7.1, HKDF-Expand of RFC 5869), as the shared crypto
specification states them (`CryptoSpec.hmac`, `CryptoSpec.expandLabel`). -/
def HashAlg.fns (h : HashAlg) : HashFns where
  hash m := ofWire (h.reference.digest (X509Spec.Algorithms.toWire m))
  hmac key m :=
    ofWire (CryptoSpec.hmac h.reference (X509Spec.Algorithms.toWire key) (X509Spec.Algorithms.toWire m))
  expandLabel secret label context n :=
    ofWire (CryptoSpec.expandLabel h.reference (X509Spec.Algorithms.toWire secret)
      (X509Spec.Algorithms.toWire label) (X509Spec.Algorithms.toWire context) n)

/-- §7.1, §4.4.4, Appendix B.4: the functions in use for hash algorithm `h`
are its Hash, HMAC and HKDF-Expand-Label (`HashAlg.fns`). Their outputs
then have the lengths §4.2.11.2, §4.4.1 and §4.4.4 state. -/
def HashFns.Valid (f : HashFns) (h : HashAlg) : Prop := f = h.fns

/- RFC text (verbatim):
RFC 8446 4.4.4:
  The key used to compute the Finished message is computed from the
  Base Key defined in Section 4.4 using HKDF (see Section 7.1).
  Specifically:

  finished_key =
      HKDF-Expand-Label(BaseKey, "finished", "", Hash.length)
-/
/-- §4.4.4: "finished_key = HKDF-Expand-Label(BaseKey, "finished", "",
Hash.length)". -/
def finishedKey (h : HashAlg) (f : HashFns) (baseKey : Bytes) : Bytes :=
  f.expandLabel baseKey "finished".toUTF8.toList [] h.length

/- RFC text (verbatim):
RFC 8446 4.4.4:
  The verify_data value is computed as follows:

     verify_data =
         HMAC(finished_key,
              Transcript-Hash(Handshake Context,
                              Certificate*, CertificateVerify*))

     * Only included if present.

RFC 8446 4.4.4:
  HMAC [RFC2104] uses the Hash algorithm for the handshake.  As noted
  above, the HMAC input can generally be implemented by a running hash,
  i.e., just the handshake hash at this point.
-/
/-- §4.4.4: "verify_data = HMAC(finished_key, Transcript-Hash(Handshake
Context, Certificate*, CertificateVerify*))". `msgs` are the messages the
transcript covers. -/
def verifyData (h : HashAlg) (f : HashFns) (baseKey : Bytes) (msgs : List Handshake) : Bytes :=
  f.hmac (finishedKey h f baseKey) (transcriptHash f.hash msgs)

/- RFC text (verbatim):
RFC 8446 4.4:
  The following table defines the Handshake Context and MAC Base Key
  for each scenario:

RFC 8446 4.4:
  +-----------+-------------------------+-----------------------------+
  | Mode      | Handshake Context       | Base Key                    |
  +-----------+-------------------------+-----------------------------+
  | Server    | ClientHello ... later   | server_handshake_traffic_   |
  |           | of EncryptedExtensions/ | secret                      |
  |           | CertificateRequest      |                             |
  |           |                         |                             |
  | Client    | ClientHello ... later   | client_handshake_traffic_   |
  |           | of server               | secret                      |
  |           | Finished/EndOfEarlyData |                             |
  |           |                         |                             |
  | Post-     | ClientHello ... client  | client_application_traffic_ |
  | Handshake | Finished +              | secret_N                    |
  |           | CertificateRequest      |                             |
  +-----------+-------------------------+-----------------------------+
-/
/-- The traffic secrets that serve as Base Keys (§4.4 table), inputs from
§7.1. -/
structure BaseKeys where
  /- No RFC rule: an input: client_handshake_traffic_secret from the key schedule (§7.1) -/
  /-- client_handshake_traffic_secret. -/
  clientHandshake : Bytes
  /- No RFC rule: an input: server_handshake_traffic_secret from the key schedule (§7.1) -/
  /-- server_handshake_traffic_secret. -/
  serverHandshake : Bytes
  /- No RFC rule: an input: client_application_traffic_secret_N from the key schedule (§7.1, §7.2) -/
  /-- client_application_traffic_secret_N. -/
  clientApplication : Nat → Bytes

/- RFC text (verbatim):
RFC 8446 4.4:
  The following table defines the Handshake Context and MAC Base Key
  for each scenario:

RFC 8446 4.4:
  +-----------+-------------------------+-----------------------------+
  | Mode      | Handshake Context       | Base Key                    |
  +-----------+-------------------------+-----------------------------+
  | Server    | ClientHello ... later   | server_handshake_traffic_   |
  |           | of EncryptedExtensions/ | secret                      |
  |           | CertificateRequest      |                             |
  |           |                         |                             |
  | Client    | ClientHello ... later   | client_handshake_traffic_   |
  |           | of server               | secret                      |
  |           | Finished/EndOfEarlyData |                             |
  |           |                         |                             |
  | Post-     | ClientHello ... client  | client_application_traffic_ |
  | Handshake | Finished +              | secret_N                    |
  |           | CertificateRequest      |                             |
  +-----------+-------------------------+-----------------------------+
-/
/-- §4.4 table, Base Key column: "server_handshake_traffic_secret" for the
server, "client_handshake_traffic_secret" for the client in the main
handshake, "client_application_traffic_secret_N" after the handshake (`n`
is the client's current generation, §7.2). -/
def baseKeyFor (keys : BaseKeys) (fromServer : Bool) (n : Nat) : AuthContext → Bytes
  | .main _ => if fromServer then keys.serverHandshake else keys.clientHandshake
  | .post _ _ _ => keys.clientApplication n

/- RFC text (verbatim):
RFC 8446 4.4.3:
  The context string for a server signature is
  "TLS 1.3, server CertificateVerify".  The context string for a
  client signature is "TLS 1.3, client CertificateVerify".  It is
  used to provide separation between signatures made in different
  contexts, helping against potential cross-protocol attacks.
-/
/-- §4.4.3 context strings. -/
def serverCvContext : Bytes := "TLS 1.3, server CertificateVerify".toUTF8.toList
/- RFC text (verbatim):
RFC 8446 4.4.3:
  The context string for a server signature is
  "TLS 1.3, server CertificateVerify".  The context string for a
  client signature is "TLS 1.3, client CertificateVerify".  It is
  used to provide separation between signatures made in different
  contexts, helping against potential cross-protocol attacks.
-/
def clientCvContext : Bytes := "TLS 1.3, client CertificateVerify".toUTF8.toList

/- RFC text (verbatim):
RFC 8446 4.4.3:
  The digital signature is then computed over the concatenation of:

  -  A string that consists of octet 32 (0x20) repeated 64 times

  -  The context string

  -  A single 0 byte which serves as the separator

  -  The content to be signed

RFC 8446 4.4.3:
  -  The content to be signed
  This structure is intended to prevent an attack on previous versions
  of TLS in which the ServerKeyExchange format meant that attackers
  could obtain a signature of a message with a chosen 32-byte prefix
  (ClientHello.random).  The initial 64-byte pad clears that prefix
  along with the server-controlled ServerHello.random.

RFC 8446 4.4.3:
  The algorithm field specifies the signature algorithm used (see
  Section 4.2.3 for the definition of this type).  The signature is a
  digital signature using that algorithm.  The content that is covered
  under the signature is the hash output as described in Section 4.4.1,
  namely:

     Transcript-Hash(Handshake Context, Certificate)
-/
/-- §4.4.3: "The digital signature is then computed over the concatenation
of: A string that consists of octet 32 (0x20) repeated 64 times; The context
string; A single 0 byte which serves as the separator; The content to be
signed" (the transcript hash). -/
def signedContent (context transcriptHash : Bytes) : Bytes :=
  List.replicate 64 0x20 ++ context ++ [0] ++ transcriptHash

/- RFC text (verbatim):
RFC 8446 4.2.11.2:
  The PSK binder value forms a binding between a PSK and the current
  handshake, as well as a binding between the handshake in which the
  PSK was generated (if via a NewSessionTicket message) and the current
  handshake.  Each entry in the binders list is computed as an HMAC
  over a transcript hash (see Section 4.4.1) containing a partial
  ClientHello up to and including the PreSharedKeyExtension.identities
  field.  That is, it includes all of the ClientHello but not the
  binders list itself.  The length fields for the message (including
  the overall length, the length of the extensions block, and the
  length of the "pre_shared_key" extension) are all set as if binders
  of the correct lengths were present.

RFC 8446 4.2.11.2:
  Where Truncate() removes the binders list from the ClientHello.
-/
/-- §4.2.11.2: `Truncate()` "removes the binders list from the
ClientHello": the encoded handshake message up to and including
`PreSharedKeyExtension.identities`, with every length field still as if
the binders were present. Since "pre_shared_key" is the last extension and
`binders` its last field, that is the encoded message without its final
`bindersG.enc binders` bytes. -/
def truncateClientHello (encodedCh : Bytes) (binders : List Bytes) : Bytes :=
  encodedCh.take (encodedCh.length - (bindersG.enc binders).length)

/- RFC text (verbatim):
RFC 8446 4.2.11.1:
  The client's view of the age of a ticket is the time since the
  receipt of the NewSessionTicket message.  Clients MUST NOT attempt to
  use tickets which have ages greater than the "ticket_lifetime" value
  which was provided with the ticket.  The "obfuscated_ticket_age"
  field of each PskIdentity contains an obfuscated version of the
  ticket age formed by taking the age in milliseconds and adding the
  "ticket_age_add" value that was included with the ticket (see
  Section 4.6.1), modulo 2^32.  This addition prevents passive
  observers from correlating connections unless tickets are reused.
  Note that the "ticket_lifetime" field in the NewSessionTicket message
  is in seconds but the "obfuscated_ticket_age" is in milliseconds.
  Because ticket lifetimes are restricted to a week, 32 bits is enough
  to represent any plausible age, even in milliseconds.
-/
/-- §4.2.11.1: the obfuscated age: "taking the age in milliseconds and
adding the ticket_age_add value that was included with the ticket ...
modulo 2^32". -/
def obfuscatedAge (ageMs : Nat) (ticketAgeAdd : UInt32) : UInt32 :=
  UInt32.ofNat ((ageMs + ticketAgeAdd.toNat) % 2 ^ 32)

/- No RFC rule: helper: the handshake message carrying an encoded ClientHello -/
/-- The encoded handshake message of a ClientHello. -/
def clientHelloMsg (ch : ClientHello) : Handshake := ⟨HsType.clientHello, clientHelloG.enc ch⟩

/- No RFC rule: helper: the handshake message carrying an encoded ServerHello -/
/-- The encoded handshake message of a ServerHello or HelloRetryRequest. -/
def serverHelloMsg (sh : ServerHello) : Handshake := ⟨HsType.serverHello, serverHelloG.enc sh⟩

/- RFC text (verbatim):
RFC 8446 4.2.11.2:
  The PSK binder value forms a binding between a PSK and the current
  handshake, as well as a binding between the handshake in which the
  PSK was generated (if via a NewSessionTicket message) and the current
  handshake.  Each entry in the binders list is computed as an HMAC
  over a transcript hash (see Section 4.4.1) containing a partial
  ClientHello up to and including the PreSharedKeyExtension.identities
  field.  That is, it includes all of the ClientHello but not the
  binders list itself.  The length fields for the message (including
  the overall length, the length of the extensions block, and the
  length of the "pre_shared_key" extension) are all set as if binders
  of the correct lengths were present.

RFC 8446 4.2.11.2:
  The PskBinderEntry is computed in the same way as the Finished
  message (Section 4.4.4) but with the BaseKey being the binder_key
  derived via the key schedule from the corresponding PSK which is
  being offered (see Section 7.1).

RFC 8446 4.2.11.2:
  If the handshake includes a HelloRetryRequest, the initial
  ClientHello and HelloRetryRequest are included in the transcript
  along with the new ClientHello.  For instance, if the client sends
  ClientHello1, its binder will be computed over:

     Transcript-Hash(Truncate(ClientHello1))

  Where Truncate() removes the binders list from the ClientHello.

  If the server responds with a HelloRetryRequest and the client then
  sends ClientHello2, its binder will be computed over:

     Transcript-Hash(ClientHello1,
                     HelloRetryRequest,
                     Truncate(ClientHello2))

RFC 8446 4.2.11.2:
  The full ClientHello1/ClientHello2 is included in all other handshake
  hash computations.  Note that in the first flight,
  Truncate(ClientHello1) is hashed directly, but in the second flight,
  ClientHello1 is hashed and then reinjected as a "message_hash"
  message, as described in Section 4.4.1.

RFC 8446 4.2.11:
  Each PSK is associated with a single Hash algorithm.  For PSKs
  established via the ticket mechanism (Section 4.6.1), this is the KDF
  Hash algorithm on the connection where the ticket was established.
  For externally established PSKs, the Hash algorithm MUST be set when
  the PSK is established or default to SHA-256 if no such algorithm is
  defined.  The server MUST ensure that it selects a compatible PSK
  (if any) and cipher suite.
-/
/-- §4.2.11.2: the binder of a PSK in ClientHello `ch` whose binders list
is `binders`. "The PskBinderEntry is computed in the same way as the
Finished message (Section 4.4.4) but with the BaseKey being the binder_key
derived via the key schedule from the corresponding PSK" (`binderKey`, an
input from §7.1), over "Transcript-Hash(Truncate(ClientHello1))", or, after
a HelloRetryRequest, "Transcript-Hash(ClientHello1, HelloRetryRequest,
Truncate(ClientHello2))", where "ClientHello1 is hashed and then reinjected
as a "message_hash" message, as described in Section 4.4.1". `prior` is
ClientHello1 and the HelloRetryRequest when `ch` is ClientHello2. `h` and
`f` are the PSK's hash ("Each PSK is associated with a single Hash
algorithm", §4.2.11). -/
def expectedBinder (h : HashAlg) (f : HashFns) (binderKey : Bytes)
    (prior : Option (Handshake × Handshake)) (ch : ClientHello) (binders : List Bytes) : Bytes :=
  let trunc := truncateClientHello (handshakeG.enc (clientHelloMsg ch)) binders
  let input := match prior with
    | none => trunc
    | some (ch1, hrr) => messageHash (f.hash (handshakeG.enc ch1)) ++ handshakeG.enc hrr ++ trunc
  f.hmac (finishedKey h f binderKey) (f.hash input)

end Tls
end
