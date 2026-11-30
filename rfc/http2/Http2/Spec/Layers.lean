import Http2.Spec.Core

section

/-! # HTTP/2: rules for the parts around the framing layer (RFC 9113)

RFC 9113 sections 3.2, 3.3, 3.4, 5.5, 6.8, 8.2.2, 8.3.1, 8.4, 8.5, 9.1, 9.2,
9.2.1, 9.2.2, 9.2.3, 10.4, 10.6, 10.7 and Appendix A, and RFC 7541 sections
6.2.3 and 7.1.3, also bind the parts of an HTTP/2 implementation around the
framing layer: protocol selection and TLS, extension definitions, GOAWAY
debug-data storage, the HPACK coder of an intermediary, HTTP/1 translation and
forwarding, server push, the client's connection manager, the CONNECT TCP
relay and content compression. Each rule here is a predicate over the values
that part chooses, stated with the protocol's own types (`Http2.Frame`,
`Http2.Setting`, `Hpack.Field`, `Hpack.Decoded`, `Hpack.Input`, `Http2.Role`,
`Http2.ErrorCode`). The framing layer itself is `Http2ProtoSpec` and
`Http2Connection`. -/

namespace Http2.Layers

abbrev Bytes := List UInt8

abbrev Field := Hpack.Field

/-! ### Field access (RFC 9113 sections 8.2 and 8.3) -/

/-- RFC 9113 sections 8.2 and 8.3: ASCII names and values after HPACK. -/
def ascii (s : String) : Bytes := s.toUTF8.toList

/- RFC 9113 §8.2, verbatim:

   HTTP fields (Section 5 of [HTTP]) are conveyed by HTTP/2 in the
   HEADERS, CONTINUATION, and PUSH_PROMISE frames, compressed with HPACK
   [COMPRESSION].
-/

/-- RFC 9110 §5.1: the values of the fields named exactly `name`, in order
    (RFC 9110 §5.1: "Field names are case-insensitive". RFC 9113 §8.2:
    "Field names MUST be converted to lowercase when constructing an HTTP/2
    message", so a lookup by the lowercase name finds them). -/
def values (fs : List Field) («name» : String) : List Bytes :=
  (fs.filter (fun f => f.name == ascii «name»)).map (·.value)

/-- The value of the one field named `name`, if exactly one is present. -/
def one (fs : List Field) («name» : String) : Option Bytes :=
  match values fs «name» with | [v] => some v | _ => none

/- RFC 9113 §8.2, verbatim:

   Field names MUST be converted to lowercase when constructing an
   HTTP/2 message.
-/

/-- RFC 9110 §5.1: ASCII case folding of a name, leaving every other octet
    intact. -/
def lower (bs : Bytes) : Bytes := bs.map fun b =>
  if 65 ≤ b.toNat && b.toNat ≤ 90 then UInt8.ofNat (b.toNat + 32) else b

/- RFC 9113 §6.1, verbatim:

   Pad Length:  An 8-bit field containing the length of the frame
      padding in units of octets.  This field is conditional and is only
      present if the PADDED flag is set.
-/

/-- RFC 9113 §6.1: "Pad Length: An 8-bit field containing the length of the
    frame padding in units of octets." Total padding includes its length
    octet. -/
def paddingSize (p : Option Bytes) : Nat := p.elim 0 (fun bs => bs.length + 1)

/-! ### Protocol selection and the connection preface (sections 3.2 to 3.4) -/

/- RFC 9113 §3.2, verbatim:

   HTTP/2 over TLS uses the "h2" protocol identifier.  The "h2c"
   protocol identifier MUST NOT be sent by a client or selected by a
   server; the "h2c" protocol identifier describes a protocol that does
   not use TLS.
-/

/-- §3.2: "HTTP/2 over TLS uses the "h2" protocol identifier." The ALPN
    protocol identifiers (RFC 7301). -/
def h2 : Bytes := ascii "h2"
def h2c : Bytes := ascii "h2c"

/- RFC 9113 §9.2, verbatim:

   Implementations of HTTP/2 MUST use TLS version 1.2 [TLS12] or higher
   for HTTP/2 over TLS.  The general TLS usage guidance in [TLSBCP]
   SHOULD be followed, with some additional restrictions that are
   specific to HTTP/2.
-/

/-- RFC 8446 §4.2.1: TLS 1.2 as a protocol version on the wire. -/
def tls12 : Nat := 0x0303

/-- §9.2.1: the ephemeral key exchange a handshake used, with its size in bits. -/
inductive KeyExchange where
  | dhe (bits : Nat) | ecdhe (bits : Nat) | static
  deriving DecidableEq, Repr

/-- What the TLS layer negotiated for one connection. -/
structure TlsSession where
  /-- The negotiated protocol version, as a wire value. -/
  version : Nat
  /-- ALPN protocol names the client offered (RFC 7301 §3.1). -/
  offered : List Bytes
  /-- The ALPN protocol name the server selected. -/
  selected : Option Bytes
  /-- The record compression method; 0 is null (RFC 5246 §6.2.2; TLS 1.3
      allows only 0, RFC 8446 §4.1.2). -/
  compression : Nat
  /-- The negotiated cipher suite, by its IANA name. -/
  suite : String
  keyExchange : KeyExchange
  /-- The server_name the client sent (RFC 6066 §3), if any. -/
  serverName : Option Bytes
  deriving DecidableEq, Repr

/- RFC 9113 §3.2, verbatim:

   HTTP/2 over TLS uses the "h2" protocol identifier.  The "h2c"
   protocol identifier MUST NOT be sent by a client or selected by a
   server; the "h2c" protocol identifier describes a protocol that does
   not use TLS.
-/

/-- §3.2: "The "h2c" protocol identifier MUST NOT be sent by a client or
    selected by a server; the "h2c" protocol identifier describes a protocol
    that does not use TLS." A client never offers "h2c" in TLS. -/
def ClientOffer (offered : List Bytes) : Prop := h2c ∉ offered

/-- §3.2: a server never selects "h2c" in TLS. -/
def ServerSelection (selected : Option Bytes) : Prop := selected ≠ some h2c

/- RFC 9113 §3.2, verbatim:

   A client that makes a request to an "https" URI uses TLS [TLS13] with
   the ALPN extension [TLS-ALPN].
-/
/- RFC 9113 §3.3, verbatim:

   A client that knows that a server supports HTTP/2 can establish a TCP
   connection and send the connection preface (Section 3.4) followed by
   HTTP/2 frames.  Servers can identify these connections by the
   presence of the connection preface.  This only affects the
   establishment of HTTP/2 connections over cleartext TCP; HTTP/2
   connections over TLS MUST use protocol negotiation in TLS [TLS-ALPN].
-/
/- RFC 9113 §9.2, verbatim:

   Implementations of HTTP/2 MUST use TLS version 1.2 [TLS12] or higher
   for HTTP/2 over TLS.  The general TLS usage guidance in [TLSBCP]
   SHOULD be followed, with some additional restrictions that are
   specific to HTTP/2.
-/
/- RFC 9113 §9.2.1, verbatim:

   A deployment of HTTP/2 over TLS 1.2 MUST disable compression.  TLS
   compression can lead to the exposure of information that would not
   otherwise be revealed [RFC3749].  Generic compression is unnecessary,
   since HTTP/2 provides compression features that are more aware of
   context and therefore likely to be more appropriate for use for
   performance, security, or other reasons.
-/
/- RFC 9113 §10.6, verbatim:

   Implementations communicating on a secure channel MUST NOT compress
   content that includes both confidential and attacker-controlled data
   unless separate compression dictionaries are used for each source of
   data.  Compression MUST NOT be used if the source of data cannot be
   reliably determined.  Generic stream compression, such as that
   provided by TLS, MUST NOT be used with HTTP/2 (see Section 9.2).
-/

/-- §3.2: "A client that makes a request to an "https" URI uses TLS [TLS13]
    with the ALPN extension [TLS-ALPN]. HTTP/2 over TLS uses the "h2"
    protocol identifier." §3.3: "HTTP/2 connections over TLS MUST use
    protocol negotiation in TLS [TLS-ALPN]." §9.2: "Implementations of
    HTTP/2 MUST use TLS version 1.2 [TLS12] or higher for HTTP/2 over TLS."
    §9.2.1: "A deployment of HTTP/2 over TLS 1.2 MUST disable compression."
    §10.6: "Generic stream compression, such as that provided by TLS, MUST
    NOT be used with HTTP/2 (see Section 9.2)."

    HTTP/2 runs over a TLS connection only when ALPN negotiated "h2", neither
    side used "h2c", the version is TLS 1.2 or later, and TLS compression is
    disabled. -/
def TlsCarries (s : TlsSession) : Prop :=
  ClientOffer s.offered ∧ ServerSelection s.selected ∧ s.selected = some h2 ∧
    tls12 ≤ s.version ∧ s.compression = 0

/- RFC 9113 §3.2, verbatim:

   Once TLS negotiation is complete, both the client and the server MUST
   send a connection preface (Section 3.4).
-/
/- RFC 9113 §3.3, verbatim:

   A client that knows that a server supports HTTP/2 can establish a TCP
   connection and send the connection preface (Section 3.4) followed by
   HTTP/2 frames.  Servers can identify these connections by the
   presence of the connection preface.  This only affects the
   establishment of HTTP/2 connections over cleartext TCP; HTTP/2
   connections over TLS MUST use protocol negotiation in TLS [TLS-ALPN].

   Likewise, the server MUST send a connection preface (Section 3.4).
-/
/- RFC 9113 §3.4, verbatim:

   That is, the connection preface starts with the string "PRI *
   HTTP/2.0\r\n\r\nSM\r\n\r\n".  This sequence MUST be followed by a
   SETTINGS frame (Section 6.5), which MAY be empty.  The client sends
   the client connection preface as the first application data octets of
   a connection.

   The server connection preface consists of a potentially empty
   SETTINGS frame (Section 6.5) that MUST be the first frame the server
   sends in the HTTP/2 connection.
-/

/-- §3.2: "Once TLS negotiation is complete, both the client and the server
    MUST send a connection preface (Section 3.4)." §3.3: "A client that knows
    that a server supports HTTP/2 can establish a TCP connection and send the
    connection preface (Section 3.4) followed by HTTP/2 frames. ... Likewise,
    the server MUST send a connection preface (Section 3.4)." §3.4: "That is,
    the connection preface starts with the string "PRI *
    HTTP/2.0\r\n\r\nSM\r\n\r\n". This sequence MUST be followed by a SETTINGS
    frame (Section 6.5), which MAY be empty. The client sends the client
    connection preface as the first application data octets of a
    connection." and "The server connection preface consists of a
    potentially empty SETTINGS frame (Section 6.5) that MUST be the first
    frame the server sends in the HTTP/2 connection."

    An endpoint of role `role` whose first frame is `first` writes as its
    first octets the client magic (clients only), then the encoding of
    `first`, which is a SETTINGS frame without ACK. -/
def PrefaceOctets (role : Role) (first : Frame) (written : Bytes) : Prop :=
  ∃ ps rest, first = .settings false ps ∧
    written = (if role == .client then clientMagic else []) ++
      encode (.settings false ps) ++ rest

/-! ### TLS (sections 9.1.1, 9.2, 9.2.1, 9.2.2, 9.2.3, Appendix A) -/

/-- §9.2: how a client identifies the server it connects to. -/
inductive Target where
  | domain (host : Bytes) | address (literal : Bytes)
  deriving DecidableEq, Repr

/- RFC 9113 §9.2, verbatim:

   The TLS implementation MUST support the Server Name Indication (SNI)
   [TLS-EXT] extension to TLS.  If the server is identified by a domain
   name [DNS-TERMS], clients MUST send the server_name TLS extension
   unless an alternative mechanism to indicate the target host is used.
-/

/-- §9.2: "If the server is identified by a domain name [DNS-TERMS], clients
    MUST send the server_name TLS extension unless an alternative mechanism
    to indicate the target host is used." -/
def ClientServerName (target : Target) (otherIndication : Bool) (s : TlsSession) : Prop :=
  match target with
  | .domain host => otherIndication = false → s.serverName = some host
  | .address _ => True

/-- §9.2, §9.2.1, §9.2.2: what the TLS implementation under HTTP/2 supports. -/
structure TlsSupport where
  serverName : Bool
  /-- Finite-field DHE group sizes, in bits, it can use (and accepts). -/
  dhe : Nat → Bool
  /-- ECDHE curve sizes, in bits, it can use. -/
  ecdhe : Nat → Bool
  /-- The TLS 1.2 cipher suites it can negotiate, by IANA name. -/
  suites : List String
  /-- Named elliptic curves, by IANA name. -/
  groups : List String

/-- TLS 1.2 cipher suites that use ephemeral finite field Diffie-Hellman
    (RFC 5246 §7.4.3 and §8.1.2): the signed ones (IANA names TLS_DHE_*) and
    the anonymous ones (TLS_DH_anon_*), which §9.2.2 discourages but does not
    forbid negotiating. -/
def dheSuite (suite : String) : Bool :=
  suite.startsWith "TLS_DHE_" || suite.startsWith "TLS_DH_anon_"

/-- TLS 1.2 cipher suites that use ephemeral elliptic curve Diffie-Hellman
    (RFC 8422 §2): the signed ones (IANA names TLS_ECDHE_*) and the anonymous
    ones (TLS_ECDH_anon_*). -/
def ecdheSuite (suite : String) : Bool :=
  suite.startsWith "TLS_ECDHE_" || suite.startsWith "TLS_ECDH_anon_"

/- RFC 9113 §9.2, verbatim:

   The TLS implementation MUST support the Server Name Indication (SNI)
   [TLS-EXT] extension to TLS.  If the server is identified by a domain
   name [DNS-TERMS], clients MUST send the server_name TLS extension
   unless an alternative mechanism to indicate the target host is used.

   Requirements for deployments of HTTP/2 that negotiate TLS 1.3 [TLS13]
   are included in Section 9.2.3.  Deployments of TLS 1.2 are subject to
   the requirements in Sections 9.2.1 and 9.2.2.  Implementations are
   encouraged to provide defaults that comply, but it is recognized that
   deployments are ultimately responsible for compliance.
-/
/- RFC 9113 §9.2.1, verbatim:

   Implementations MUST support ephemeral key exchange sizes of at least
   2048 bits for cipher suites that use ephemeral finite field Diffie-
   Hellman (DHE) (Section 8.1.2 of [TLS12]) and 224 bits for cipher
   suites that use ephemeral elliptic curve Diffie-Hellman (ECDHE)
   [RFC8422].  Clients MUST accept DHE sizes of up to 4096 bits.
   Endpoints MAY treat negotiation of key sizes smaller than the lower
   limits as a connection error (Section 5.4.1) of type
   INADEQUATE_SECURITY.
-/
/- RFC 9113 §9.2.2, verbatim:

   The list of prohibited cipher suites includes the cipher suite that
   TLS 1.2 makes mandatory, which means that TLS 1.2 deployments could
   have non-intersecting sets of permitted cipher suites.  To avoid this
   problem, which causes TLS handshake failures, deployments of HTTP/2
   that use TLS 1.2 MUST support TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256
   [TLS-ECDHE] with the P-256 elliptic curve [RFC8422].
-/

/-- §9.2: "The TLS implementation MUST support the Server Name Indication
    (SNI) [TLS-EXT] extension to TLS." §9.2: "Deployments of TLS 1.2 are
    subject to the requirements in Sections 9.2.1 and 9.2.2." §9.2.1:
    "Implementations MUST support ephemeral key exchange sizes of at least
    2048 bits for cipher suites that use ephemeral finite field
    Diffie-Hellman (DHE) (Section 8.1.2 of [TLS12]) and 224 bits for cipher
    suites that use ephemeral elliptic curve Diffie-Hellman (ECDHE)
    [RFC8422]. Clients MUST accept DHE sizes of up to 4096 bits. Endpoints
    MAY treat negotiation of key sizes smaller than the lower limits as a
    connection error (Section 5.4.1) of type INADEQUATE_SECURITY." §9.2.2:
    "deployments of HTTP/2 that use TLS 1.2 MUST support
    TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256 [TLS-ECDHE] with the P-256
    elliptic curve [RFC8422]."

    2048 and 224 bits are lower limits (RFC 9113 §9.2.1: "the lower limits"):
    a stack supports "sizes of at least 2048 bits" (RFC 9113 §9.2.1) when it
    can use some DHE size of at least 2048 bits. A client accepts every DHE
    size from 2048 up to 4096 bits (smaller sizes may be refused). A stack
    without TLS 1.2 meets these through SNI alone. -/
def Supports (role : Role) (tls12Deployed : Bool) (t : TlsSupport) : Prop :=
  t.serverName = true ∧
  (tls12Deployed = true →
    ((∃ n ∈ t.suites, dheSuite n = true) →
      (∃ n, 2048 ≤ n ∧ t.dhe n = true) ∧
      (role = .client → ∀ n, 2048 ≤ n → n ≤ 4096 → t.dhe n = true)) ∧
    ((∃ n ∈ t.suites, ecdheSuite n = true) → ∃ n, 224 ≤ n ∧ t.ecdhe n = true) ∧
    "TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256" ∈ t.suites ∧ "secp256r1" ∈ t.groups)

/-- §9.2.1, §9.2.3: TLS messages after the handshake that HTTP/2 restricts. -/
inductive TlsEvent where
  /-- A TLS 1.2 renegotiation. -/
  | renegotiation
  /-- A TLS 1.3 post-handshake CertificateRequest (RFC 8446 §4.6.2). -/
  | certificateRequest
  deriving DecidableEq, Repr

/- RFC 9113 §9.2.1, verbatim:

   A deployment of HTTP/2 over TLS 1.2 MUST disable renegotiation.  An
   endpoint MUST treat a TLS renegotiation as a connection error
   (Section 5.4.1) of type PROTOCOL_ERROR.  Note that disabling
   renegotiation can result in long-lived connections becoming unusable
   due to limits on the number of messages the underlying cipher suite
   can encipher.

   An endpoint MAY use renegotiation to provide confidentiality
   protection for client credentials offered in the handshake, but any
   renegotiation MUST occur prior to sending the connection preface.  A
   server SHOULD request a client certificate if it sees a renegotiation
   request immediately after establishing a connection.
-/
/- RFC 9113 §9.2.3, verbatim:

   HTTP/2 servers MUST NOT send post-handshake TLS 1.3
   CertificateRequest messages.  HTTP/2 clients MUST treat a TLS post-
   handshake CertificateRequest message as a connection error
   (Section 5.4.1) of type PROTOCOL_ERROR.

   The prohibition on post-handshake authentication applies even if the
   client offered the "post_handshake_auth" TLS extension.  Post-
   handshake authentication support might be advertised independently of
   ALPN [TLS-ALPN].  Clients might offer the capability for use in other
   protocols, but inclusion of the extension cannot imply support within
   HTTP/2.
-/

/-- §9.2.1: "A deployment of HTTP/2 over TLS 1.2 MUST disable renegotiation.
    An endpoint MUST treat a TLS renegotiation as a connection error
    (Section 5.4.1) of type PROTOCOL_ERROR." and "An endpoint MAY use
    renegotiation to provide confidentiality protection for client
    credentials offered in the handshake, but any renegotiation MUST occur
    prior to sending the connection preface." §9.2.3: "HTTP/2 clients MUST
    treat a TLS post-handshake CertificateRequest message as a connection
    error (Section 5.4.1) of type PROTOCOL_ERROR. The prohibition on
    post-handshake authentication applies even if the client offered the
    "post_handshake_auth" TLS extension."

    The connection error an endpoint of role `role` raises when the TLS layer
    receives such a message, where `peerPrefaceReceived` says the peer has
    sent its connection preface. A renegotiation before the peer's preface is
    the permitted one (the peer's renegotiation "MUST occur prior to sending
    the connection preface"). -/
def tlsError (role : Role) (peerPrefaceReceived : Bool) : TlsEvent → Option ErrorCode
  | .renegotiation => if peerPrefaceReceived then some .protocolError else none
  | .certificateRequest => if role == .client then some .protocolError else none

/- RFC 9113 §9.2.1, verbatim:

   An endpoint MAY use renegotiation to provide confidentiality
   protection for client credentials offered in the handshake, but any
   renegotiation MUST occur prior to sending the connection preface.  A
   server SHOULD request a client certificate if it sees a renegotiation
   request immediately after establishing a connection.
-/
/- RFC 9113 §9.2.3, verbatim:

   HTTP/2 servers MUST NOT send post-handshake TLS 1.3
   CertificateRequest messages.  HTTP/2 clients MUST treat a TLS post-
   handshake CertificateRequest message as a connection error
   (Section 5.4.1) of type PROTOCOL_ERROR.
-/

/-- RFC 9113 §9.2.1: "any renegotiation MUST occur prior to sending the
    connection preface". RFC 9113 §9.2.3: "HTTP/2 servers MUST NOT send
    post-handshake TLS 1.3 CertificateRequest messages." An endpoint starts a renegotiation only
    before its own preface is written (`ownPrefaceWritten`), and never sends
    a post-handshake CertificateRequest (a server must not; a client never
    does, RFC 8446 §4.3.2). -/
def tlsMaySend (ownPrefaceWritten : Bool) : TlsEvent → Bool
  | .renegotiation => !ownPrefaceWritten
  | .certificateRequest => false

/- RFC 9113 Appendix A, verbatim:

   An HTTP/2 implementation MAY treat the negotiation of any of the
   following cipher suites with TLS 1.2 as a connection error
   (Section 5.4.1) of type INADEQUATE_SECURITY:
-/

/-- Appendix A: "An HTTP/2 implementation MAY treat the negotiation of any of
    the following cipher suites with TLS 1.2 as a connection error
    (Section 5.4.1) of type INADEQUATE_SECURITY". The prohibited TLS 1.2
    cipher suites, in the RFC's order. -/
def prohibitedSuites : List String := [
  "TLS_NULL_WITH_NULL_NULL",
  "TLS_RSA_WITH_NULL_MD5",
  "TLS_RSA_WITH_NULL_SHA",
  "TLS_RSA_EXPORT_WITH_RC4_40_MD5",
  "TLS_RSA_WITH_RC4_128_MD5",
  "TLS_RSA_WITH_RC4_128_SHA",
  "TLS_RSA_EXPORT_WITH_RC2_CBC_40_MD5",
  "TLS_RSA_WITH_IDEA_CBC_SHA",
  "TLS_RSA_EXPORT_WITH_DES40_CBC_SHA",
  "TLS_RSA_WITH_DES_CBC_SHA",
  "TLS_RSA_WITH_3DES_EDE_CBC_SHA",
  "TLS_DH_DSS_EXPORT_WITH_DES40_CBC_SHA",
  "TLS_DH_DSS_WITH_DES_CBC_SHA",
  "TLS_DH_DSS_WITH_3DES_EDE_CBC_SHA",
  "TLS_DH_RSA_EXPORT_WITH_DES40_CBC_SHA",
  "TLS_DH_RSA_WITH_DES_CBC_SHA",
  "TLS_DH_RSA_WITH_3DES_EDE_CBC_SHA",
  "TLS_DHE_DSS_EXPORT_WITH_DES40_CBC_SHA",
  "TLS_DHE_DSS_WITH_DES_CBC_SHA",
  "TLS_DHE_DSS_WITH_3DES_EDE_CBC_SHA",
  "TLS_DHE_RSA_EXPORT_WITH_DES40_CBC_SHA",
  "TLS_DHE_RSA_WITH_DES_CBC_SHA",
  "TLS_DHE_RSA_WITH_3DES_EDE_CBC_SHA",
  "TLS_DH_anon_EXPORT_WITH_RC4_40_MD5",
  "TLS_DH_anon_WITH_RC4_128_MD5",
  "TLS_DH_anon_EXPORT_WITH_DES40_CBC_SHA",
  "TLS_DH_anon_WITH_DES_CBC_SHA",
  "TLS_DH_anon_WITH_3DES_EDE_CBC_SHA",
  "TLS_KRB5_WITH_DES_CBC_SHA",
  "TLS_KRB5_WITH_3DES_EDE_CBC_SHA",
  "TLS_KRB5_WITH_RC4_128_SHA",
  "TLS_KRB5_WITH_IDEA_CBC_SHA",
  "TLS_KRB5_WITH_DES_CBC_MD5",
  "TLS_KRB5_WITH_3DES_EDE_CBC_MD5",
  "TLS_KRB5_WITH_RC4_128_MD5",
  "TLS_KRB5_WITH_IDEA_CBC_MD5",
  "TLS_KRB5_EXPORT_WITH_DES_CBC_40_SHA",
  "TLS_KRB5_EXPORT_WITH_RC2_CBC_40_SHA",
  "TLS_KRB5_EXPORT_WITH_RC4_40_SHA",
  "TLS_KRB5_EXPORT_WITH_DES_CBC_40_MD5",
  "TLS_KRB5_EXPORT_WITH_RC2_CBC_40_MD5",
  "TLS_KRB5_EXPORT_WITH_RC4_40_MD5",
  "TLS_PSK_WITH_NULL_SHA",
  "TLS_DHE_PSK_WITH_NULL_SHA",
  "TLS_RSA_PSK_WITH_NULL_SHA",
  "TLS_RSA_WITH_AES_128_CBC_SHA",
  "TLS_DH_DSS_WITH_AES_128_CBC_SHA",
  "TLS_DH_RSA_WITH_AES_128_CBC_SHA",
  "TLS_DHE_DSS_WITH_AES_128_CBC_SHA",
  "TLS_DHE_RSA_WITH_AES_128_CBC_SHA",
  "TLS_DH_anon_WITH_AES_128_CBC_SHA",
  "TLS_RSA_WITH_AES_256_CBC_SHA",
  "TLS_DH_DSS_WITH_AES_256_CBC_SHA",
  "TLS_DH_RSA_WITH_AES_256_CBC_SHA",
  "TLS_DHE_DSS_WITH_AES_256_CBC_SHA",
  "TLS_DHE_RSA_WITH_AES_256_CBC_SHA",
  "TLS_DH_anon_WITH_AES_256_CBC_SHA",
  "TLS_RSA_WITH_NULL_SHA256",
  "TLS_RSA_WITH_AES_128_CBC_SHA256",
  "TLS_RSA_WITH_AES_256_CBC_SHA256",
  "TLS_DH_DSS_WITH_AES_128_CBC_SHA256",
  "TLS_DH_RSA_WITH_AES_128_CBC_SHA256",
  "TLS_DHE_DSS_WITH_AES_128_CBC_SHA256",
  "TLS_RSA_WITH_CAMELLIA_128_CBC_SHA",
  "TLS_DH_DSS_WITH_CAMELLIA_128_CBC_SHA",
  "TLS_DH_RSA_WITH_CAMELLIA_128_CBC_SHA",
  "TLS_DHE_DSS_WITH_CAMELLIA_128_CBC_SHA",
  "TLS_DHE_RSA_WITH_CAMELLIA_128_CBC_SHA",
  "TLS_DH_anon_WITH_CAMELLIA_128_CBC_SHA",
  "TLS_DHE_RSA_WITH_AES_128_CBC_SHA256",
  "TLS_DH_DSS_WITH_AES_256_CBC_SHA256",
  "TLS_DH_RSA_WITH_AES_256_CBC_SHA256",
  "TLS_DHE_DSS_WITH_AES_256_CBC_SHA256",
  "TLS_DHE_RSA_WITH_AES_256_CBC_SHA256",
  "TLS_DH_anon_WITH_AES_128_CBC_SHA256",
  "TLS_DH_anon_WITH_AES_256_CBC_SHA256",
  "TLS_RSA_WITH_CAMELLIA_256_CBC_SHA",
  "TLS_DH_DSS_WITH_CAMELLIA_256_CBC_SHA",
  "TLS_DH_RSA_WITH_CAMELLIA_256_CBC_SHA",
  "TLS_DHE_DSS_WITH_CAMELLIA_256_CBC_SHA",
  "TLS_DHE_RSA_WITH_CAMELLIA_256_CBC_SHA",
  "TLS_DH_anon_WITH_CAMELLIA_256_CBC_SHA",
  "TLS_PSK_WITH_RC4_128_SHA",
  "TLS_PSK_WITH_3DES_EDE_CBC_SHA",
  "TLS_PSK_WITH_AES_128_CBC_SHA",
  "TLS_PSK_WITH_AES_256_CBC_SHA",
  "TLS_DHE_PSK_WITH_RC4_128_SHA",
  "TLS_DHE_PSK_WITH_3DES_EDE_CBC_SHA",
  "TLS_DHE_PSK_WITH_AES_128_CBC_SHA",
  "TLS_DHE_PSK_WITH_AES_256_CBC_SHA",
  "TLS_RSA_PSK_WITH_RC4_128_SHA",
  "TLS_RSA_PSK_WITH_3DES_EDE_CBC_SHA",
  "TLS_RSA_PSK_WITH_AES_128_CBC_SHA",
  "TLS_RSA_PSK_WITH_AES_256_CBC_SHA",
  "TLS_RSA_WITH_SEED_CBC_SHA",
  "TLS_DH_DSS_WITH_SEED_CBC_SHA",
  "TLS_DH_RSA_WITH_SEED_CBC_SHA",
  "TLS_DHE_DSS_WITH_SEED_CBC_SHA",
  "TLS_DHE_RSA_WITH_SEED_CBC_SHA",
  "TLS_DH_anon_WITH_SEED_CBC_SHA",
  "TLS_RSA_WITH_AES_128_GCM_SHA256",
  "TLS_RSA_WITH_AES_256_GCM_SHA384",
  "TLS_DH_RSA_WITH_AES_128_GCM_SHA256",
  "TLS_DH_RSA_WITH_AES_256_GCM_SHA384",
  "TLS_DH_DSS_WITH_AES_128_GCM_SHA256",
  "TLS_DH_DSS_WITH_AES_256_GCM_SHA384",
  "TLS_DH_anon_WITH_AES_128_GCM_SHA256",
  "TLS_DH_anon_WITH_AES_256_GCM_SHA384",
  "TLS_PSK_WITH_AES_128_GCM_SHA256",
  "TLS_PSK_WITH_AES_256_GCM_SHA384",
  "TLS_RSA_PSK_WITH_AES_128_GCM_SHA256",
  "TLS_RSA_PSK_WITH_AES_256_GCM_SHA384",
  "TLS_PSK_WITH_AES_128_CBC_SHA256",
  "TLS_PSK_WITH_AES_256_CBC_SHA384",
  "TLS_PSK_WITH_NULL_SHA256",
  "TLS_PSK_WITH_NULL_SHA384",
  "TLS_DHE_PSK_WITH_AES_128_CBC_SHA256",
  "TLS_DHE_PSK_WITH_AES_256_CBC_SHA384",
  "TLS_DHE_PSK_WITH_NULL_SHA256",
  "TLS_DHE_PSK_WITH_NULL_SHA384",
  "TLS_RSA_PSK_WITH_AES_128_CBC_SHA256",
  "TLS_RSA_PSK_WITH_AES_256_CBC_SHA384",
  "TLS_RSA_PSK_WITH_NULL_SHA256",
  "TLS_RSA_PSK_WITH_NULL_SHA384",
  "TLS_RSA_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_DH_DSS_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_DH_RSA_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_DHE_DSS_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_DHE_RSA_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_DH_anon_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_RSA_WITH_CAMELLIA_256_CBC_SHA256",
  "TLS_DH_DSS_WITH_CAMELLIA_256_CBC_SHA256",
  "TLS_DH_RSA_WITH_CAMELLIA_256_CBC_SHA256",
  "TLS_DHE_DSS_WITH_CAMELLIA_256_CBC_SHA256",
  "TLS_DHE_RSA_WITH_CAMELLIA_256_CBC_SHA256",
  "TLS_DH_anon_WITH_CAMELLIA_256_CBC_SHA256",
  "TLS_EMPTY_RENEGOTIATION_INFO_SCSV",
  "TLS_ECDH_ECDSA_WITH_NULL_SHA",
  "TLS_ECDH_ECDSA_WITH_RC4_128_SHA",
  "TLS_ECDH_ECDSA_WITH_3DES_EDE_CBC_SHA",
  "TLS_ECDH_ECDSA_WITH_AES_128_CBC_SHA",
  "TLS_ECDH_ECDSA_WITH_AES_256_CBC_SHA",
  "TLS_ECDHE_ECDSA_WITH_NULL_SHA",
  "TLS_ECDHE_ECDSA_WITH_RC4_128_SHA",
  "TLS_ECDHE_ECDSA_WITH_3DES_EDE_CBC_SHA",
  "TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA",
  "TLS_ECDHE_ECDSA_WITH_AES_256_CBC_SHA",
  "TLS_ECDH_RSA_WITH_NULL_SHA",
  "TLS_ECDH_RSA_WITH_RC4_128_SHA",
  "TLS_ECDH_RSA_WITH_3DES_EDE_CBC_SHA",
  "TLS_ECDH_RSA_WITH_AES_128_CBC_SHA",
  "TLS_ECDH_RSA_WITH_AES_256_CBC_SHA",
  "TLS_ECDHE_RSA_WITH_NULL_SHA",
  "TLS_ECDHE_RSA_WITH_RC4_128_SHA",
  "TLS_ECDHE_RSA_WITH_3DES_EDE_CBC_SHA",
  "TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA",
  "TLS_ECDHE_RSA_WITH_AES_256_CBC_SHA",
  "TLS_ECDH_anon_WITH_NULL_SHA",
  "TLS_ECDH_anon_WITH_RC4_128_SHA",
  "TLS_ECDH_anon_WITH_3DES_EDE_CBC_SHA",
  "TLS_ECDH_anon_WITH_AES_128_CBC_SHA",
  "TLS_ECDH_anon_WITH_AES_256_CBC_SHA",
  "TLS_SRP_SHA_WITH_3DES_EDE_CBC_SHA",
  "TLS_SRP_SHA_RSA_WITH_3DES_EDE_CBC_SHA",
  "TLS_SRP_SHA_DSS_WITH_3DES_EDE_CBC_SHA",
  "TLS_SRP_SHA_WITH_AES_128_CBC_SHA",
  "TLS_SRP_SHA_RSA_WITH_AES_128_CBC_SHA",
  "TLS_SRP_SHA_DSS_WITH_AES_128_CBC_SHA",
  "TLS_SRP_SHA_WITH_AES_256_CBC_SHA",
  "TLS_SRP_SHA_RSA_WITH_AES_256_CBC_SHA",
  "TLS_SRP_SHA_DSS_WITH_AES_256_CBC_SHA",
  "TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA256",
  "TLS_ECDHE_ECDSA_WITH_AES_256_CBC_SHA384",
  "TLS_ECDH_ECDSA_WITH_AES_128_CBC_SHA256",
  "TLS_ECDH_ECDSA_WITH_AES_256_CBC_SHA384",
  "TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA256",
  "TLS_ECDHE_RSA_WITH_AES_256_CBC_SHA384",
  "TLS_ECDH_RSA_WITH_AES_128_CBC_SHA256",
  "TLS_ECDH_RSA_WITH_AES_256_CBC_SHA384",
  "TLS_ECDH_ECDSA_WITH_AES_128_GCM_SHA256",
  "TLS_ECDH_ECDSA_WITH_AES_256_GCM_SHA384",
  "TLS_ECDH_RSA_WITH_AES_128_GCM_SHA256",
  "TLS_ECDH_RSA_WITH_AES_256_GCM_SHA384",
  "TLS_ECDHE_PSK_WITH_RC4_128_SHA",
  "TLS_ECDHE_PSK_WITH_3DES_EDE_CBC_SHA",
  "TLS_ECDHE_PSK_WITH_AES_128_CBC_SHA",
  "TLS_ECDHE_PSK_WITH_AES_256_CBC_SHA",
  "TLS_ECDHE_PSK_WITH_AES_128_CBC_SHA256",
  "TLS_ECDHE_PSK_WITH_AES_256_CBC_SHA384",
  "TLS_ECDHE_PSK_WITH_NULL_SHA",
  "TLS_ECDHE_PSK_WITH_NULL_SHA256",
  "TLS_ECDHE_PSK_WITH_NULL_SHA384",
  "TLS_RSA_WITH_ARIA_128_CBC_SHA256",
  "TLS_RSA_WITH_ARIA_256_CBC_SHA384",
  "TLS_DH_DSS_WITH_ARIA_128_CBC_SHA256",
  "TLS_DH_DSS_WITH_ARIA_256_CBC_SHA384",
  "TLS_DH_RSA_WITH_ARIA_128_CBC_SHA256",
  "TLS_DH_RSA_WITH_ARIA_256_CBC_SHA384",
  "TLS_DHE_DSS_WITH_ARIA_128_CBC_SHA256",
  "TLS_DHE_DSS_WITH_ARIA_256_CBC_SHA384",
  "TLS_DHE_RSA_WITH_ARIA_128_CBC_SHA256",
  "TLS_DHE_RSA_WITH_ARIA_256_CBC_SHA384",
  "TLS_DH_anon_WITH_ARIA_128_CBC_SHA256",
  "TLS_DH_anon_WITH_ARIA_256_CBC_SHA384",
  "TLS_ECDHE_ECDSA_WITH_ARIA_128_CBC_SHA256",
  "TLS_ECDHE_ECDSA_WITH_ARIA_256_CBC_SHA384",
  "TLS_ECDH_ECDSA_WITH_ARIA_128_CBC_SHA256",
  "TLS_ECDH_ECDSA_WITH_ARIA_256_CBC_SHA384",
  "TLS_ECDHE_RSA_WITH_ARIA_128_CBC_SHA256",
  "TLS_ECDHE_RSA_WITH_ARIA_256_CBC_SHA384",
  "TLS_ECDH_RSA_WITH_ARIA_128_CBC_SHA256",
  "TLS_ECDH_RSA_WITH_ARIA_256_CBC_SHA384",
  "TLS_RSA_WITH_ARIA_128_GCM_SHA256",
  "TLS_RSA_WITH_ARIA_256_GCM_SHA384",
  "TLS_DH_RSA_WITH_ARIA_128_GCM_SHA256",
  "TLS_DH_RSA_WITH_ARIA_256_GCM_SHA384",
  "TLS_DH_DSS_WITH_ARIA_128_GCM_SHA256",
  "TLS_DH_DSS_WITH_ARIA_256_GCM_SHA384",
  "TLS_DH_anon_WITH_ARIA_128_GCM_SHA256",
  "TLS_DH_anon_WITH_ARIA_256_GCM_SHA384",
  "TLS_ECDH_ECDSA_WITH_ARIA_128_GCM_SHA256",
  "TLS_ECDH_ECDSA_WITH_ARIA_256_GCM_SHA384",
  "TLS_ECDH_RSA_WITH_ARIA_128_GCM_SHA256",
  "TLS_ECDH_RSA_WITH_ARIA_256_GCM_SHA384",
  "TLS_PSK_WITH_ARIA_128_CBC_SHA256",
  "TLS_PSK_WITH_ARIA_256_CBC_SHA384",
  "TLS_DHE_PSK_WITH_ARIA_128_CBC_SHA256",
  "TLS_DHE_PSK_WITH_ARIA_256_CBC_SHA384",
  "TLS_RSA_PSK_WITH_ARIA_128_CBC_SHA256",
  "TLS_RSA_PSK_WITH_ARIA_256_CBC_SHA384",
  "TLS_PSK_WITH_ARIA_128_GCM_SHA256",
  "TLS_PSK_WITH_ARIA_256_GCM_SHA384",
  "TLS_RSA_PSK_WITH_ARIA_128_GCM_SHA256",
  "TLS_RSA_PSK_WITH_ARIA_256_GCM_SHA384",
  "TLS_ECDHE_PSK_WITH_ARIA_128_CBC_SHA256",
  "TLS_ECDHE_PSK_WITH_ARIA_256_CBC_SHA384",
  "TLS_ECDHE_ECDSA_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_ECDHE_ECDSA_WITH_CAMELLIA_256_CBC_SHA384",
  "TLS_ECDH_ECDSA_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_ECDH_ECDSA_WITH_CAMELLIA_256_CBC_SHA384",
  "TLS_ECDHE_RSA_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_ECDHE_RSA_WITH_CAMELLIA_256_CBC_SHA384",
  "TLS_ECDH_RSA_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_ECDH_RSA_WITH_CAMELLIA_256_CBC_SHA384",
  "TLS_RSA_WITH_CAMELLIA_128_GCM_SHA256",
  "TLS_RSA_WITH_CAMELLIA_256_GCM_SHA384",
  "TLS_DH_RSA_WITH_CAMELLIA_128_GCM_SHA256",
  "TLS_DH_RSA_WITH_CAMELLIA_256_GCM_SHA384",
  "TLS_DH_DSS_WITH_CAMELLIA_128_GCM_SHA256",
  "TLS_DH_DSS_WITH_CAMELLIA_256_GCM_SHA384",
  "TLS_DH_anon_WITH_CAMELLIA_128_GCM_SHA256",
  "TLS_DH_anon_WITH_CAMELLIA_256_GCM_SHA384",
  "TLS_ECDH_ECDSA_WITH_CAMELLIA_128_GCM_SHA256",
  "TLS_ECDH_ECDSA_WITH_CAMELLIA_256_GCM_SHA384",
  "TLS_ECDH_RSA_WITH_CAMELLIA_128_GCM_SHA256",
  "TLS_ECDH_RSA_WITH_CAMELLIA_256_GCM_SHA384",
  "TLS_PSK_WITH_CAMELLIA_128_GCM_SHA256",
  "TLS_PSK_WITH_CAMELLIA_256_GCM_SHA384",
  "TLS_RSA_PSK_WITH_CAMELLIA_128_GCM_SHA256",
  "TLS_RSA_PSK_WITH_CAMELLIA_256_GCM_SHA384",
  "TLS_PSK_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_PSK_WITH_CAMELLIA_256_CBC_SHA384",
  "TLS_DHE_PSK_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_DHE_PSK_WITH_CAMELLIA_256_CBC_SHA384",
  "TLS_RSA_PSK_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_RSA_PSK_WITH_CAMELLIA_256_CBC_SHA384",
  "TLS_ECDHE_PSK_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_ECDHE_PSK_WITH_CAMELLIA_256_CBC_SHA384",
  "TLS_RSA_WITH_AES_128_CCM",
  "TLS_RSA_WITH_AES_256_CCM",
  "TLS_RSA_WITH_AES_128_CCM_8",
  "TLS_RSA_WITH_AES_256_CCM_8",
  "TLS_PSK_WITH_AES_128_CCM",
  "TLS_PSK_WITH_AES_256_CCM",
  "TLS_PSK_WITH_AES_128_CCM_8",
  "TLS_PSK_WITH_AES_256_CCM_8"
]

/- RFC 9113 §9.2.1, verbatim:

   This section describes restrictions on the TLS 1.2 feature set that
   can be used with HTTP/2.  Due to deployment limitations, it might not
   be possible to fail TLS negotiation when these restrictions are not
   met.  An endpoint MAY immediately terminate an HTTP/2 connection that
   does not meet these TLS requirements with a connection error
   (Section 5.4.1) of type INADEQUATE_SECURITY.

   Implementations MUST support ephemeral key exchange sizes of at least
   2048 bits for cipher suites that use ephemeral finite field Diffie-
   Hellman (DHE) (Section 8.1.2 of [TLS12]) and 224 bits for cipher
   suites that use ephemeral elliptic curve Diffie-Hellman (ECDHE)
   [RFC8422].  Clients MUST accept DHE sizes of up to 4096 bits.
   Endpoints MAY treat negotiation of key sizes smaller than the lower
   limits as a connection error (Section 5.4.1) of type
   INADEQUATE_SECURITY.
-/
/- RFC 9113 §9.2.2, verbatim:

   Endpoints MAY choose to generate a connection error (Section 5.4.1)
   of type INADEQUATE_SECURITY if one of the prohibited cipher suites is
   negotiated.  A deployment that chooses to use a prohibited cipher
   suite risks triggering a connection error unless the set of potential
   peers is known to accept that cipher suite.
-/

/-- §9.2.1: "An endpoint MAY immediately terminate an HTTP/2 connection that
    does not meet these TLS requirements with a connection error
    (Section 5.4.1) of type INADEQUATE_SECURITY." §9.2: "Implementations of
    HTTP/2 MUST use TLS version 1.2 [TLS12] or higher". §9.2.1: "A deployment
    of HTTP/2 over TLS 1.2 MUST disable compression." and "Endpoints MAY
    treat negotiation of key sizes smaller than the lower limits as a
    connection error (Section 5.4.1) of type INADEQUATE_SECURITY." §9.2.2:
    "Endpoints MAY choose to generate a connection error (Section 5.4.1) of
    type INADEQUATE_SECURITY if one of the prohibited cipher suites is
    negotiated."

    The conditions under which an endpoint may close with
    INADEQUATE_SECURITY: a version below TLS 1.2, or on TLS 1.2 a prohibited
    cipher suite, TLS compression, or an ephemeral key below 2048 (DHE) or
    224 (ECDHE) bits. -/
def securityInadequate (s : TlsSession) : Bool :=
  s.version < tls12 || (s.version == tls12 && (prohibitedSuites.contains s.suite ||
    s.compression != 0 || match s.keyExchange with
      | .dhe bits => bits < 2048
      | .ecdhe bits => bits < 224
      | .static => false))

/- RFC 9113 §9.2.2, verbatim:

   Implementations MUST NOT generate this error in reaction to the
   negotiation of a cipher suite that is not prohibited.  Consequently,
   when clients offer a cipher suite that is not prohibited, they have
   to be prepared to use that cipher suite with HTTP/2.
-/

/-- §9.2.2: "Implementations MUST NOT generate this error in reaction to the
    negotiation of a cipher suite that is not prohibited." A connection error
    `e` raised over the TLS session `s` is INADEQUATE_SECURITY only when one
    of the conditions of `securityInadequate` holds. -/
def SecurityErrorAllowed (s : TlsSession) (e : ErrorCode) : Prop :=
  e = .inadequateSecurity → securityInadequate s = true

/-! ### Extensions and debug data (sections 5.5, 6.8) -/

/-- §5.5: an extension as its definition specifies it. -/
structure Extension where
  /-- It changes existing protocol elements or state. -/
  changesExisting : Bool
  /-- The setting that negotiates it, as identifier and initial value, if any. -/
  setting : Option (Nat × Nat)
  /-- The setting values that indicate willingness to use it. -/
  willing : Nat → Bool

/-- §6.5.2: an endpoint's value of a setting: the last value it sent, or the
    initial value. -/
def settingOf (id initial : Nat) (sent : List Setting) : Nat :=
  ((sent.filter (·.id == id)).getLast?.map (·.value)).getD initial

/- RFC 9113 §5.5, verbatim:

   This document doesn't mandate a specific method for negotiating the
   use of an extension but notes that a setting (Section 6.5.2) could be
   used for that purpose.  If both peers set a value that indicates
   willingness to use the extension, then the extension can be used.  If
   a setting is used for extension negotiation, the initial value MUST
   be defined in such a fashion that the extension is initially
   disabled.
-/

/-- §5.5: "If a setting is used for extension negotiation, the initial value
    MUST be defined in such a fashion that the extension is initially
    disabled." -/
def ExtensionDefined (e : Extension) : Prop :=
  ∀ id initial, e.setting = some (id, initial) → e.willing initial = false

/- RFC 9113 §5.5, verbatim:

   An extension that changes existing protocol elements or state MUST be
   negotiated before being used.  For example, an extension that changes
   the layout of the HEADERS frame cannot be used until the peer has
   given a positive signal that this is acceptable.  In this case, it
   could also be necessary to coordinate when the revised layout comes
   into effect.  For example, treating frames other than DATA frames as
   flow controlled requires a change in semantics that both endpoints
   need to understand, so this can only be done through negotiation.

   This document doesn't mandate a specific method for negotiating the
   use of an extension but notes that a setting (Section 6.5.2) could be
   used for that purpose.  If both peers set a value that indicates
   willingness to use the extension, then the extension can be used.  If
   a setting is used for extension negotiation, the initial value MUST
   be defined in such a fashion that the extension is initially
   disabled.
-/

/-- §5.5: "An extension that changes existing protocol elements or state MUST
    be negotiated before being used. ... This document doesn't mandate a
    specific method for negotiating the use of an extension but notes that a
    setting (Section 6.5.2) could be used for that purpose. If both peers set
    a value that indicates willingness to use the extension, then the
    extension can be used."

    Through its setting, both endpoints' values indicate willingness; through
    another method, that method has completed (`agreed`). -/
def ExtensionUsable (e : Extension) (ours peers : List Setting) (agreed : Bool) : Prop :=
  e.changesExisting = true → match e.setting with
    | some (id, initial) =>
      e.willing (settingOf id initial ours) = true ∧ e.willing (settingOf id initial peers) = true
    | none => agreed = true

/- RFC 9113 §6.8, verbatim:

   Endpoints MAY append opaque data to the frame payload of any GOAWAY
   frame.  Additional debug data is intended for diagnostic purposes
   only and carries no semantic value.  Debug information could contain
   security- or privacy-sensitive data.  Logged or otherwise
   persistently stored debug data MUST have adequate safeguards to
   prevent unauthorized access.
-/

/-- §6.8: "Logged or otherwise persistently stored debug data MUST have
    adequate safeguards to prevent unauthorized access." The principals that
    read persistently stored GOAWAY debug data: only principals the storage
    authorizes read it. -/
def DebugDataProtected (authorized : Nat → Bool) (readers : List Nat) : Prop :=
  ∀ p ∈ readers, authorized p = true

/-! ### The HPACK coder of an intermediary (RFC 7541 sections 6.2.3, 7.1.3) -/

/- RFC 7541 §6.2.3, verbatim:

   A literal header field never-indexed representation results in
   appending a header field to the decoded header list without altering
   the dynamic table.  Intermediaries MUST use the same representation
   for encoding this header field.
-/
/- RFC 7541 §7.1.3, verbatim:

   An intermediary MUST NOT re-encode a value that uses the never-
   indexed literal representation with another representation that would
   index it.  If HPACK is used for re-encoding, the never-indexed
   literal representation MUST be used.
-/

/-- RFC 7541 §6.2.3: "A literal header field never-indexed representation
    results in appending a header field to the decoded header list without
    altering the dynamic table. Intermediaries MUST use the same
    representation for encoding this header field". RFC 7541 §7.1.3: "An
    intermediary MUST NOT re-encode a value that uses the never-indexed
    literal representation with another representation that would index it.
    If HPACK is used for re-encoding, the never-indexed literal
    representation MUST be used."

    `received` is the list the decoder gave for a received field block.
    `sent` is the list the encoder is given for a field block this endpoint
    writes. `source i = some j` says the `i`-th field sent forwards the
    `j`-th field received; a field the endpoint generates itself has no
    source. Every forwarded field keeps its name and value, and one received
    as never-indexed is given to the encoder as never-indexed, which
    `Hpack.EncoderAllowed` then writes with the never-indexed literal. -/
def NeverIndexedForwarded (received : List Hpack.Decoded) (sent : List Hpack.Input)
    (source : Nat → Option Nat) : Prop :=
  ∀ (i j : Nat) (x : Hpack.Input) (d : Hpack.Decoded), sent[i]? = some x → source i = some j →
    received[j]? = some d →
    d.neverIndexed = true → x.field = d.field ∧ x.neverIndexed = true

/-! ### Translation, forwarding and authority (sections 8.2.2, 8.3.1) -/

/-- RFC 9110 §5.6.3: "OWS = *( SP / HTAB )". -/
def ows (b : UInt8) : Bool := b == 32 || b == 9

def trim (bs : Bytes) : Bytes := ((bs.dropWhile ows).reverse.dropWhile ows).reverse

/-- RFC 9110 §7.6.1: "Connection = #connection-option", "connection-option =
    token", "Connection options are case-insensitive." The connection options
    the Connection fields list, folded to lowercase. -/
def connectionOptions (fs : List Field) : List Bytes :=
  (fs.filter (fun f => lower f.name == ascii "connection")).flatMap
    (fun f => (f.value.splitOn 44).map (fun o => lower (trim o)))

/- RFC 9113 §8.2.2, verbatim:

   HTTP/2 does not use the Connection header field (Section 7.6.1 of
   [HTTP]) to indicate connection-specific header fields; in this
   protocol, connection-specific metadata is conveyed by other means.
   An endpoint MUST NOT generate an HTTP/2 message containing
   connection-specific header fields.  This includes the Connection
   header field and those listed as having connection-specific semantics
   in Section 7.6.1 of [HTTP] (that is, Proxy-Connection, Keep-Alive,
   Transfer-Encoding, and Upgrade).  Any message containing connection-
   specific header fields MUST be treated as malformed (Section 8.1.1).

   The only exception to this is the TE header field, which MAY be
   present in an HTTP/2 request; when it is, it MUST NOT contain any
   value other than "trailers".
-/

/-- §8.2.2: "An endpoint MUST NOT generate an HTTP/2 message containing
    connection-specific header fields. This includes the Connection header
    field and those listed as having connection-specific semantics in
    Section 7.6.1 of [HTTP] (that is, Proxy-Connection, Keep-Alive,
    Transfer-Encoding, and Upgrade)." and "The only exception to this is the
    TE header field, which MAY be present in an HTTP/2 request; when it is,
    it MUST NOT contain any value other than "trailers"." RFC 9110 §7.6.1:
    the fields a Connection field names are connection-specific too.

    Whether `f` is connection-specific in the message `fs`. -/
def connectionSpecific (fs : List Field) (f : Field) : Bool :=
  let n := lower f.name
  ["connection", "proxy-connection", "keep-alive", "transfer-encoding", "upgrade"].any
    (fun x => n == ascii x) ||
  (connectionOptions fs).contains n || (n == ascii "te" && f.value != ascii "trailers")

/- RFC 9113 §8.2.2, verbatim:

   An intermediary transforming an HTTP/1.x message to HTTP/2 MUST
   remove connection-specific header fields as discussed in
   Section 7.6.1 of [HTTP], or their messages will be treated by other
   HTTP/2 endpoints as malformed (Section 8.1.1).
-/

/-- §8.2.2: "An intermediary transforming an HTTP/1.x message to HTTP/2 MUST
    remove connection-specific header fields as discussed in Section 7.6.1 of
    [HTTP], or their messages will be treated by other HTTP/2 endpoints as
    malformed (Section 8.1.1)." The HTTP/2 message `out` made from the
    HTTP/1.x message `http1` carries no field that is connection-specific in
    it. -/
def FromHttp1 (http1 out : List Field) : Prop :=
  ∀ f ∈ out, connectionSpecific http1 f = false

/-- RFC 9110 §5.1: `f` passes on the field of the received message `fs` with
    the same value and a name equal up to case, so a translation to HTTP/1.1
    may recase the name. -/
def carriedFrom (fs : List Field) (f : Field) : Bool :=
  fs.any (fun g => lower g.name == lower f.name && g.value == f.value)

/- RFC 9113 §8.3.1, verbatim:

   *  The ":authority" pseudo-header field conveys the authority portion
      (Section 3.2 of [RFC3986]) of the target URI (Section 7.1 of
      [HTTP]).  The recipient of an HTTP/2 request MUST NOT use the Host
      header field to determine the target URI if ":authority" is
      present.
-/

/-- §8.3.1: "The recipient of an HTTP/2 request MUST NOT use the Host header
    field to determine the target URI if ":authority" is present." The
    authority of a received request's target URI: ":authority" when present;
    Host is used only when ":authority" is absent. -/
def targetAuthority (fs : List Field) : Option Bytes :=
  match values fs ":authority" with
  | [] => one fs "host"
  | _ => one fs ":authority"

/- RFC 9113 §8.3.1, verbatim:

      Clients that generate HTTP/2 requests directly MUST use the
      ":authority" pseudo-header field to convey authority information,
      unless there is no authority information to convey (in which case
      it MUST NOT generate ":authority").

      An intermediary that forwards a request over HTTP/2 MUST construct
      an ":authority" pseudo-header field using the authority
      information from the control data of the original request, unless
      the original request's target URI does not contain authority
      information (in which case it MUST NOT generate ":authority").
      Note that the Host header field is not the sole source of this
      information; see Section 7.2 of [HTTP].
-/

/-- §8.3.1: "Clients that generate HTTP/2 requests directly MUST use the
    ":authority" pseudo-header field to convey authority information, unless
    there is no authority information to convey (in which case it MUST NOT
    generate ":authority")." and "An intermediary that forwards a request
    over HTTP/2 MUST construct an ":authority" pseudo-header field using the
    authority information from the control data of the original request,
    unless the original request's target URI does not contain authority
    information (in which case it MUST NOT generate ":authority")."

    The request carries ":authority" exactly when the target URI (for an
    intermediary, the original request's control data) has authority
    information, and then with that value. -/
def AuthorityConveyed (authority : Option Bytes) (fs : List Field) : Prop :=
  values fs ":authority" = authority.toList

/- RFC 9113 §8.3.1, verbatim:

      An intermediary that needs to generate a Host header field (which
      might be necessary to construct an HTTP/1.1 request) MUST use the
      value from the ":authority" pseudo-header field as the value of
      the Host field, unless the intermediary also changes the request
      target.  This replaces any existing Host field to avoid potential
      vulnerabilities in HTTP routing.
-/

/-- §8.3.1: "An intermediary that needs to generate a Host header field
    (which might be necessary to construct an HTTP/1.1 request) MUST use the
    value from the ":authority" pseudo-header field as the value of the Host
    field, unless the intermediary also changes the request target. This
    replaces any existing Host field to avoid potential vulnerabilities in
    HTTP routing."

    The HTTP/1.1 request `out` generated from the HTTP/2 request `fs` without
    changing the request target has exactly one Host field, with the
    ":authority" value. -/
def HostFromAuthority (fs out : List Field) (targetChanged : Bool) : Prop :=
  targetChanged = false → ∀ authority, one fs ":authority" = some authority →
    (out.filter (fun f => lower f.name == ascii "host")).map (·.value) = [authority]

/-! ### Push, connections, padding, CONNECT and compression
(sections 8.4.1, 8.5, 9.1, 10.6, 10.7) -/

/- RFC 9113 §8.4.1, verbatim:

   The server SHOULD send PUSH_PROMISE (Section 6.6) frames prior to
   sending any frames that reference the promised responses.  This
   avoids a race where clients issue requests prior to receiving any
   PUSH_PROMISE frames.
-/

/-- §8.4.1: "The server SHOULD send PUSH_PROMISE (Section 6.6) frames prior
    to sending any frames that reference the promised responses. This avoids
    a race where clients issue requests prior to receiving any PUSH_PROMISE
    frames." `sent` is the frames a server writes, in order. `references f p`
    is the HTTP layer's knowledge that frame `f` carries a reference to the
    response promised on stream `p` (for example a link in DATA to the pushed
    resource). Every such frame comes after the PUSH_PROMISE for `p`. -/
def PromiseBeforeReference (sent : List Frame) (references : Frame → Nat → Bool) : Prop :=
  ∀ (i : Nat) (f : Frame) (p : Nat), sent[i]? = some f → references f p = true →
    ∃ j : Nat, j < i ∧ ∃ id complete padding block,
      sent[j]? = some (Frame.pushPromise id complete padding p block)

/-- §9.1: one HTTP/2 connection a client has open, as its connection manager
    knows it: the host and port it was opened for ("derived from a URI, a
    selected alternative service, or a configured proxy"), the server_name and
    client certificate it uses, and whether it was opened as a replacement
    for another ("to replace connections that are near to exhausting the
    available stream identifier space, to refresh the keying material for a
    TLS connection, or to replace connections that have encountered
    errors"). -/
structure OpenConnection where
  host : Bytes
  port : Nat
  serverName : Option Bytes
  clientCertificate : Option Bytes
  replacement : Bool
  deriving DecidableEq, Repr

/- RFC 9113 §9.1, verbatim:

   Clients SHOULD NOT open more than one HTTP/2 connection to a given
   host and port pair, where the host is derived from a URI, a selected
   alternative service [ALT-SVC], or a configured proxy.

   A client can create additional connections as replacements, either to
   replace connections that are near to exhausting the available stream
   identifier space (Section 5.1.1), to refresh the keying material for
   a TLS connection, or to replace connections that have encountered
   errors (Section 5.4.1).

   A client MAY open multiple connections to the same IP address and TCP
   port using different Server Name Indication [TLS-EXT] values or to
   provide different TLS client certificates but SHOULD avoid creating
   multiple connections with the same configuration.
-/

/-- §9.1: "Clients SHOULD NOT open more than one HTTP/2 connection to a given
    host and port pair, where the host is derived from a URI, a selected
    alternative service [ALT-SVC], or a configured proxy." "A client can
    create additional connections as replacements". "A client MAY open
    multiple connections to the same IP address and TCP port using different
    Server Name Indication [TLS-EXT] values or to provide different TLS
    client certificates but SHOULD avoid creating multiple connections with
    the same configuration." Two open connections for the same host and port
    with the same server_name and client certificate exist only when one of
    them is a replacement. -/
def ConnectionsDistinct (open_ : List OpenConnection) : Prop :=
  ∀ (i j : Nat) (a b : OpenConnection), i ≠ j → open_[i]? = some a → open_[j]? = some b →
    a.host = b.host → a.port = b.port → a.serverName = b.serverName →
    a.clientCertificate = b.clientCertificate →
    a.replacement = true ∨ b.replacement = true

/- RFC 9113 §10.7, verbatim:

   Intermediaries SHOULD retain padding for DATA frames but MAY drop
   padding for HEADERS and PUSH_PROMISE frames.  A valid reason for an
   intermediary to change the amount of padding of frames is to improve
   the protections that padding provides.
-/

/-- §10.7: "Intermediaries SHOULD retain padding for DATA frames but MAY drop
    padding for HEADERS and PUSH_PROMISE frames. A valid reason for an
    intermediary to change the amount of padding of frames is to improve the
    protections that padding provides." `received` is the DATA frames of one
    message an intermediary received and `forwarded` the DATA frames it
    forwards them as. Unless it changes the amount to improve the protection
    (`improves`), the padding forwarded is the padding received, Pad Length
    octets included (`paddingSize`). Padding of HEADERS and PUSH_PROMISE
    frames is not constrained. -/
def DataPaddingRetained (received forwarded : List Frame) (improves : Bool) : Prop :=
  let padding (fs : List Frame) : Nat :=
    (fs.map (fun f => match f with
      | .data _ _ p _ => paddingSize p
      | _ => 0)).sum
  improves = false → padding forwarded = padding received

/-- §8.5: what a proxy does on the TCP connection of a tunnel stream. -/
inductive TcpAction where
  | data (stream : Nat) (bytes : Bytes) (fin : Bool)
  | reset (stream : Nat)
  deriving DecidableEq, Repr

/- RFC 9113 §8.5, verbatim:

   A TCP connection error is signaled with RST_STREAM.  A proxy treats
   any error in the TCP connection, which includes receiving a TCP
   segment with the RST bit set, as a stream error (Section 5.4.2) of
   type CONNECT_ERROR.  Correspondingly, a proxy MUST send a TCP segment
   with the RST bit set if it detects an error with the stream or the
   HTTP/2 connection.
-/

/-- §8.5: "Correspondingly, a proxy MUST send a TCP segment with the RST bit
    set if it detects an error with the stream or the HTTP/2 connection."
    `errored` are the tunnel streams on which the proxy detected a stream
    error or that an HTTP/2 connection error ended; for each, the proxy
    resets that tunnel's TCP connection. -/
def TunnelResetsSent (errored : List Nat) (tcp : List TcpAction) : Prop :=
  ∀ id ∈ errored, TcpAction.reset id ∈ tcp

/-- §10.6: where content given to a compressor comes from. -/
inductive Source where
  | confidential | attacker | unknown
  deriving DecidableEq, Repr

/- RFC 9113 §10.6, verbatim:

   Implementations communicating on a secure channel MUST NOT compress
   content that includes both confidential and attacker-controlled data
   unless separate compression dictionaries are used for each source of
   data.  Compression MUST NOT be used if the source of data cannot be
   reliably determined.  Generic stream compression, such as that
   provided by TLS, MUST NOT be used with HTTP/2 (see Section 9.2).
-/

/-- §10.6: "Implementations communicating on a secure channel MUST NOT
    compress content that includes both confidential and attacker-controlled
    data unless separate compression dictionaries are used for each source of
    data. Compression MUST NOT be used if the source of data cannot be
    reliably determined. Generic stream compression, such as that provided by
    TLS, MUST NOT be used with HTTP/2 (see Section 9.2)."

    One compressor's input, as each segment's source and dictionary. Content
    of unknown source is never compressed. On a secure channel, confidential
    and attacker-controlled content never share a dictionary. Generic stream
    compression is excluded by `TlsCarries`. -/
def CompressionAllowed (secure : Bool) (segments : List (Source × Nat)) : Prop :=
  (∀ p ∈ segments, p.1 ≠ .unknown) ∧
  (secure = true → ∀ a ∈ segments, ∀ b ∈ segments,
    a.1 = .confidential → b.1 = .attacker → a.2 ≠ b.2)

end Http2.Layers

end
