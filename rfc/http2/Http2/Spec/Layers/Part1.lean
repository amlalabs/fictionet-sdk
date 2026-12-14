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

end Http2.Layers

end
