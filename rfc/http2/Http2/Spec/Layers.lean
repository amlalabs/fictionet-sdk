import Http2.Spec.Layers.Part1

section

namespace Http2.Layers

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
