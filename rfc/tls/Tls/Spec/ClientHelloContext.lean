import Tls.Spec.ClientHelloViews

section
namespace Tls

/-! ## §4.1.2 Receiving a ClientHello (server) -/

/- RFC text (verbatim):
RFC 8446 4.1.2:
  When a client first connects to a server, it is REQUIRED to send the
  ClientHello as its first TLS message.  The client will also send a
  ClientHello when the server has responded to its ClientHello with a
  HelloRetryRequest.  In that case, the client MUST send the same
  ClientHello without modification, except as follows:

RFC 8446 4.1.2:
  extensions:  Clients request extended functionality from servers by
     sending data in the extensions field.  The actual "Extension"
     format is defined in Section 4.2.  In TLS 1.3, the use of certain
     extensions is mandatory, as functionality has moved into
     extensions to preserve ClientHello compatibility with previous
     versions of TLS.  Servers MUST ignore unrecognized extensions.
-/
/-- The server's view when a ClientHello arrives. -/
structure ServerHelloCtx where
  /- RFC text (verbatim):
  RFC 8446 4.1.2:
    extensions:  Clients request extended functionality from servers by
       sending data in the extensions field.  The actual "Extension"
       format is defined in Section 4.2.  In TLS 1.3, the use of certain
       extensions is mandatory, as functionality has moved into
       extensions to preserve ClientHello compatibility with previous
       versions of TLS.  Servers MUST ignore unrecognized extensions.

  RFC 8446 4.2:
    The table below indicates the messages where a given extension may
    appear, using the following notation: CH (ClientHello),
    SH (ServerHello), EE (EncryptedExtensions), CT (Certificate),
    CR (CertificateRequest), NST (NewSessionTicket), and
    HRR (HelloRetryRequest).  If an implementation receives an extension
    which it recognizes and which is not specified for the message in
    which it appears, it MUST abort the handshake with an
    "illegal_parameter" alert.

  RFC 8446 9.3:
    -  A server receiving a ClientHello MUST correctly ignore all
       unrecognized cipher suites, extensions, and other parameters.
       Otherwise, it may fail to interoperate with newer clients.  In
       TLS 1.3, a client receiving a CertificateRequest or
       NewSessionTicket MUST also ignore all unrecognized extensions.
  -/
  recog : Recognition
  /- RFC text (verbatim):
  RFC 8446 4.1.2:
    When a client first connects to a server, it is REQUIRED to send the
    ClientHello as its first TLS message.  The client will also send a
    ClientHello when the server has responded to its ClientHello with a
    HelloRetryRequest.  In that case, the client MUST send the same
    ClientHello without modification, except as follows:

    -  If a "key_share" extension was supplied in the HelloRetryRequest,
       replacing the list of shares with a list containing a single
       KeyShareEntry from the indicated group.

    -  Removing the "early_data" extension (Section 4.2.10) if one was
       present.  Early data is not permitted after a HelloRetryRequest.

    -  Including a "cookie" extension if one was provided in the
       HelloRetryRequest.

    -  Updating the "pre_shared_key" extension if present by recomputing
       the "obfuscated_ticket_age" and binder values and (optionally)
       removing any PSKs which are incompatible with the server's
       indicated cipher suite.

    -  Optionally adding, removing, or changing the length of the
       "padding" extension [RFC7685].

    -  Other modifications that may be allowed by an extension defined in
       the future and present in the HelloRetryRequest.
  -/
  /-- After a HelloRetryRequest: the first ClientHello and the
  HelloRetryRequest, when the server kept them. A server answering
  statelessly (§4.2.2) keeps neither. -/
  retry : Option (ClientHello × ServerHello)
  /- RFC text (verbatim):
  RFC 8446 4.2.2:
    -  Allowing the server to offload state to the client, thus allowing
       it to send a HelloRetryRequest without storing any state.  The
       server can do this by storing the hash of the ClientHello in the
       HelloRetryRequest cookie (protected with some suitable integrity
       protection algorithm).

  RFC 8446 4.2.2:
    When a server is operating statelessly, it may receive an unprotected
    record of type change_cipher_spec between the first and second
    ClientHello (see Section 5).  Since the server is not storing any
    state, this will appear as if it were the first message to be
    received.  Servers operating statelessly MUST ignore these records.
  -/
  /-- The server sent HelloRetryRequests statelessly, carrying its state in
  the cookie (§4.2.2), so it cannot tell a first ClientHello from a second
  one by its own state. -/
  stateless : Bool
  /- RFC text (verbatim):
  RFC 8446 4.2.11:
    Each PSK is associated with a single Hash algorithm.  For PSKs
    established via the ticket mechanism (Section 4.6.1), this is the KDF
    Hash algorithm on the connection where the ticket was established.
    For externally established PSKs, the Hash algorithm MUST be set when

    the PSK is established or default to SHA-256 if no such algorithm is
    defined.  The server MUST ensure that it selects a compatible PSK
    (if any) and cipher suite.
  -/
  /-- The hash of each PSK identity the server knows (§4.2.11: "Each PSK
  is associated with a single Hash algorithm"); `none` for identities it
  does not know. -/
  knownPskHash : Bytes → Option HashAlg
  /- RFC text (verbatim):
  RFC 9001 8.2:
    The quic_transport_parameters extension is carried in the ClientHello
    and the EncryptedExtensions messages during the handshake.  Endpoints
    MUST send the quic_transport_parameters extension; endpoints that
    receive ClientHello or EncryptedExtensions messages without the
    quic_transport_parameters extension MUST close the connection with an
    error of type 0x016d (equivalent to a fatal TLS missing_extension
    alert, see Section 4.8).

  RFC 9001 8.2:
    Endpoints MUST NOT send this extension in a TLS connection that does
    not use QUIC (such as the use of TLS with TCP defined in [TLS13]).  A
    fatal unsupported_extension alert MUST be sent by an implementation
    that supports this extension if the extension is received when the
    transport is not QUIC.
  -/
  /-- RFC 9001 §8.2: what carries this connection's handshake. -/
  transport : Transport
  /- RFC text (verbatim):
  RFC 9001 8.2:
    Endpoints MUST NOT send this extension in a TLS connection that does
    not use QUIC (such as the use of TLS with TCP defined in [TLS13]).  A
    fatal unsupported_extension alert MUST be sent by an implementation
    that supports this extension if the extension is received when the
    transport is not QUIC.
  -/
  /-- RFC 9001 §8.2: the server implements quic_transport_parameters. -/
  quicCapable : Bool

/- RFC text (verbatim):
RFC 8446 4.2.8:
  This vector MAY be empty if the client is requesting a
  HelloRetryRequest.  Each KeyShareEntry value MUST correspond to a
  group offered in the "supported_groups" extension and MUST appear in
  the same order.  However, the values MAY be a non-contiguous subset
  of the "supported_groups" extension and MAY omit the most preferred
  groups.  Such a situation could arise if the most preferred groups
  are new and unlikely to be supported in enough places to make
  pregenerating key shares for them efficient.
-/
/-- §4.2.8: the order rule: "Each KeyShareEntry value MUST correspond to a
group offered in the "supported_groups" extension and MUST appear in the
same order." -/
def SharesFollowGroups (ks : List KeyShareEntry) (gs : List UInt16) : Prop :=
  (ks.map (·.group)).Sublist gs

/- RFC text (verbatim):
RFC 8446 4.1.2:
  -  Updating the "pre_shared_key" extension if present by recomputing
     the "obfuscated_ticket_age" and binder values and (optionally)
     removing any PSKs which are incompatible with the server's
     indicated cipher suite.

RFC 8446 4.1.4:
  In addition, in its updated ClientHello, the client SHOULD NOT offer
  any pre-shared keys associated with a hash other than that of the
  selected cipher suite.  This allows the client to avoid having to
  compute partial hash transcripts for multiple hashes in the second
  ClientHello.
-/
/-- §4.1.2 "(optionally) removing any PSKs which are incompatible with the
server's indicated cipher suite": the identities `ids2` of the second
ClientHello are those of the first (`o1`), in order, with only some
removed. `keep[k]` says identity `k` of the first hello stays, and only an
identity `droppable` (incompatible with the HelloRetryRequest's cipher
suite, as the one judging knows it) may go. Every other PSK must stay: the
RFC allows no other change. -/
def PsksKept (droppable : Nat → PskIdentity → Prop) (o1 : OfferedPsks) (keep : List Bool)
    (ids2 : List PskIdentity) : Prop :=
  keep.length = o1.identities.length ∧
  ids2.map (·.identity) = ((o1.identities.zip keep).filter (·.2)).map (·.1.identity) ∧
  ∀ k i, o1.identities[k]? = some i → keep[k]? = some false → droppable k i

/- RFC text (verbatim):
RFC 8446 4.1.2:
  When a client first connects to a server, it is REQUIRED to send the
  ClientHello as its first TLS message.  The client will also send a
  ClientHello when the server has responded to its ClientHello with a
  HelloRetryRequest.  In that case, the client MUST send the same
  ClientHello without modification, except as follows:

  -  If a "key_share" extension was supplied in the HelloRetryRequest,
     replacing the list of shares with a list containing a single
     KeyShareEntry from the indicated group.

  -  Removing the "early_data" extension (Section 4.2.10) if one was
     present.  Early data is not permitted after a HelloRetryRequest.

  -  Including a "cookie" extension if one was provided in the
     HelloRetryRequest.

  -  Updating the "pre_shared_key" extension if present by recomputing
     the "obfuscated_ticket_age" and binder values and (optionally)
     removing any PSKs which are incompatible with the server's
     indicated cipher suite.

  -  Optionally adding, removing, or changing the length of the
     "padding" extension [RFC7685].

  -  Other modifications that may be allowed by an extension defined in
     the future and present in the HelloRetryRequest.

RFC 8446 4.2.10:
  -  Request that the client send another ClientHello by responding
     with a HelloRetryRequest.  A client MUST NOT include the
     "early_data" extension in its followup ClientHello.  The server
     then ignores early data by skipping all records with an external
     content type of "application_data" (indicating that they are
     encrypted), up to the configured max_early_data_size.

RFC 8446 4.2.2:
  When sending a HelloRetryRequest, the server MAY provide a "cookie"
  extension to the client (this is an exception to the usual rule that
  the only extensions that may be sent are those that appear in the
  ClientHello).  When sending the new ClientHello, the client MUST copy
  the contents of the extension received in the HelloRetryRequest into
  a "cookie" extension in the new ClientHello.  Clients MUST NOT use
  cookies in their initial ClientHello in subsequent connections.

RFC 8446 4.2.8:
  Upon receipt of this extension in a HelloRetryRequest, the client
  MUST verify that (1) the selected_group field corresponds to a group
  which was provided in the "supported_groups" extension in the
  original ClientHello and (2) the selected_group field does not
  correspond to a group which was provided in the "key_share" extension
  in the original ClientHello.  If either of these checks fails, then
  the client MUST abort the handshake with an "illegal_parameter"
  alert.  Otherwise, when sending the new ClientHello, the client MUST

  replace the original "key_share" extension with one containing only a
  new KeyShareEntry for the group indicated in the selected_group field
  of the triggering HelloRetryRequest.

RFC 8446 4.2.11:
  struct {
      PskIdentity identities<7..2^16-1>;
      PskBinderEntry binders<33..2^16-1>;
  } OfferedPsks;

RFC 7685 3:
  The "extension_data" for the extension consists of an arbitrary
  number of zero bytes.  For example, the smallest "padding" extension
  is four bytes long and is encoded as 0x00 0x15 0x00 0x00.  A ten-byte
  extension would include six bytes of "extension_data" and would be
  encoded as:

RFC 7685 3:
  The client MUST fill the padding extension completely with zero
  bytes, although the padding extension_data field may be empty.
-/
/-- §4.1.2: the second ClientHello is "the same ClientHello without
modification, except as follows". Extensions other than "key_share",
"early_data", "cookie", "pre_shared_key" and "padding" keep their bytes and
their order. `droppable` says which PSKs of the first hello may be removed
(`PsksKept`). When every PSK is removed the "pre_shared_key" extension can
no longer be encoded (`identities<7..2^16-1>` needs at least one), so it
goes too. -/
def RetryHelloOk (droppable : Nat → PskIdentity → Prop)
    (ch1 : ClientHello) (hrr : ServerHello) (ch2 : ClientHello) : Prop :=
  ch2.legacyVersion = ch1.legacyVersion ∧
  ch2.random = ch1.random ∧
  ch2.legacySessionId = ch1.legacySessionId ∧
  ch2.cipherSuites = ch1.cipherSuites ∧
  ch2.legacyCompressionMethods = ch1.legacyCompressionMethods ∧
  ch2.extensions.isSome ∧
  -- "Removing the early_data extension (Section 4.2.10) if one was present"
  -- and §4.2.10 "A client MUST NOT include the early_data extension in its
  -- followup ClientHello"; "Including a cookie extension if one was
  -- provided"; "Optionally adding, removing, or changing the length of the
  -- padding extension". The remaining extensions line up one to one.
  (let dropPsk := !(ch2.exts.any fun e => e.etype == ExtType.preSharedKey)
   let keep1 := ch1.exts.filter fun e =>
      e.etype != ExtType.padding && e.etype != ExtType.cookie && e.etype != ExtType.earlyData &&
        !(dropPsk && e.etype == ExtType.preSharedKey)
   let keep2 := ch2.exts.filter fun e =>
      e.etype != ExtType.padding && e.etype != ExtType.cookie
   keep1.length = keep2.length ∧
   ∀ p ∈ keep1.zip keep2,
     p.1.etype = p.2.etype ∧
     (if p.1.etype = ExtType.keyShare then
        -- "If a "key_share" extension was supplied in the
        -- HelloRetryRequest, replacing the list of shares with a list
        -- containing a single KeyShareEntry from the indicated group."
        (∀ g, ExtIs hrr.exts ExtType.keyShare keyShareHRR g →
          ∃ e, keyShareCH.Parses p.2.data [e] ∧ e.group = g) ∧
        ((¬ HasExt hrr.exts ExtType.keyShare) → p.2.data = p.1.data)
      else if p.1.etype = ExtType.preSharedKey then
        -- "Updating the "pre_shared_key" extension if present by
        -- recomputing the "obfuscated_ticket_age" and binder values and
        -- (optionally) removing any PSKs which are incompatible with the
        -- server's indicated cipher suite."
        ∃ o1 o2 keep, offeredPsksG.Parses p.1.data o1 ∧ offeredPsksG.Parses p.2.data o2 ∧
          PsksKept droppable o1 keep o2.identities
      else p.2.data = p.1.data)) ∧
  -- The "pre_shared_key" extension goes only when every PSK may go.
  (HasExt ch1.exts ExtType.preSharedKey → ¬ HasExt ch2.exts ExtType.preSharedKey →
    ∀ o1, OfferedPsksOf ch1 o1 → ∀ k i, o1.identities[k]? = some i → droppable k i) ∧
  -- §4.2.2: "When sending the new ClientHello, the client MUST copy the
  -- contents of the extension received in the HelloRetryRequest into a
  -- "cookie" extension in the new ClientHello."
  (∀ c, findExt hrr.exts ExtType.cookie = some c → findExt ch2.exts ExtType.cookie = some c) ∧
  (findExt hrr.exts ExtType.cookie = none → ¬ HasExt ch2.exts ExtType.cookie) ∧
  -- RFC 7685 §3: "The client MUST fill the padding extension completely
  -- with zero bytes".
  (∀ e ∈ ch2.exts, e.etype = ExtType.padding → PaddingBody e.data)

/- RFC text (verbatim):
RFC 6066 3:
  Literal IPv4 and IPv6 addresses are not permitted in "HostName".
-/
/-- RFC 6066 §3: a literal IPv4 address (four dotted decimal numbers, each
at most 255) or IPv6 address (any text containing ':', which never occurs
in a DNS hostname). -/
def IsIpLiteral («name» : Bytes) : Prop :=
  (0x3A : UInt8) ∈ «name» ∨
  (∃ a b c d : List UInt8,
    «name» = a ++ [0x2E] ++ b ++ [0x2E] ++ c ++ [0x2E] ++ d ∧
    ∀ part ∈ [a, b, c, d], part ≠ [] ∧ (∀ x ∈ part, 0x30 ≤ x ∧ x ≤ 0x39) ∧
      (part.foldl (fun acc x => acc * 10 + (x.toNat - 0x30)) 0) ≤ 255)

/- RFC text (verbatim):
RFC 6066 3:
  "HostName" contains the fully qualified DNS hostname of the server,
  as understood by the client.  The hostname is represented as a byte
  string using ASCII encoding without a trailing dot.  This allows the
  support of internationalized domain names through the use of A-labels
  defined in [RFC5890].  DNS hostnames are case-insensitive.  The
  algorithm to compare hostnames is described in [RFC5890], Section
  2.3.2.4.

RFC 6066 3:
  Literal IPv4 and IPv6 addresses are not permitted in "HostName".

RFC 1034 3.5:
  The labels must follow the rules for ARPANET host names.  They must
  start with a letter, end with a letter or digit, and have as interior
  characters only letters, digits, and hyphen.  There are also some
  restrictions on the length.  Labels must be 63 characters or less.

RFC 1123 2.1:
  The syntax of a legal Internet host name was specified in RFC-952
  [DNS:4].  One aspect of host name syntax is hereby changed: the
  restriction on the first character is relaxed to allow either a
  letter or a digit.  Host software MUST support this more liberal
  syntax.
-/
/-- RFC 6066 §3: HostName is an ASCII DNS hostname without a trailing
dot, rather than arbitrary ASCII text or an address literal. DNS labels
contain letters, digits and interior hyphens (RFC 1034 §3.5, RFC 1123 §2.1). -/
def DnsHostName («name» : Bytes) : Prop :=
  let alnum := fun b : UInt8 =>
    (0x30 ≤ b ∧ b ≤ 0x39) ∨ (0x41 ≤ b ∧ b ≤ 0x5A) ∨ (0x61 ≤ b ∧ b ≤ 0x7A)
  ¬ IsIpLiteral «name» ∧ name.length ≤ 253 ∧
  ∃ labels : List Bytes, labels ≠ [] ∧ «name» = List.intercalate [0x2E] labels ∧
    ∀ label ∈ labels, 1 ≤ label.length ∧ label.length ≤ 63 ∧
      (∀ b ∈ label, alnum b ∨ b = 0x2D) ∧
      (∃ b, label.head? = some b ∧ alnum b) ∧
      (∃ b, label.getLast? = some b ∧ alnum b)

end Tls
end
