import Tls.Spec.ClientHelloContext
import Tls.Spec.ClientPolicy
import Tls.Spec.KeyShares

section
namespace Tls

/- RFC text (verbatim):
RFC 8446 4.1.2:
   legacy_version:  In previous versions of TLS, this field was used for
      version negotiation and represented the highest version number
      supported by the client.  Experience has shown that many servers
      do not properly implement version negotiation, leading to "version
      intolerance" in which the server rejects an otherwise acceptable
      ClientHello with a version number higher than it supports.  In
      TLS 1.3, the client indicates its version preferences in the
      "supported_versions" extension (Section 4.2.1) and the
      legacy_version field MUST be set to 0x0303, which is the version
      number for TLS 1.2.  TLS 1.3 ClientHellos are identified as having
      a legacy_version of 0x0303 and a supported_versions extension
      present with 0x0304 as the highest version indicated therein.
      (See Appendix D for details about backward compatibility.)

RFC 8446 4.1.2:
   legacy_session_id:  Versions of TLS before TLS 1.3 supported a
      "session resumption" feature which has been merged with pre-shared
      keys in this version (see Section 2.2).  A client which has a
      cached session ID set by a pre-TLS 1.3 server SHOULD set this
      field to that value.  In compatibility mode (see Appendix D.4),
      this field MUST be non-empty, so a client not offering a
      pre-TLS 1.3 session MUST generate a new 32-byte value.  This value
      need not be random but SHOULD be unpredictable to avoid
      implementations fixating on a specific value (also known as
      ossification).  Otherwise, it MUST be set as a zero-length vector
      (i.e., a zero-valued single byte length field).

RFC 8446 4.1.2:
   cipher_suites:  A list of the symmetric cipher options supported by
      the client, specifically the record protection algorithm
      (including secret key length) and a hash to be used with HKDF, in
      descending order of client preference.  Values are defined in
      Appendix B.4.  If the list contains cipher suites that the server
      does not recognize, support, or wish to use, the server MUST
      ignore those cipher suites and process the remaining ones as
      usual.  If the client is attempting a PSK key establishment, it
      SHOULD advertise at least one cipher suite indicating a Hash
      associated with the PSK.

RFC 8446 4.1.2:
   legacy_compression_methods:  Versions of TLS before 1.3 supported
      compression with the list of supported compression methods being
      sent in this field.  For every TLS 1.3 ClientHello, this vector
      MUST contain exactly one byte, set to zero, which corresponds to
      the "null" compression method in prior versions of TLS.  If a
      TLS 1.3 ClientHello is received with any other value in this
      field, the server MUST abort the handshake with an
      "illegal_parameter" alert.  Note that TLS 1.3 servers might
      receive TLS 1.2 or prior ClientHellos which contain other
      compression methods and (if negotiating such a prior version) MUST
      follow the procedures for the appropriate prior version of TLS.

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

RFC 8446 4.2:
   When multiple extensions of different types are present, the
   extensions MAY appear in any order, with the exception of
   "pre_shared_key" (Section 4.2.11) which MUST be the last extension in
   the ClientHello (but can appear anywhere in the ServerHello
   extensions block).  There MUST NOT be more than one extension of the
   same type in a given extension block.

RFC 8446 4.2.1:
   The "supported_versions" extension is used by the client to indicate
   which versions of TLS it supports and by the server to indicate which
   version it is using.  The extension contains a list of supported
   versions in preference order, with the most preferred version first.
   Implementations of this specification MUST send this extension in the
   ClientHello containing all versions of TLS which they are prepared to
   negotiate (for this specification, that means minimally 0x0304, but
   if previous versions of TLS are allowed to be negotiated, they MUST
   be present as well).

RFC 8446 4.2.2:
   When sending a HelloRetryRequest, the server MAY provide a "cookie"
   extension to the client (this is an exception to the usual rule that
   the only extensions that may be sent are those that appear in the
   ClientHello).  When sending the new ClientHello, the client MUST copy
   the contents of the extension received in the HelloRetryRequest into
   a "cookie" extension in the new ClientHello.  Clients MUST NOT use
   cookies in their initial ClientHello in subsequent connections.

RFC 8446 4.2.3:
   TLS 1.3 provides two extensions for indicating which signature
   algorithms may be used in digital signatures.  The
   "signature_algorithms_cert" extension applies to signatures in
   certificates, and the "signature_algorithms" extension, which
   originally appeared in TLS 1.2, applies to signatures in
   CertificateVerify messages.  The keys found in certificates MUST also
   be of appropriate type for the signature algorithms they are used
   with.  This is a particular issue for RSA keys and PSS signatures, as
   described below.  If no "signature_algorithms_cert" extension is
   present, then the "signature_algorithms" extension also applies to
   signatures appearing in certificates.  Clients which desire the
   server to authenticate itself via a certificate MUST send the
   "signature_algorithms" extension.  If a server is authenticating via
   a certificate and the client has not sent a "signature_algorithms"
   extension, then the server MUST abort the handshake with a
   "missing_extension" alert (see Section 9.2).

RFC 8446 4.2.3:
   Legacy algorithms:  Indicates algorithms which are being deprecated
      because they use algorithms with known weaknesses, specifically
      SHA-1 which is used in this context with either (1) RSA using
      RSASSA-PKCS1-v1_5 or (2) ECDSA.  These values refer solely to
      signatures which appear in certificates (see Section 4.4.2.2) and
      are not defined for use in signed TLS handshake messages, although
      they MAY appear in "signature_algorithms" and
      "signature_algorithms_cert" for backward compatibility with
      TLS 1.2.  Endpoints SHOULD NOT negotiate these algorithms but are
      permitted to do so solely for backward compatibility.  Clients
      offering these values MUST list them as the lowest priority
      (listed after all other algorithms in SignatureSchemeList).
      TLS 1.3 servers MUST NOT offer a SHA-1 signed certificate unless
      no valid certificate chain can be produced without it (see
      Section 4.4.2.2).

RFC 8446 4.2.3:
   -  In TLS 1.2, the extension contained hash/signature pairs.  The
      pairs are encoded in two octets, so SignatureScheme values have
      been allocated to align with TLS 1.2's encoding.  Some legacy
      pairs are left unallocated.  These algorithms are deprecated as of
      TLS 1.3.  They MUST NOT be offered or negotiated by any
      implementation.  In particular, MD5 [SLOTH], SHA-224, and DSA
      MUST NOT be used.

RFC 8446 4.2.8:
   This vector MAY be empty if the client is requesting a
   HelloRetryRequest.  Each KeyShareEntry value MUST correspond to a
   group offered in the "supported_groups" extension and MUST appear in
   the same order.  However, the values MAY be a non-contiguous subset
   of the "supported_groups" extension and MAY omit the most preferred
   groups.  Such a situation could arise if the most preferred groups
   are new and unlikely to be supported in enough places to make
   pregenerating key shares for them efficient.

   Clients can offer as many KeyShareEntry values as the number of
   supported groups it is offering, each representing a single set of
   key exchange parameters.  For instance, a client might offer shares
   for several elliptic curves or multiple FFDHE groups.  The
   key_exchange values for each KeyShareEntry MUST be generated
   independently.  Clients MUST NOT offer multiple KeyShareEntry values
   for the same group.  Clients MUST NOT offer any KeyShareEntry values
   for groups not listed in the client's "supported_groups" extension.
   Servers MAY check for violations of these rules and abort the
   handshake with an "illegal_parameter" alert if one is violated.

RFC 8446 4.2.8.1:
   Peers MUST validate each other's public key Y by ensuring that 1 < Y
   < p-1.  This check ensures that the remote peer is properly behaved
   and isn't forcing the local system into a small subgroup.

RFC 8446 4.2.8.2:
   For the curves secp256r1, secp384r1, and secp521r1, peers MUST
   validate each other's public value Q by ensuring that the point is a
   valid point on the elliptic curve.  The appropriate validation
   procedures are defined in Section 4.3.7 of [ECDSA] and alternatively
   in Section 5.6.2.3 of [KEYAGREEMENT].  This process consists of three
   steps: (1) verify that Q is not the point at infinity (O), (2) verify
   that for Q = (x, y) both integers x and y are in the correct
   interval, and (3) ensure that (x, y) is a correct solution to the
   elliptic curve equation.  For these curves, implementors do not need
   to verify membership in the correct subgroup.

RFC 8446 4.2.9:
   A client MUST provide a "psk_key_exchange_modes" extension if it
   offers a "pre_shared_key" extension.  If clients offer
   "pre_shared_key" without a "psk_key_exchange_modes" extension,
   servers MUST abort the handshake.  Servers MUST NOT select a key
   exchange mode that is not listed by the client.  This extension also
   restricts the modes for use with PSK resumption.  Servers SHOULD NOT
   send NewSessionTicket with tickets that are not compatible with the
   advertised modes; however, if a server does so, the impact will just
   be that the client's attempts at resumption fail.

   The server MUST NOT send a "psk_key_exchange_modes" extension.

RFC 8446 4.2.10:
   When a PSK is used and early data is allowed for that PSK, the client
   can send Application Data in its first flight of messages.  If the
   client opts to do so, it MUST supply both the "pre_shared_key" and
   "early_data" extensions.

RFC 8446 4.2.10:
   The parameters for the 0-RTT data (version, symmetric cipher suite,
   Application-Layer Protocol Negotiation (ALPN) [RFC7301] protocol,
   etc.) are those associated with the PSK in use.  For externally
   provisioned PSKs, the associated values are those provisioned along
   with the key.  For PSKs established via a NewSessionTicket message,
   the associated values are those which were negotiated in the
   connection which established the PSK.  The PSK used to encrypt the
   early data MUST be the first PSK listed in the client's
   "pre_shared_key" extension.

RFC 8446 4.2.11:
   identities:  A list of the identities that the client is willing to
      negotiate with the server.  If sent alongside the "early_data"
      extension (see Section 4.2.10), the first identity is the one used
      for 0-RTT data.

RFC 8446 4.2.11:
   binders:  A series of HMAC values, one for each value in the
      identities list and in the same order, computed as described
      below.

RFC 8446 4.2.11:
   The "pre_shared_key" extension MUST be the last extension in the
   ClientHello (this facilitates implementation as described below).
   Servers MUST check that it is the last extension and otherwise fail
   the handshake with an "illegal_parameter" alert.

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

   The PskBinderEntry is computed in the same way as the Finished
   message (Section 4.4.4) but with the BaseKey being the binder_key
   derived via the key schedule from the corresponding PSK which is
   being offered (see Section 7.1).

RFC 8446 4.6.1:
   ticket_lifetime:  Indicates the lifetime in seconds as a 32-bit
      unsigned integer in network byte order from the time of ticket
      issuance.  Servers MUST NOT use any value greater than
      604800 seconds (7 days).  The value of zero indicates that the
      ticket should be discarded immediately.  Clients MUST NOT cache
      tickets for longer than 7 days, regardless of the ticket_lifetime,
      and MAY delete tickets earlier based on local policy.  A server
      MAY treat a ticket as valid for a shorter period of time than what
      is stated in the ticket_lifetime.

RFC 8446 9.2:
   A client is considered to be attempting to negotiate using this
   specification if the ClientHello contains a "supported_versions"
   extension with 0x0304 contained in its body.  Such a ClientHello
   message MUST meet the following requirements:

   -  If not containing a "pre_shared_key" extension, it MUST contain
      both a "signature_algorithms" extension and a "supported_groups"
      extension.

   -  If containing a "supported_groups" extension, it MUST also contain
      a "key_share" extension, and vice versa.  An empty
      KeyShare.client_shares vector is permitted.

   Servers receiving a ClientHello which does not conform to these
   requirements MUST abort the handshake with a "missing_extension"
   alert.

RFC 8446 9.3:
   For this to work, implementations MUST correctly handle extensible
   fields:

   -  A client sending a ClientHello MUST support all parameters
      advertised in it.  Otherwise, the server may fail to interoperate
      by selecting one of those parameters.

RFC 6066 3:
   The ServerNameList MUST NOT contain more than one name of the same
   name_type.  If the server understood the ClientHello extension but
   does not recognize the server name, the server SHOULD take one of two
   actions: either abort the handshake by sending a fatal-level
   unrecognized_name(112) alert or continue the handshake.  It is NOT
   RECOMMENDED to send a warning-level unrecognized_name(112) alert,
   because the client's behavior in response to warning-level alerts is
   unpredictable.  If there is a mismatch between the server name used
   by the client application and the server name of the credential
   chosen by the server, this mismatch will become apparent when the
   client application performs the server endpoint identification, at
   which point the client application will have to decide whether to
   proceed with the communication.  TLS implementations are encouraged
   to make information available to application callers about warning-
   level alerts that were received or sent during a TLS handshake.  Such
   information can be useful for diagnostic purposes.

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

RFC 7685 3:
   The client MUST fill the padding extension completely with zero
   bytes, although the padding extension_data field may be empty.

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

RFC 8701 3.1:
   When sending a ClientHello, a client MAY behave as follows:

   *  A client MAY select one or more GREASE cipher suite values and
      advertise them in the "cipher_suites" field.

   *  A client MAY select one or more GREASE extension values and
      advertise them as extensions with varying length and contents.

   *  A client MAY select one or more GREASE named group values and
      advertise them in the "supported_groups" extension, if sent.  It
      MAY also send KeyShareEntry values for a subset of those selected
      in the "key_share" extension.  For each of these, the
      "key_exchange" field MAY be any value.

   *  A client MAY select one or more GREASE signature algorithm values
      and advertise them in the "signature_algorithms" or
      "signature_algorithms_cert" extensions, if sent.

   *  A client MAY select one or more GREASE version values and
      advertise them in the "supported_versions" extension, if sent.

   *  A client MAY select one or more GREASE PskKeyExchangeMode values
      and advertise them in the "psk_key_exchange_modes" extension, if
      sent.

   *  A client MAY select one or more GREASE ALPN identifiers and
      advertise them in the "application_layer_protocol_negotiation"
      extension, if sent.
-/
/-- §4.1.2, §4.2 and the extension sections: the first ClientHello a client
sends. -/
def ClientHelloOk (pol : ClientPolicy) (ch : ClientHello) : Prop :=
  -- §4.1.2 "the legacy_version field MUST be set to 0x0303"
  ch.legacyVersion = Version.tls12 ∧
  clientHelloG.syn ch ∧
  -- §4.1.2 legacy_session_id: the cached pre-TLS 1.3 session ID, or "a new
  -- 32-byte value" (compatibility mode), or "a zero-length vector".
  (ch.legacySessionId = [] ∨ ch.legacySessionId.length = 32 ∨
    pol.cachedSessionId = some ch.legacySessionId) ∧
  -- §4.1.2 "For every TLS 1.3 ClientHello, this vector MUST contain exactly
  -- one byte, set to zero"
  ch.legacyCompressionMethods = [0] ∧
  -- §9.3 every advertised parameter is supported; RFC 8701 §3.1 "A client
  -- MAY select one or more GREASE cipher suite values and advertise them
  -- in the "cipher_suites" field."
  (∀ s ∈ ch.cipherSuites, s ∈ pol.suites ∨ IsGrease s) ∧
  ch.extensions.isSome ∧
  -- §4.2 no duplicates; §4.2.11 "pre_shared_key" last
  NoDupExts ch.exts ∧
  (HasExt ch.exts ExtType.preSharedKey →
    ch.exts.getLast?.map (·.etype) = some ExtType.preSharedKey) ∧
  -- every extension sent is one the ClientHello may carry, with a valid
  -- body (§4.2 table and grammars), or quic_transport_parameters over QUIC,
  -- or RFC 8701 §3.1: "A client MAY select one or more GREASE extension
  -- values and advertise them as extensions with varying length and
  -- contents."
  (∀ e ∈ ch.exts, ExtSendOk pol.transport .ch e ∨ IsGrease e.etype) ∧
  -- RFC 9001 §8.2: quic_transport_parameters exactly when QUIC carries it
  (pol.transport = .quic ↔ HasExt ch.exts ExtType.quicTransportParameters) ∧
  -- §4.2.1 "Implementations of this specification MUST send this
  -- extension in the ClientHello containing all versions of TLS which they
  -- are prepared to negotiate (for this specification, that means
  -- minimally 0x0304"; a TLS 1.3-only client lists no older version (§9.3).
  -- §4.1.2 "TLS 1.3 ClientHellos are identified as having ... a
  -- supported_versions extension present with 0x0304 as the highest version
  -- indicated therein." (RFC 8446 §4.1.2) RFC 8701 §3.1 "A client MAY select
  -- one or more GREASE version values and advertise them in the
  -- "supported_versions" extension"; they are not versions, so "highest" is
  -- among the others.
  (∃ vs, ExtIs ch.exts ExtType.supportedVersions supportedVersionsCH vs ∧
    Version.tls13 ∈ vs ∧
    ∀ v ∈ vs, v = Version.tls13 ∨ IsGrease v) ∧
  -- §9.2: without "pre_shared_key", both "signature_algorithms" and
  -- "supported_groups"; "supported_groups" iff "key_share".
  (¬ HasExt ch.exts ExtType.preSharedKey →
    HasExt ch.exts ExtType.signatureAlgorithms ∧ HasExt ch.exts ExtType.supportedGroups) ∧
  (HasExt ch.exts ExtType.supportedGroups ↔ HasExt ch.exts ExtType.keyShare) ∧
  -- §4.2.3 "Clients which desire the server to authenticate itself via a
  -- certificate MUST send the "signature_algorithms" extension."
  (pol.wantsCertAuth = true → HasExt ch.exts ExtType.signatureAlgorithms) ∧
  -- §4.2.9 "A client MUST provide a "psk_key_exchange_modes" extension if
  -- it offers a "pre_shared_key" extension."
  (HasExt ch.exts ExtType.preSharedKey → HasExt ch.exts ExtType.pskKeyExchangeModes) ∧
  -- §4.2.10 a client sending early data "MUST supply both the
  -- "pre_shared_key" and "early_data" extensions".
  (HasExt ch.exts ExtType.earlyData → HasExt ch.exts ExtType.preSharedKey) ∧
  -- §4.2.2 "Clients MUST NOT use cookies in their initial ClientHello".
  ¬ HasExt ch.exts ExtType.cookie ∧
  -- §4.2.7 / §9.3 groups offered are supported; RFC 8701 §3.1 "A client
  -- MAY select one or more GREASE named group values and advertise them in
  -- the "supported_groups" extension".
  (∀ gs, ExtIs ch.exts ExtType.supportedGroups namedGroupListG gs →
    ∀ g ∈ gs, g ∈ pol.groups ∨ IsGrease g) ∧
  -- §4.2.8 shares: distinct groups, listed in "supported_groups", in the
  -- same order; values valid for their groups (§4.2.8.1, §4.2.8.2). RFC
  -- 8701 §3.1 lets a client send shares for GREASE groups it listed, whose
  -- "key_exchange" field "MAY be any value": `SentShareValid` holds of any
  -- value for them (`sentShareValid_grease`).
  (∀ ks, ExtIs ch.exts ExtType.keyShare keyShareCH ks →
    (ks.map (·.group)).Nodup ∧
    (∃ gs, ExtIs ch.exts ExtType.supportedGroups namedGroupListG gs ∧ SharesFollowGroups ks gs) ∧
    ∀ e ∈ ks, SentShareValid e.group e.keyExchange) ∧
  -- §4.2.3 signature schemes: supported (§9.3); "Clients offering these
  -- values [SHA-1] MUST list them as the lowest priority"; unallocated
  -- TLS 1.2 pairs "MUST NOT be offered". RFC 8701 §3.1 "A client MAY
  -- select one or more GREASE signature algorithm values and advertise
  -- them in the "signature_algorithms" or "signature_algorithms_cert"
  -- extensions, if sent."
  (∀ ss, ExtIs ch.exts ExtType.signatureAlgorithms signatureSchemeListG ss →
    (∀ s ∈ ss, (s ∈ pol.sigSchemes ∨ IsGrease s) ∧ ¬ Sig.IsUnallocatedLegacyPair s) ∧
    ∀ i j : Nat, i < j → ∀ s t : UInt16, ss[i]? = some s → ss[j]? = some t →
      Sig.IsLegacySha1 s → Sig.IsLegacySha1 t) ∧
  (∀ ss, ExtIs ch.exts ExtType.signatureAlgorithmsCert signatureSchemeListG ss →
    (∀ s ∈ ss, (s ∈ pol.impl.certSchemes ∨ IsGrease s) ∧ ¬ Sig.IsUnallocatedLegacyPair s) ∧
    ∀ i j : Nat, i < j → ∀ s t : UInt16, ss[i]? = some s → ss[j]? = some t →
      Sig.IsLegacySha1 s → Sig.IsLegacySha1 t) ∧
  -- §4.2.11: binders "one for each value in the identities list"; each
  -- binder is an HMAC output of the PSK's hash (§4.2.11.2: computed "in the
  -- same way as the Finished message"); ticket ages per §4.2.11.1:
  -- "Clients MUST NOT attempt to use tickets which have ages greater than
  -- the "ticket_lifetime" value", and §4.6.1 "Clients MUST NOT cache
  -- tickets for longer than 7 days".
  (∀ o, OfferedPsksOf ch o → PskOfferOk pol.psks o ∧ ClientPskOriginsOk pol ch o) ∧
  (HasExt ch.exts ExtType.earlyData →
    ∃ identity suite alpn limit, ClientEarlyDataOk pol ch identity suite alpn limit) ∧
  -- §4.2.11.2 each binder's value: over Transcript-Hash(Truncate(ClientHello1)).
  (∀ o, OfferedPsksOf ch o → BindersOk pol.fns pol.binderKey pol.psks none ch o) ∧
  -- RFC 6066 §3: one name per type; host names without a trailing dot and
  -- not IP literals.
  (∀ ns, ExtIs ch.exts ExtType.serverName serverNameListG ns →
    (ns.map (·.nameType)).Nodup ∧
    ∀ n ∈ ns, n.nameType = hostNameType →
      DnsHostName n.name) ∧
  -- RFC 7685 §3 padding is zeros.
  (∀ e ∈ ch.exts, e.etype = ExtType.padding → PaddingBody e.data)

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

RFC 8446 4.1.4:
   Otherwise, the client MUST process all extensions in the
   HelloRetryRequest and send a second updated ClientHello.  The
   HelloRetryRequest extensions defined in this specification are:

   -  supported_versions (see Section 4.2.1)

   -  cookie (see Section 4.2.2)

   -  key_share (see Section 4.2.8)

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
   The "pre_shared_key" extension MUST be the last extension in the
   ClientHello (this facilitates implementation as described below).
   Servers MUST check that it is the last extension and otherwise fail
   the handshake with an "illegal_parameter" alert.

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

   The full ClientHello1/ClientHello2 is included in all other handshake
   hash computations.  Note that in the first flight,
   Truncate(ClientHello1) is hashed directly, but in the second flight,
   ClientHello1 is hashed and then reinjected as a "message_hash"
   message, as described in Section 4.4.1.

RFC 8446 9.2:
   A client is considered to be attempting to negotiate using this
   specification if the ClientHello contains a "supported_versions"
   extension with 0x0304 contained in its body.  Such a ClientHello
   message MUST meet the following requirements:

   -  If not containing a "pre_shared_key" extension, it MUST contain
      both a "signature_algorithms" extension and a "supported_groups"
      extension.

   -  If containing a "supported_groups" extension, it MUST also contain
      a "key_share" extension, and vice versa.  An empty
      KeyShare.client_shares vector is permitted.

   Servers receiving a ClientHello which does not conform to these
   requirements MUST abort the handshake with a "missing_extension"
   alert.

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

RFC 8701 3.1:
   When sending a ClientHello, a client MAY behave as follows:

   *  A client MAY select one or more GREASE cipher suite values and
      advertise them in the "cipher_suites" field.

   *  A client MAY select one or more GREASE extension values and
      advertise them as extensions with varying length and contents.

   *  A client MAY select one or more GREASE named group values and
      advertise them in the "supported_groups" extension, if sent.  It
      MAY also send KeyShareEntry values for a subset of those selected
      in the "key_share" extension.  For each of these, the
      "key_exchange" field MAY be any value.

   *  A client MAY select one or more GREASE signature algorithm values
      and advertise them in the "signature_algorithms" or
      "signature_algorithms_cert" extensions, if sent.

   *  A client MAY select one or more GREASE version values and
      advertise them in the "supported_versions" extension, if sent.

   *  A client MAY select one or more GREASE PskKeyExchangeMode values
      and advertise them in the "psk_key_exchange_modes" extension, if
      sent.

   *  A client MAY select one or more GREASE ALPN identifiers and
      advertise them in the "application_layer_protocol_negotiation"
      extension, if sent.
-/
/-- §4.1.2: the second ClientHello after a HelloRetryRequest, from a client
with policy `pol` (the one its first ClientHello `ch1` was built from).
`ages k` is the age in milliseconds of ticket `k` when the second hello is
sent. The client may remove exactly the PSKs whose hash is not the hash of
the HelloRetryRequest's cipher suite ("(optionally) removing any PSKs which
are incompatible with the server's indicated cipher suite"); each kept PSK
follows the same rules as in the first ClientHello, with its age and binder
recomputed. -/
def SecondClientHelloOk (pol : ClientPolicy) (ages : Nat → Nat)
    (ch1 : ClientHello) (hrr : ServerHello) (ch2 : ClientHello) : Prop :=
  let droppable : Nat → PskIdentity → Prop := fun k _ =>
    ∃ p, pol.psks[k]? = some p ∧ suiteHash hrr.cipherSuite ≠ some p.1
  ClientHelloOk pol ch1 ∧ hrr.IsRetry ∧
  clientHelloG.syn ch2 ∧ RetryHelloOk droppable ch1 hrr ch2 ∧
  -- §4.1.4: the retry must actually change the ClientHello, including
  -- the mandatory early-data removal or recomputed PSK values. §4.1.2
  -- counts "recomputing the "obfuscated_ticket_age" and binder values" as
  -- the change to "pre_shared_key", and the clause below fixes the new
  -- binders over Transcript-Hash(ClientHello1, HelloRetryRequest, ...); an
  -- external PSK keeps age 0, and the binder contract does not make the new
  -- value differ from the old, so the encoding may repeat in that case.
  (clientHelloG.enc ch2 ≠ clientHelloG.enc ch1 ∨ HasExt ch2.exts ExtType.preSharedKey) ∧
  -- §4.1.2, §4.2.11: the kept PSKs, with recomputed ages and binders of
  -- their hash's length; the age and lifetime limits as for any ticket.
  (∀ o1 o2, OfferedPsksOf ch1 o1 → OfferedPsksOf ch2 o2 →
    ∃ keep, PsksKept droppable o1 keep o2.identities ∧
      PskOfferOk (keptPsks pol.psks ages keep) o2 ∧
      -- §4.2.11.2 the recomputed binders, over Transcript-Hash(ClientHello1,
      -- HelloRetryRequest, Truncate(ClientHello2)).
      BindersOk pol.fns
        (fun j => pol.binderKey ((keptIndices pol.psks.length keep).getD j 0))
        (keptPsks pol.psks ages keep) (some (clientHelloMsg ch1, serverHelloMsg hrr)) ch2 o2) ∧
  -- time runs forward between the two hellos
  (∀ k p (ageMs : Nat) (add life : UInt32), pol.psks[k]? = some p →
    p.2 = some (ageMs, add, life) → ageMs ≤ ages k) ∧
  -- §9.2 holds of this ClientHello too: "If not containing a
  -- "pre_shared_key" extension, it MUST contain both a
  -- "signature_algorithms" extension and a "supported_groups" extension."
  (¬ HasExt ch2.exts ExtType.preSharedKey →
    HasExt ch2.exts ExtType.signatureAlgorithms ∧ HasExt ch2.exts ExtType.supportedGroups) ∧
  NoDupExts ch2.exts ∧
  (HasExt ch2.exts ExtType.preSharedKey →
    ch2.exts.getLast?.map (·.etype) = some ExtType.preSharedKey) ∧
  (∀ e ∈ ch2.exts, ExtSendOk pol.transport .ch e ∨ IsGrease e.etype) ∧
  (pol.transport = .quic ↔ HasExt ch2.exts ExtType.quicTransportParameters) ∧
  -- the new share is valid for its group (§4.2.8.1, §4.2.8.2)
  (∀ ks, ExtIs ch2.exts ExtType.keyShare keyShareCH ks → ∀ e ∈ ks, SentShareValid e.group e.keyExchange)

/- RFC text (verbatim):
RFC 8446 8.2:
   In order to implement this, when a ClientHello is received, the
   server first verifies the PSK binder as described in Section 4.2.11.
   It then computes the expected_arrival_time as described in the next
   section and rejects 0-RTT if it is outside the recording window,
   falling back to the 1-RTT handshake.

RFC 8446 8.2:
   The server MUST derive the storage key only from validated sections
   of the ClientHello.  If the ClientHello contains multiple PSK
   identities, then an attacker can create multiple ClientHellos with
   different binder values for the less-preferred identity on the
   assumption that the server will not verify it (as recommended by
   Section 4.2.11).  I.e., if the client sends PSKs A and B but the
   server prefers A, then the attacker can change the binder for B
   without affecting the binder for A.  If the binder for B is part of
   the storage key, then this ClientHello will not appear as a
   duplicate, which will cause the ClientHello to be accepted, and may
   cause side effects such as replay cache pollution, although any 0-RTT
   data will not be decryptable because it will use different keys.  If
   the validated binder or the ClientHello.random is used as the storage
   key, then this attack is not possible.

RFC 8446 4.2.10:
   In order to accept early data, the server MUST have accepted a PSK
   cipher suite and selected the first key offered in the client's
   "pre_shared_key" extension.  In addition, it MUST verify that the
   following values are the same as those associated with the
   selected PSK:

   -  The TLS version number

   -  The selected cipher suite

   -  The selected ALPN [RFC7301] protocol, if any

   These requirements are a superset of those needed to perform a 1-RTT
   handshake using the PSK in question.  For externally established
   PSKs, the associated values are those provisioned along with the key.
   For PSKs established via a NewSessionTicket message, the associated
   values are those negotiated in the connection during which the ticket
   was established.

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

   The PskBinderEntry is computed in the same way as the Finished
   message (Section 4.4.4) but with the BaseKey being the binder_key
   derived via the key schedule from the corresponding PSK which is
   being offered (see Section 7.1).
-/
/-- §8.2: two ClientHellos agree on their validated sections. When a
server decides on 0-RTT it has verified one binder, that of the first
identity (§4.2.10: to accept early data it "MUST have ... selected the
first key offered in the client's "pre_shared_key" extension"; §8.2: "the
server first verifies the PSK binder as described in Section 4.2.11"). That
binder covers the ClientHello up to the binders list (§4.2.11.2,
`truncateClientHello`), so the validated sections are the truncated
ClientHello and the first binder. The other binders are not validated: "if
the client sends PSKs A and B but the server prefers A, then the attacker
can change the binder for B without affecting the binder for A." -/
def ZeroRttValidatedEq (ch ch' : ClientHello) : Prop :=
  ∃ o o', OfferedPsksOf ch o ∧ OfferedPsksOf ch' o' ∧
    truncateClientHello (handshakeG.enc (clientHelloMsg ch)) o.binders =
      truncateClientHello (handshakeG.enc (clientHelloMsg ch')) o'.binders ∧
    o.binders.head? = o'.binders.head?

end Tls
end
