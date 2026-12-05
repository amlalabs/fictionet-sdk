import Tls.Spec.ServerHelloRetry
import Tls.Spec.ServerPolicy

section
namespace Tls

/- RFC text (verbatim):
RFC 8446 4.1.1:
   If the server does not select a PSK, then the first three of these
   options are entirely orthogonal: the server independently selects a
   cipher suite, an (EC)DHE group and key share for key establishment,
   and a signature algorithm/certificate pair to authenticate itself to
   the client.  If there is no overlap between the received
   "supported_groups" and the groups supported by the server, then the
   server MUST abort the handshake with a "handshake_failure" or an
   "insufficient_security" alert.

RFC 8446 4.1.1:
   If the server selects a PSK, then it MUST also select a key
   establishment mode from the set indicated by the client's
   "psk_key_exchange_modes" extension (at present, PSK alone or with
   (EC)DHE).  Note that if the PSK can be used without (EC)DHE, then
   non-overlap in the "supported_groups" parameters need not be fatal,
   as it is in the non-PSK case discussed in the previous paragraph.

RFC 8446 4.1.1:
   If the server successfully selects parameters and does not require a
   HelloRetryRequest, it indicates the selected parameters in the
   ServerHello as follows:

   -  If PSK is being used, then the server will send a "pre_shared_key"
      extension indicating the selected key.

   -  When (EC)DHE is in use, the server will also provide a "key_share"
      extension.  If PSK is not being used, then (EC)DHE and
      certificate-based authentication are always used.

   -  When authenticating via a certificate, the server will send the
      Certificate (Section 4.4.2) and CertificateVerify (Section 4.4.3)
      messages.  In TLS 1.3 as defined by this document, either a PSK or
      a certificate is always used, but not both.  Future documents may
      define how to use them together.

RFC 8446 4.2.9:
   psk_ke:  PSK-only key establishment.  In this mode, the server
      MUST NOT supply a "key_share" value.

   psk_dhe_ke:  PSK with (EC)DHE key establishment.  In this mode, the
      client and server MUST supply "key_share" values as described in
      Section 4.2.8.
-/
/-- The key exchange a server picked. -/
inductive KeyChoice where
  /- RFC text (verbatim):
  RFC 8446 4.1.1:
     If the server does not select a PSK, then the first three of these
     options are entirely orthogonal: the server independently selects a
     cipher suite, an (EC)DHE group and key share for key establishment,
     and a signature algorithm/certificate pair to authenticate itself to
     the client.  If there is no overlap between the received
     "supported_groups" and the groups supported by the server, then the
     server MUST abort the handshake with a "handshake_failure" or an
     "insufficient_security" alert.

  RFC 8446 4.1.1:
     If the server successfully selects parameters and does not require a
     HelloRetryRequest, it indicates the selected parameters in the
     ServerHello as follows:

     -  If PSK is being used, then the server will send a "pre_shared_key"
        extension indicating the selected key.

     -  When (EC)DHE is in use, the server will also provide a "key_share"
        extension.  If PSK is not being used, then (EC)DHE and
        certificate-based authentication are always used.

     -  When authenticating via a certificate, the server will send the
        Certificate (Section 4.4.2) and CertificateVerify (Section 4.4.3)
        messages.  In TLS 1.3 as defined by this document, either a PSK or
        a certificate is always used, but not both.  Future documents may
        define how to use them together.
  -/
  /-- (EC)DHE with certificate authentication. -/
  | dhe (group : UInt16)
  /- RFC text (verbatim):
  RFC 8446 4.2.9:
     psk_ke:  PSK-only key establishment.  In this mode, the server
        MUST NOT supply a "key_share" value.

     psk_dhe_ke:  PSK with (EC)DHE key establishment.  In this mode, the
        client and server MUST supply "key_share" values as described in
        Section 4.2.8.
  -/
  /-- PSK-only (psk_ke). -/
  | psk (index : Nat)
  /- RFC text (verbatim):
  RFC 8446 4.2.9:
     psk_ke:  PSK-only key establishment.  In this mode, the server
        MUST NOT supply a "key_share" value.

     psk_dhe_ke:  PSK with (EC)DHE key establishment.  In this mode, the
        client and server MUST supply "key_share" values as described in
        Section 4.2.8.
  -/
  /-- PSK with (EC)DHE (psk_dhe_ke). -/
  | pskDhe (index : Nat) (group : UInt16)

/- RFC text (verbatim):
RFC 8446 4.1.1:
   If the server does not select a PSK, then the first three of these
   options are entirely orthogonal: the server independently selects a
   cipher suite, an (EC)DHE group and key share for key establishment,
   and a signature algorithm/certificate pair to authenticate itself to
   the client.  If there is no overlap between the received
   "supported_groups" and the groups supported by the server, then the
   server MUST abort the handshake with a "handshake_failure" or an
   "insufficient_security" alert.

RFC 8446 4.1.1:
   If the server selects a PSK, then it MUST also select a key
   establishment mode from the set indicated by the client's
   "psk_key_exchange_modes" extension (at present, PSK alone or with
   (EC)DHE).  Note that if the PSK can be used without (EC)DHE, then
   non-overlap in the "supported_groups" parameters need not be fatal,
   as it is in the non-PSK case discussed in the previous paragraph.

RFC 8446 4.1.1:
   If the server selects an (EC)DHE group and the client did not offer a
   compatible "key_share" extension in the initial ClientHello, the
   server MUST respond with a HelloRetryRequest (Section 4.1.4) message.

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

RFC 8446 4.2.11:
   Each PSK is associated with a single Hash algorithm.  For PSKs
   established via the ticket mechanism (Section 4.6.1), this is the KDF
   Hash algorithm on the connection where the ticket was established.
   For externally established PSKs, the Hash algorithm MUST be set when

   the PSK is established or default to SHA-256 if no such algorithm is
   defined.  The server MUST ensure that it selects a compatible PSK
   (if any) and cipher suite.

RFC 8446 4.2.11:
   Prior to accepting PSK key establishment, the server MUST validate
   the corresponding binder value (see Section 4.2.11.2 below).  If this
   value is not present or does not validate, the server MUST abort the
   handshake.  Servers SHOULD NOT attempt to validate multiple binders;
   rather, they SHOULD select a single PSK and validate solely the
   binder that corresponds to that PSK.  See Section 8.2 and
   Appendix E.6 for the security rationale for this requirement.  In
   order to accept PSK key establishment, the server sends a
   "pre_shared_key" extension indicating the selected identity.

RFC 8701 3.2:
   When processing a ClientHello, servers MUST NOT treat GREASE values
   differently from any unknown value.  Servers MUST NOT negotiate any
   GREASE value when offered in a ClientHello.  Servers MUST correctly
   ignore unknown values in a ClientHello and attempt to negotiate with
   one of the remaining parameters.  (There may not be any known
   parameters remaining, in which case parameter negotiation will fail.)
-/
/-- §4.1.1, §4.2.8, §4.2.9, §4.2.11: the key exchange choices a server may
make for a ClientHello, as a relation. -/
def KeyChoiceOk (pol : ServerPolicy) (ch : ClientHello) (suite : UInt16) : KeyChoice → Prop
  | .dhe g =>
    -- §4.1.1 the group is mutually supported; RFC 8701 §3.2 "Servers MUST
    -- NOT negotiate any GREASE value when offered in a ClientHello."
    InClientGroups ch g ∧ g ∈ pol.groups ∧ ¬ IsGrease g
  | .psk i =>
    -- §4.2.11 "The server MUST ensure that it selects a compatible PSK (if
    -- any) and cipher suite"; "Prior to accepting PSK key establishment,
    -- the server MUST validate the corresponding binder value"; §4.2.9
    -- "Servers MUST NOT select a key exchange mode that is not listed by
    -- the client."
    (∃ o, OfferedPsksOf ch o ∧ i < o.identities.length) ∧
    pol.pskHash i = suiteHash suite ∧ pol.pskHash i ≠ none ∧ pol.binderValid ch i ∧
    OffersPskMode ch PskMode.pskKe
  | .pskDhe i g =>
    (∃ o, OfferedPsksOf ch o ∧ i < o.identities.length) ∧
    pol.pskHash i = suiteHash suite ∧ pol.pskHash i ≠ none ∧ pol.binderValid ch i ∧
    OffersPskMode ch PskMode.pskDheKe ∧ InClientGroups ch g ∧ g ∈ pol.groups ∧ ¬ IsGrease g

/- No RFC rule: an accessor: the group of a key choice -/
/-- The group of a choice, if (EC)DHE is used. -/
def KeyChoice.group? : KeyChoice → Option UInt16
  | .dhe g => some g
  | .psk _ => none
  | .pskDhe _ g => some g

/- No RFC rule: an accessor: the PSK index of a key choice -/
/-- The PSK index of a choice, if a PSK is used. -/
def KeyChoice.psk? : KeyChoice → Option Nat
  | .dhe _ => none
  | .psk i => some i
  | .pskDhe i _ => some i

/- RFC text (verbatim):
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
-/
/-- §4.2.8.1, §4.2.8.2: every share the client sent for group `g` is a
valid public value of `g` ("Peers MUST validate each other's public
key"). -/
def ClientShareValid (ch : ClientHello) (g : UInt16) : Prop :=
  ∀ ks, ExtIs ch.exts ExtType.keyShare keyShareCH ks →
    ∀ e ∈ ks, e.group = g → ShareValid g e.keyExchange

/- RFC text (verbatim):
RFC 8446 4.1.3:
   legacy_version:  In previous versions of TLS, this field was used for
      version negotiation and represented the selected version number
      for the connection.  Unfortunately, some middleboxes fail when
      presented with new values.  In TLS 1.3, the TLS server indicates
      its version using the "supported_versions" extension
      (Section 4.2.1), and the legacy_version field MUST be set to
      0x0303, which is the version number for TLS 1.2.  (See Appendix D
      for details about backward compatibility.)

RFC 8446 4.1.3:
   legacy_session_id_echo:  The contents of the client's
      legacy_session_id field.  Note that this field is echoed even if
      the client's value corresponded to a cached pre-TLS 1.3 session
      which the server has chosen not to resume.  A client which
      receives a legacy_session_id_echo field that does not match what
      it sent in the ClientHello MUST abort the handshake with an
      "illegal_parameter" alert.

RFC 8446 4.1.3:
   cipher_suite:  The single cipher suite selected by the server from
      the list in ClientHello.cipher_suites.  A client which receives a
      cipher suite that was not offered MUST abort the handshake with an
      "illegal_parameter" alert.

RFC 8446 4.1.3:
   legacy_compression_method:  A single byte which MUST have the
      value 0.

RFC 8446 4.1.3:
   extensions:  A list of extensions.  The ServerHello MUST only include
      extensions which are required to establish the cryptographic
      context and negotiate the protocol version.  All TLS 1.3
      ServerHello messages MUST contain the "supported_versions"
      extension.  Current ServerHello messages additionally contain
      either the "pre_shared_key" extension or the "key_share"
      extension, or both (when using a PSK with (EC)DHE key
      establishment).  Other extensions (see Section 4.2) are sent
      separately in the EncryptedExtensions message.

RFC 8446 4.2:
   Implementations MUST NOT send extension responses if the remote
   endpoint did not send the corresponding extension requests, with the
   exception of the "cookie" extension in the HelloRetryRequest.  Upon
   receiving such an extension, an endpoint MUST abort the handshake
   with an "unsupported_extension" alert.

RFC 8446 4.2:
   The table below indicates the messages where a given extension may
   appear, using the following notation: CH (ClientHello),
   SH (ServerHello), EE (EncryptedExtensions), CT (Certificate),
   CR (CertificateRequest), NST (NewSessionTicket), and
   HRR (HelloRetryRequest).  If an implementation receives an extension
   which it recognizes and which is not specified for the message in
   which it appears, it MUST abort the handshake with an
   "illegal_parameter" alert.

RFC 8446 4.2.1:
   A server which negotiates a version of TLS prior to TLS 1.3 MUST set
   ServerHello.version and MUST NOT send the "supported_versions"
   extension.  A server which negotiates TLS 1.3 MUST respond by sending
   a "supported_versions" extension containing the selected version
   value (0x0304).  It MUST set the ServerHello.legacy_version field to
   0x0303 (TLS 1.2).  Clients MUST check for this extension prior to
   processing the rest of the ServerHello (although they will have to

   parse the ServerHello in order to read the extension).  If this
   extension is present, clients MUST ignore the
   ServerHello.legacy_version value and MUST use only the
   "supported_versions" extension to determine the selected version.  If
   the "supported_versions" extension in the ServerHello contains a
   version not offered by the client or contains a version prior to
   TLS 1.3, the client MUST abort the handshake with an
   "illegal_parameter" alert.

RFC 8446 4.2.8:
   If using (EC)DHE key establishment, servers offer exactly one
   KeyShareEntry in the ServerHello.  This value MUST be in the same
   group as the KeyShareEntry value offered by the client that the
   server has selected for the negotiated key exchange.  Servers
   MUST NOT send a KeyShareEntry for any group not indicated in the
   client's "supported_groups" extension and MUST NOT send a
   KeyShareEntry when using the "psk_ke" PskKeyExchangeMode.  If using
   (EC)DHE key establishment and a HelloRetryRequest containing a
   "key_share" extension was received by the client, the client MUST
   verify that the selected NamedGroup in the ServerHello is the same as
   that in the HelloRetryRequest.  If this check fails, the client MUST
   abort the handshake with an "illegal_parameter" alert.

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
   psk_ke:  PSK-only key establishment.  In this mode, the server
      MUST NOT supply a "key_share" value.

   psk_dhe_ke:  PSK with (EC)DHE key establishment.  In this mode, the
      client and server MUST supply "key_share" values as described in
      Section 4.2.8.

RFC 8446 4.2.11:
   Prior to accepting PSK key establishment, the server MUST validate
   the corresponding binder value (see Section 4.2.11.2 below).  If this
   value is not present or does not validate, the server MUST abort the
   handshake.  Servers SHOULD NOT attempt to validate multiple binders;
   rather, they SHOULD select a single PSK and validate solely the
   binder that corresponds to that PSK.  See Section 8.2 and
   Appendix E.6 for the security rationale for this requirement.  In
   order to accept PSK key establishment, the server sends a
   "pre_shared_key" extension indicating the selected identity.

RFC 8446 4.1.4:
   A client which receives a cipher suite that was not offered MUST
   abort the handshake.  Servers MUST ensure that they negotiate the
   same cipher suite when receiving a conformant updated ClientHello (if
   the server selects the cipher suite as the first step in the
   negotiation, then this will happen automatically).  Upon receiving
   the ServerHello, clients MUST check that the cipher suite supplied in
   the ServerHello is the same as that in the HelloRetryRequest and
   otherwise abort the handshake with an "illegal_parameter" alert.

RFC 8446 4.1.4:
   The value of selected_version in the HelloRetryRequest
   "supported_versions" extension MUST be retained in the ServerHello,
   and a client MUST abort the handshake with an "illegal_parameter"
   alert if the value changes.
-/
/-- §4.1.3, §4.2.1, §4.2.8, §4.2.11: the ServerHello a server sends for a
choice. `retry` is the HelloRetryRequest it sent earlier, if any. -/
def ServerHelloOk (ch : ClientHello) (retry : Option ServerHello) (suite : UInt16)
    (k : KeyChoice) (sh : ServerHello) : Prop :=
  serverHelloG.syn sh ∧
  -- §4.1.3 "the legacy_version field MUST be set to 0x0303"
  sh.legacyVersion = Version.tls12 ∧
  ¬ sh.IsRetry ∧
  -- §4.1.3 legacy_session_id_echo: "The contents of the client's
  -- legacy_session_id field."
  sh.legacySessionIdEcho = ch.legacySessionId ∧
  -- §4.1.3 "The single cipher suite selected by the server from the list in
  -- ClientHello.cipher_suites", a TLS 1.3 suite (Appendix B.4).
  sh.cipherSuite = suite ∧ suite ∈ ch.cipherSuites ∧ suiteHash suite ≠ none ∧
  -- §4.1.3 "legacy_compression_method: A single byte which MUST have the
  -- value 0."
  sh.legacyCompressionMethod = 0 ∧
  sh.extensions.isSome ∧ NoDupExts sh.exts ∧
  -- §4.1.3 "The ServerHello MUST only include extensions which are required
  -- to establish the cryptographic context and negotiate the protocol
  -- version": "supported_versions", "key_share", "pre_shared_key" (the SH
  -- column of the §4.2 table); §4.2 only extensions the client sent.
  (∀ e ∈ sh.exts,
    (e.etype = ExtType.supportedVersions ∨ e.etype = ExtType.keyShare ∨
      e.etype = ExtType.preSharedKey) ∧
    e.etype ∈ extTypes ch.exts ∧ ExtBodyValid .sh e.etype e.data) ∧
  -- §4.2.1 "A server which negotiates TLS 1.3 MUST respond by sending a
  -- "supported_versions" extension containing the selected version value
  -- (0x0304)."
  SelectedVersion sh Version.tls13 ∧
  -- §4.2.8 "servers offer exactly one KeyShareEntry in the ServerHello.
  -- This value MUST be in the same group as the KeyShareEntry value offered
  -- by the client that the server has selected"; "MUST NOT send a
  -- KeyShareEntry for any group not indicated in the client's
  -- "supported_groups" extension and MUST NOT send a KeyShareEntry when
  -- using the "psk_ke" PskKeyExchangeMode".
  -- §4.2.8.1, §4.2.8.2 "Peers MUST validate each other's public key": the
  -- client's share the server uses is valid, as is the server's own.
  (match k.group? with
   | some g => ∃ e, ExtIs sh.exts ExtType.keyShare keyShareSH e ∧ e.group = g ∧
       InClientShares ch g ∧ InClientGroups ch g ∧ ClientShareValid ch g ∧
       SentShareValid g e.keyExchange
   | none => ¬ HasExt sh.exts ExtType.keyShare) ∧
  -- §4.2.11 "In order to accept PSK key establishment, the server sends a
  -- "pre_shared_key" extension indicating the selected identity."
  (match k.psk? with
   | some i => ExtIs sh.exts ExtType.preSharedKey preSharedKeySH (UInt16.ofNat i) ∧ i < 2 ^ 16
   | none => ¬ HasExt sh.exts ExtType.preSharedKey) ∧
  -- §4.1.4 "Servers MUST ensure that they negotiate the same cipher suite
  -- when receiving a conformant updated ClientHello"; selected_version
  -- "MUST be retained"; §4.2.8 the group is the one the HelloRetryRequest
  -- selected.
  (∀ hrr, retry = some hrr →
    sh.cipherSuite = hrr.cipherSuite ∧
    (∀ g selected, ExtIs hrr.exts ExtType.keyShare keyShareHRR g →
      k.group? = some selected → selected = g))

/- RFC text (verbatim):
RFC 8446 4.1.3:
   For reasons of backward compatibility with middleboxes (see
   Appendix D.4), the HelloRetryRequest message uses the same structure
   as the ServerHello, but with Random set to the special value of the
   SHA-256 of "HelloRetryRequest":

     CF 21 AD 74 E5 9A 61 11 BE 1D 8C 02 1E 65 B8 91
     C2 A2 11 16 7A BB 8C 5E 07 9E 09 E2 C8 A8 33 9C

RFC 8446 4.1.4:
   The server's extensions MUST contain "supported_versions".
   Additionally, it SHOULD contain the minimal set of extensions
   necessary for the client to generate a correct ClientHello pair.  As
   with the ServerHello, a HelloRetryRequest MUST NOT contain any
   extensions that were not first offered by the client in its
   ClientHello, with the exception of optionally the "cookie" (see
   Section 4.2.2) extension.

RFC 8446 4.1.4:
   Upon receipt of a HelloRetryRequest, the client MUST check the
   legacy_version, legacy_session_id_echo, cipher_suite, and
   legacy_compression_method as specified in Section 4.1.3 and then
   process the extensions, starting with determining the version using
   "supported_versions".  Clients MUST abort the handshake with an
   "illegal_parameter" alert if the HelloRetryRequest would not result
   in any change in the ClientHello.  If a client receives a second
   HelloRetryRequest in the same connection (i.e., where the ClientHello
   was itself in response to a HelloRetryRequest), it MUST abort the
   handshake with an "unexpected_message" alert.

RFC 8446 4.1.4:
   Otherwise, the client MUST process all extensions in the
   HelloRetryRequest and send a second updated ClientHello.  The
   HelloRetryRequest extensions defined in this specification are:

   -  supported_versions (see Section 4.2.1)

   -  cookie (see Section 4.2.2)

   -  key_share (see Section 4.2.8)

RFC 8446 4.1.4:
   A client which receives a cipher suite that was not offered MUST
   abort the handshake.  Servers MUST ensure that they negotiate the
   same cipher suite when receiving a conformant updated ClientHello (if
   the server selects the cipher suite as the first step in the
   negotiation, then this will happen automatically).  Upon receiving
   the ServerHello, clients MUST check that the cipher suite supplied in
   the ServerHello is the same as that in the HelloRetryRequest and
   otherwise abort the handshake with an "illegal_parameter" alert.

RFC 8446 4.2:
   Implementations MUST NOT send extension responses if the remote
   endpoint did not send the corresponding extension requests, with the
   exception of the "cookie" extension in the HelloRetryRequest.  Upon
   receiving such an extension, an endpoint MUST abort the handshake
   with an "unsupported_extension" alert.

RFC 8446 4.2.2:
   When sending a HelloRetryRequest, the server MAY provide a "cookie"
   extension to the client (this is an exception to the usual rule that
   the only extensions that may be sent are those that appear in the
   ClientHello).  When sending the new ClientHello, the client MUST copy
   the contents of the extension received in the HelloRetryRequest into
   a "cookie" extension in the new ClientHello.  Clients MUST NOT use
   cookies in their initial ClientHello in subsequent connections.

RFC 8446 4.2.8:
   selected_group:  The mutually supported group the server intends to
      negotiate and is requesting a retried ClientHello/KeyShare for.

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

RFC 8446 4.1.1:
   If the server selects an (EC)DHE group and the client did not offer a
   compatible "key_share" extension in the initial ClientHello, the
   server MUST respond with a HelloRetryRequest (Section 4.1.4) message.

RFC 8701 3.2:
   When processing a ClientHello, servers MUST NOT treat GREASE values
   differently from any unknown value.  Servers MUST NOT negotiate any
   GREASE value when offered in a ClientHello.  Servers MUST correctly
   ignore unknown values in a ClientHello and attempt to negotiate with
   one of the remaining parameters.  (There may not be any known
   parameters remaining, in which case parameter negotiation will fail.)
-/
/-- §4.1.4: a HelloRetryRequest. -/
def HelloRetryRequestOk (pol : ServerPolicy) (ch : ClientHello) (hrr : ServerHello) : Prop :=
  serverHelloG.syn hrr ∧
  hrr.legacyVersion = Version.tls12 ∧
  -- §4.1.3 "with Random set to the special value"
  hrr.random = helloRetryRequestRandom ∧
  hrr.legacySessionIdEcho = ch.legacySessionId ∧
  hrr.cipherSuite ∈ ch.cipherSuites ∧ suiteHash hrr.cipherSuite ≠ none ∧
  hrr.cipherSuite ∈ pol.suites ∧
  hrr.legacyCompressionMethod = 0 ∧
  hrr.extensions.isSome ∧ NoDupExts hrr.exts ∧
  -- §4.1.4 "The server's extensions MUST contain "supported_versions"";
  -- the HelloRetryRequest extensions defined: "supported_versions",
  -- "cookie", "key_share" (the HRR column of §4.2); "MUST NOT contain any
  -- extensions that were not first offered by the client in its
  -- ClientHello, with the exception of optionally the "cookie"".
  SelectedVersion hrr Version.tls13 ∧
  (∀ e ∈ hrr.exts,
    (e.etype = ExtType.supportedVersions ∨ e.etype = ExtType.cookie ∨
      e.etype = ExtType.keyShare) ∧
    (e.etype ∈ extTypes ch.exts ∨ e.etype = ExtType.cookie) ∧
    ExtBodyValid .hrr e.etype e.data) ∧
  -- the HelloRetryRequest changes the ClientHello (§4.1.4 "would not
  -- result in any change"); a cookie the ClientHello already carried is
  -- no change, and a server can receive one in a first ClientHello (§4.2.2)
  (HasExt hrr.exts ExtType.keyShare ∨
    (∃ e ∈ hrr.exts, e.etype = ExtType.cookie ∧ e ∉ ch.exts) ∨
    HasExt ch.exts ExtType.earlyData ∨ HasExt ch.exts ExtType.preSharedKey) ∧
  -- §4.2.8 selected_group: "The mutually supported group the server intends
  -- to negotiate" (RFC 8446 §4.2.8), not one the client already sent a share
  -- for; §4.1.1: a server that selects an (EC)DHE group for which the client
  -- offered no compatible key_share in the initial ClientHello responds with
  -- a HelloRetryRequest (RFC text below); RFC 8701 §3.2 "Servers MUST NOT
  -- negotiate any GREASE value when offered in a ClientHello."
  (∀ g, ExtIs hrr.exts ExtType.keyShare keyShareHRR g →
    InClientGroups ch g ∧ g ∈ pol.groups ∧ ¬ InClientShares ch g ∧ ¬ IsGrease g)

/- RFC text (verbatim):
RFC 8446 4.1.1:
   If the server selects an (EC)DHE group and the client did not offer a
   compatible "key_share" extension in the initial ClientHello, the
   server MUST respond with a HelloRetryRequest (Section 4.1.4) message.
-/
/-- §4.1.1, §4.1.4, §4.2.8: whether a server must, may or must not answer
with a HelloRetryRequest naming group `g`: it must when it selected an
(EC)DHE group the client sent no share for. -/
def MustRetryFor (ch : ClientHello) (k : KeyChoice) : Prop :=
  ∃ g, k.group? = some g ∧ ¬ InClientShares ch g

end Tls
end
