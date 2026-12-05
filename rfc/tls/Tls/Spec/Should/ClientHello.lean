import Tls.Spec.ClientPolicy
import Tls.Spec.Should.Inputs

section
namespace Tls

/-! ## ClientHello -/

/- RFC text (verbatim):
RFC 8446 2.2:
   As the server is authenticating via a PSK, it does not send a
   Certificate or a CertificateVerify message.  When a client offers
   resumption via a PSK, it SHOULD also supply a "key_share" extension
   to the server to allow the server to decline resumption and fall back
   to a full handshake, if needed.  The server responds with a
   "pre_shared_key" extension to negotiate the use of PSK key
   establishment and can (as shown here) respond with a "key_share"
   extension to do (EC)DHE key establishment, thus providing forward
   secrecy.
-/
/-- §2.2: a ClientHello offering resumption (a ticket PSK) has "key_share". -/
def ResumptionKeyShareShould (pol : ClientPolicy) (ch : ClientHello) : Prop :=
  ∀ o, OfferedPsksOf ch o →
    (∃ (i : Nat), ∃ t age suite alpn cert, pol.pskOrigins[i]? = some (.ticket t age suite alpn cert)) →
    HasExt ch.exts ExtType.keyShare

/- RFC text (verbatim):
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
-/
/-- §4.1.2: a cached pre-TLS 1.3 session ID is the legacy_session_id. -/
def CachedSessionIdShould (pol : ClientPolicy) (ch : ClientHello) : Prop :=
  ∀ sessionId, pol.cachedSessionId = some sessionId → ch.legacySessionId = sessionId

/- RFC text (verbatim):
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
-/
/-- §4.1.2: for each offered PSK, a suite whose hash is the PSK's. -/
def PskSuiteShould (pol : ClientPolicy) (ch : ClientHello) : Prop :=
  ∀ o, OfferedPsksOf ch o → ∀ (k : Nat) p, k < o.identities.length → pol.psks[k]? = some p →
    ∃ s ∈ ch.cipherSuites, suiteHash s = some p.1

/- No RFC rule: an identity the client holds as an external PSK. -/
def ExternalIdentity (pol : ClientPolicy) (identity : Bytes) : Prop :=
  ∃ h suite alpn allowed, PskOrigin.external identity h suite alpn allowed ∈ pol.pskOrigins

/- RFC text (verbatim):
RFC 8446 4.2.11:
   obfuscated_ticket_age:  An obfuscated version of the age of the key.
      Section 4.2.11.1 describes how to form this value for identities
      established via the NewSessionTicket message.  For identities
      established externally, an obfuscated_ticket_age of 0 SHOULD be
      used, and servers MUST ignore the value.
-/
/-- §4.2.11: an external PSK's obfuscated_ticket_age is 0. -/
def ExternalPskAgeShould (pol : ClientPolicy) (ch : ClientHello) : Prop :=
  ∀ o, OfferedPsksOf ch o → ∀ i ∈ o.identities, ExternalIdentity pol i.identity →
    i.obfuscatedTicketAge = 0

/- RFC text (verbatim):
RFC 8446 4.4.2.2:
   -  The "server_name" [RFC6066] and "certificate_authorities"
      extensions are used to guide certificate selection.  As servers
      MAY require the presence of the "server_name" extension, clients
      SHOULD send this extension, when applicable.

RFC 6066 3:
   It is RECOMMENDED that clients include an extension of type
   "server_name" in the client hello whenever they locate a server by a
   supported name type.
-/
/-- §4.4.2.2, RFC 6066 section 3: a client that located the server by a
host name sends it in "server_name". -/
def ServerNameSentShould (locatedBy : Option Bytes) (ch : ClientHello) : Prop :=
  ∀ host, locatedBy = some host → ch.ServerName (some host)

/- RFC text (verbatim):
RFC 6066 3:
   If an application negotiates a server name using an application
   protocol and then upgrades to TLS, and if a server_name extension is
   sent, then the extension SHOULD contain the same name that was
   negotiated in the application protocol.  If the server_name is
   established in the TLS session handshake, the client SHOULD NOT
   attempt to request a different server name at the application layer.
-/
/-- RFC 6066 section 3: a "server_name" sent after an application protocol
negotiated a name carries that name. -/
def ApplicationNameShould (applicationName : Option Bytes) (ch : ClientHello) : Prop :=
  ∀ host, applicationName = some host → HasExt ch.exts ExtType.serverName →
    ch.ServerName (some host)

/- RFC text (verbatim):
RFC 8446 4.2.11:
   In TLS versions prior to TLS 1.3, the Server Name Identification
   (SNI) value was intended to be associated with the session (Section 3
   of [RFC6066]), with the server being required to enforce that the SNI
   value associated with the session matches the one specified in the
   resumption handshake.  However, in reality the implementations were
   not consistent on which of two supplied SNI values they would use,
   leading to the consistency requirement being de facto enforced by the
   clients.  In TLS 1.3, the SNI value is always explicitly specified in
   the resumption handshake, and there is no need for the server to
   associate an SNI value with the ticket.  Clients, however, SHOULD
   store the SNI with the PSK to fulfill the requirements of
   Section 4.6.1.
-/
/-- §4.2.11: the client stored the SNI with every ticket PSK it offers. -/
def SniStoredShould (pol : ClientPolicy) (storedSni : Nat → Option (Option Bytes)) : Prop :=
  ∀ (i : Nat) t age suite alpn cert, pol.pskOrigins[i]? = some (.ticket t age suite alpn cert) →
    storedSni i ≠ none

/- RFC text (verbatim):
RFC 8446 4.6.1:
   Clients MUST only resume if the new SNI value is valid for the server
   certificate presented in the original session and SHOULD only resume
   if the SNI value matches the one used in the original session.  The
   latter is a performance optimization: normally, there is no reason to
   expect that different servers covered by a single certificate would
   be able to accept each other's tickets; hence, attempting resumption
   in that case would waste a single-use ticket.  If such an indication
   is provided (externally or by any other means), clients MAY resume
   with a different SNI value.
-/
/-- §4.6.1: a ticket is offered only with the SNI of its original session,
unless an indication allows another. -/
def ResumeSameSniShould (pol : ClientPolicy) (storedSni : Nat → Option (Option Bytes))
    (otherSniIndicated : Nat → Bool) (ch : ClientHello) : Prop :=
  ∀ o, OfferedPsksOf ch o → ∀ (i : Nat) t age suite alpn cert original,
    pol.pskOrigins[i]? = some (.ticket t age suite alpn cert) →
    storedSni i = some original → otherSniIndicated i = false →
    ch.ServerName original

/- RFC text (verbatim):
RFC 6962 3.3.1:
   Clients that support the extension SHOULD send a ClientHello
   extension with the appropriate type and empty "extension_data".

RFC 6962 3.3.1:
   Session resumption uses the original session information: clients
   SHOULD include the extension type in the ClientHello, but if the
   session is resumed, the server is not expected to process it or
   include the extension in the ServerHello.
-/
/-- RFC 6962 section 3.3.1: a client supporting SCTs sends the extension
with empty extension_data, in every ClientHello including resumption. -/
def SctRequestShould (supportsSct : Bool) (ch : ClientHello) : Prop :=
  supportsSct = true →
    ∃ e ∈ ch.exts, e.etype = ExtType.signedCertificateTimestamp ∧ e.data = []

/- RFC text (verbatim):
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
-/
/-- The SHOULD rules on a first ClientHello. -/
def ClientHelloShould (pol : ClientPolicy) (inp : ShouldInputs) (ch : ClientHello) : Prop :=
  ResumptionKeyShareShould pol ch ∧ CachedSessionIdShould pol ch ∧ PskSuiteShould pol ch ∧
  ExternalPskAgeShould pol ch ∧ ServerNameSentShould inp.locatedBy ch ∧
  ApplicationNameShould inp.applicationName ch ∧ SniStoredShould pol inp.storedSni ∧
  ResumeSameSniShould pol inp.storedSni inp.otherSniIndicated ch ∧
  SctRequestShould inp.supportsSct ch

/- RFC text (verbatim):
RFC 8446 4.1.4:
   In addition, in its updated ClientHello, the client SHOULD NOT offer
   any pre-shared keys associated with a hash other than that of the
   selected cipher suite.  This allows the client to avoid having to
   compute partial hash transcripts for multiple hashes in the second
   ClientHello.
-/
/-- §4.1.4: every PSK in the second ClientHello has the hash of the
HelloRetryRequest's cipher suite. -/
def RetryPskHashShould (pol : ClientPolicy) (hrr : ServerHello) (ch2 : ClientHello) : Prop :=
  ∀ o, OfferedPsksOf ch2 o → ∀ i ∈ o.identities, ∀ (k : Nat) origin p,
    pol.pskOrigins[k]? = some origin → origin.identity = i.identity → pol.psks[k]? = some p →
    suiteHash hrr.cipherSuite = some p.1

/- RFC text (verbatim):
RFC 8446 4.1.4:
   In addition, in its updated ClientHello, the client SHOULD NOT offer
   any pre-shared keys associated with a hash other than that of the
   selected cipher suite.  This allows the client to avoid having to
   compute partial hash transcripts for multiple hashes in the second
   ClientHello.

RFC 8446 4.2.11:
   obfuscated_ticket_age:  An obfuscated version of the age of the key.
      Section 4.2.11.1 describes how to form this value for identities
      established via the NewSessionTicket message.  For identities
      established externally, an obfuscated_ticket_age of 0 SHOULD be
      used, and servers MUST ignore the value.
-/
/-- The SHOULD rules on a second ClientHello: those of the first, then no
PSK of another hash, external ages 0, and the SCT request again. -/
def SecondClientHelloShould (pol : ClientPolicy) (inp : ShouldInputs) (ch1 : ClientHello)
    (hrr : ServerHello) (ch2 : ClientHello) : Prop :=
  ClientHelloShould pol inp ch1 ∧ RetryPskHashShould pol hrr ch2 ∧
  ExternalPskAgeShould pol ch2 ∧ SctRequestShould inp.supportsSct ch2

end Tls
end
