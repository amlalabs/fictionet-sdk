import Tls.Spec.ExtensionBodies
import Tls.Spec.HandshakeMessages
import Tls.Spec.NamedGroups
import Tls.Spec.SignatureSchemes

section
namespace Tls

/-! ## Sender rules for handshake messages -/

/- RFC text (verbatim):
RFC 8446 9.1:
   In the absence of an application profile standard specifying
   otherwise:

   A TLS-compliant application MUST implement the TLS_AES_128_GCM_SHA256
   [GCM] cipher suite and SHOULD implement the TLS_AES_256_GCM_SHA384
   [GCM] and TLS_CHACHA20_POLY1305_SHA256 [RFC8439] cipher suites (see
   Appendix B.4).

   A TLS-compliant application MUST support digital signatures with
   rsa_pkcs1_sha256 (for certificates), rsa_pss_rsae_sha256 (for
   CertificateVerify and certificates), and ecdsa_secp256r1_sha256.  A
   TLS-compliant application MUST support key exchange with secp256r1
   (NIST P-256) and SHOULD support key exchange with X25519 [RFC7748].

RFC 8446 9.3:
   For this to work, implementations MUST correctly handle extensible
   fields:

   -  A client sending a ClientHello MUST support all parameters
      advertised in it.  Otherwise, the server may fail to interoperate
      by selecting one of those parameters.
-/
/-- §9.1: what an implementation supports, with the mandatory-to-implement
floor. "In the absence of an application profile standard specifying
otherwise" (no such profile is assumed here): "A TLS-compliant
application MUST implement the TLS_AES_128_GCM_SHA256 [GCM] cipher suite";
"MUST support digital signatures with rsa_pkcs1_sha256 (for certificates),
rsa_pss_rsae_sha256 (for CertificateVerify and certificates), and
ecdsa_secp256r1_sha256"; "MUST support key exchange with secp256r1 (NIST
P-256)". §9.2: it "MUST implement the following TLS extensions"
(`extensions`). These bind what the implementation can do, not what one
connection offers; each connection's policy draws from them (§9.3: an
endpoint "MUST support all parameters advertised"). -/
structure Implementation where
  /- No RFC rule: the cipher suites the implementation supports, an input -/
  suites : List UInt16
  /- No RFC rule: the groups the implementation supports, an input -/
  groups : List UInt16
  /- No RFC rule: the CertificateVerify schemes the implementation supports, an input -/
  /-- Schemes it can sign and verify CertificateVerify messages with. -/
  cvSchemes : List UInt16
  /- No RFC rule: the certificate signature schemes the implementation supports, an input -/
  /-- Schemes it can verify certificate signatures with. -/
  certSchemes : List UInt16
  /- RFC text (verbatim):
  RFC 8446 9.1:
     In the absence of an application profile standard specifying
     otherwise:

     A TLS-compliant application MUST implement the TLS_AES_128_GCM_SHA256
     [GCM] cipher suite and SHOULD implement the TLS_AES_256_GCM_SHA384
     [GCM] and TLS_CHACHA20_POLY1305_SHA256 [RFC8439] cipher suites (see
     Appendix B.4).
  -/
  mtiSuite : Suite.aes128GcmSha256 ∈ suites
  /- RFC text (verbatim):
  RFC 8446 9.1:
     In the absence of an application profile standard specifying
     otherwise:

  RFC 8446 9.1:
     A TLS-compliant application MUST support digital signatures with
     rsa_pkcs1_sha256 (for certificates), rsa_pss_rsae_sha256 (for
     CertificateVerify and certificates), and ecdsa_secp256r1_sha256.  A
     TLS-compliant application MUST support key exchange with secp256r1
     (NIST P-256) and SHOULD support key exchange with X25519 [RFC7748].
  -/
  mtiGroup : Group.secp256r1 ∈ groups
  /- RFC text (verbatim):
  RFC 8446 9.1:
     In the absence of an application profile standard specifying
     otherwise:

  RFC 8446 9.1:
     A TLS-compliant application MUST support digital signatures with
     rsa_pkcs1_sha256 (for certificates), rsa_pss_rsae_sha256 (for
     CertificateVerify and certificates), and ecdsa_secp256r1_sha256.  A
     TLS-compliant application MUST support key exchange with secp256r1
     (NIST P-256) and SHOULD support key exchange with X25519 [RFC7748].
  -/
  mtiCv : Sig.rsaPssRsaeSha256 ∈ cvSchemes ∧ Sig.ecdsaSecp256r1Sha256 ∈ cvSchemes
  /- RFC text (verbatim):
  RFC 8446 9.1:
     In the absence of an application profile standard specifying
     otherwise:

  RFC 8446 9.1:
     A TLS-compliant application MUST support digital signatures with
     rsa_pkcs1_sha256 (for certificates), rsa_pss_rsae_sha256 (for
     CertificateVerify and certificates), and ecdsa_secp256r1_sha256.  A
     TLS-compliant application MUST support key exchange with secp256r1
     (NIST P-256) and SHOULD support key exchange with X25519 [RFC7748].
  -/
  mtiCert : Sig.rsaPkcs1Sha256 ∈ certSchemes ∧ Sig.rsaPssRsaeSha256 ∈ certSchemes ∧
    Sig.ecdsaSecp256r1Sha256 ∈ certSchemes
  /- RFC text (verbatim):
  RFC 8446 9.2:
    In the absence of an application profile standard specifying
    otherwise, a TLS-compliant application MUST implement the following
    TLS extensions:

    -  Supported Versions ("supported_versions"; Section 4.2.1)

    -  Cookie ("cookie"; Section 4.2.2)

    -  Signature Algorithms ("signature_algorithms"; Section 4.2.3)

    -  Signature Algorithms Certificate ("signature_algorithms_cert";
       Section 4.2.3)

    -  Negotiated Groups ("supported_groups"; Section 4.2.7)

    -  Key Share ("key_share"; Section 4.2.8)

    -  Server Name Indication ("server_name"; Section 3 of [RFC6066])
  -/
  /-- §9.2: the extensions the implementation implements. `Recognition`
  carries the floor: every `MandatoryExt` is among them
  (`Recognition.mandatory`). An endpoint recognizes exactly these
  (`ClientPolicy.Bound`, `ServerPolicy.Bound`). -/
  extensions : Recognition

/- RFC text (verbatim):
RFC 8446 4.2.11:
   Each PSK is associated with a single Hash algorithm.  For PSKs
   established via the ticket mechanism (Section 4.6.1), this is the KDF
   Hash algorithm on the connection where the ticket was established.
   For externally established PSKs, the Hash algorithm MUST be set when

   the PSK is established or default to SHA-256 if no such algorithm is
   defined.  The server MUST ensure that it selects a compatible PSK
   (if any) and cipher suite.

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

RFC 8446 4.6.1:
   Any ticket MUST only be resumed with a cipher suite that has the same
   KDF hash algorithm as that used to establish the original connection.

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
/-- §4.2.10, §4.2.11 and §4.6.1: a PSK's origin. Ticket ages are measured
from receipt; the original connection supplies its suite, ALPN and server
certificate. An external PSK has a configured hash, defaulting to SHA-256. -/
inductive PskOrigin where
  /- RFC text (verbatim):
  RFC 8446 4.2.11:
     Each PSK is associated with a single Hash algorithm.  For PSKs
     established via the ticket mechanism (Section 4.6.1), this is the KDF
     Hash algorithm on the connection where the ticket was established.
     For externally established PSKs, the Hash algorithm MUST be set when

     the PSK is established or default to SHA-256 if no such algorithm is
     defined.  The server MUST ensure that it selects a compatible PSK
     (if any) and cipher suite.

  RFC 8446 4.2.10:
     The parameters for the 0-RTT data (version, symmetric cipher suite,
     Application-Layer Protocol Negotiation (ALPN) [RFC7301] protocol,
     etc.) are those associated with the PSK in use.  For externally
     provisioned PSKs, the associated values are those provisioned along
     with the key.  For PSKs established via a NewSessionTicket message,
     the associated values are those which were negotiated in the

  RFC 8446 4.2.10:
     When a PSK is used and early data is allowed for that PSK, the client
     can send Application Data in its first flight of messages.  If the
     client opts to do so, it MUST supply both the "pre_shared_key" and
     "early_data" extensions.
  -/
  | external (identity : Bytes) (hash : Option HashAlg) (suite : UInt16)
      (alpn : Option Bytes) (earlyAllowed : Bool)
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

  RFC 8446 4.2.11:
     Each PSK is associated with a single Hash algorithm.  For PSKs
     established via the ticket mechanism (Section 4.6.1), this is the KDF
     Hash algorithm on the connection where the ticket was established.
     For externally established PSKs, the Hash algorithm MUST be set when

     the PSK is established or default to SHA-256 if no such algorithm is
     defined.  The server MUST ensure that it selects a compatible PSK
     (if any) and cipher suite.

  RFC 8446 4.6.1:
     Any ticket MUST only be resumed with a cipher suite that has the same
     KDF hash algorithm as that used to establish the original connection.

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

  RFC 8446 4.6.1:
     The sole extension currently defined for NewSessionTicket is
     "early_data", indicating that the ticket may be used to send 0-RTT
     data (Section 4.2.10).  It contains the following value:

     max_early_data_size:  The maximum amount of 0-RTT data that the
        client is allowed to send when using this ticket, in bytes.  Only
        Application Data payload (i.e., plaintext but not padding or the
        inner content type byte) is counted.  A server receiving more than
        max_early_data_size bytes of 0-RTT data SHOULD terminate the
        connection with an "unexpected_message" alert.  Note that servers
        that reject early data due to lack of cryptographic material will
        be unable to differentiate padding from content, so clients
        SHOULD NOT depend on being able to send large quantities of
        padding in early data records.
  -/
  | ticket (message : NewSessionTicket) (ageMs : Nat) (suite : UInt16)
      (alpn : Option Bytes) (serverCertificate : Bytes)

/- RFC text (verbatim):
RFC 8446 4.2.11:
   identity:  A label for a key.  For instance, a ticket (as defined in
      Appendix B.3.4) or a label for a pre-shared key established
      externally.

RFC 8446 4.2.11:
   identities:  A list of the identities that the client is willing to
      negotiate with the server.  If sent alongside the "early_data"
      extension (see Section 4.2.10), the first identity is the one used
      for 0-RTT data.
-/
/-- §4.2.11: the identity labels the corresponding key. -/
def PskOrigin.identity : PskOrigin → Bytes
  | .external identity _ _ _ _ => identity
  | .ticket t _ _ _ _ => t.ticket

/- RFC text (verbatim):
RFC 8446 4.2.11:
   Each PSK is associated with a single Hash algorithm.  For PSKs
   established via the ticket mechanism (Section 4.6.1), this is the KDF
   Hash algorithm on the connection where the ticket was established.
   For externally established PSKs, the Hash algorithm MUST be set when

   the PSK is established or default to SHA-256 if no such algorithm is
   defined.  The server MUST ensure that it selects a compatible PSK
   (if any) and cipher suite.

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
/-- §4.2.11, §4.2.11.1: hash and ticket metadata used by binder and age
computations. A ticket suite outside this specification has no TLS 1.3 hash. -/
def PskOrigin.info : PskOrigin → Option (HashAlg × Option (Nat × UInt32 × UInt32))
  | .external _ h _ _ _ => some (h.getD .sha256, none)
  | .ticket t age suite _ _ =>
    (suiteHash suite).map fun h => (h, some (age, t.ticketAgeAdd, t.ticketLifetime))

/- RFC text (verbatim):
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

RFC 8446 4.6.1:
   The sole extension currently defined for NewSessionTicket is
   "early_data", indicating that the ticket may be used to send 0-RTT
   data (Section 4.2.10).  It contains the following value:

   max_early_data_size:  The maximum amount of 0-RTT data that the
      client is allowed to send when using this ticket, in bytes.  Only
      Application Data payload (i.e., plaintext but not padding or the
      inner content type byte) is counted.  A server receiving more than
      max_early_data_size bytes of 0-RTT data SHOULD terminate the
      connection with an "unexpected_message" alert.  Note that servers
      that reject early data due to lack of cryptographic material will
      be unable to differentiate padding from content, so clients
      SHOULD NOT depend on being able to send large quantities of
      padding in early data records.
-/
/-- §4.2.10: the exact version, suite and ALPN for the early-data PSK;
ticket PSKs permit early data only when their ticket carries early_data. -/
def PskOrigin.EarlyParameters (p : PskOrigin) (suite : UInt16) (alpn : Option Bytes)
    (limit : Option UInt32) : Prop :=
  match p with
  | .external _ _ s a allowed => allowed = true ∧ suite = s ∧ alpn = a ∧ limit = none
  | .ticket t _ s a _ => suite = s ∧ alpn = a ∧
      ∃ n, ExtIs t.extensions ExtType.earlyData earlyDataNST n ∧ limit = some n

end Tls
end
