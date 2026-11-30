import X509.Spec.OcspResponse
import X509.Spec.PathSpec

section

/-!
# Accepting an OCSP response (RFC 6960 §2.2, §3.2, §4.1.1, §4.2.2)

`X509OcspResponse` states the syntax of an OCSPResponse. This file states
what an OCSP client must confirm before it accepts a basic response as the
status of a certificate: the response names the certificate the client
asked about, its signature is valid, the signer is the one the client meant
to ask, the signer is authorized for that certificate (the issuing CA, a
locally trusted responder, or a responder the CA delegated with
id-kp-OCSPSigning), thisUpdate is recent enough, and nextUpdate, when
present, is after the current time.

| RFC section | Rule | Definition |
| --- | --- | --- |
| 6960 4.1.1 | CertID: hashAlgorithm, the hash of the DER issuer name of the certificate, the hash of the issuer's public key, the serial number | `certIdOf` |
| 6960 3.2 (1) | The certificate identified in the response is the one identified in the request | `Accepts` |
| 6960 3.2 (2), 2.2, 4.2.1 | The signature on the response is valid: computed over the DER ResponseData | `SignedBy` |
| 6960 3.2 (3) | The identity of the signer matches the intended recipient of the request | `OcspClientContext.intendedSigner`, `SignedBy` |
| 6960 3.2 (4), 2.2, 2.6, 4.2.2.2 | The signer is authorized: the issuing CA, a locally configured OCSP signing authority, or a certificate with id-kp-OCSPSigning issued directly by the CA with the key that signed the certificate in question | `AuthorizedSigner`, `DelegatedResponder` |
| 6960 3.2 (5) | thisUpdate is sufficiently recent (the client's policy) | `OcspClientContext.recentEnough` |
| 6960 3.2 (6), 4.2.2.1 | nextUpdate, when present, is after the current time | `Accepts` |
| 6960 2.2, 4.2.1 | Only a successful response of the basic type carries a status | `Accepts` |
| 6960 3.2 | A client accepts a response for a certificate only after confirming all of the above | `OcspClientSpec` |
| 6960 4.2.2.1 | A thisUpdate later than the local time SHOULD make the response unreliable | `ReliableTimes` |

The RFC lets a client reject more ("Additional acceptance or rejection
criteria may apply", §4.2.2.2), so `OcspClientSpec` states what an accepted
response must meet, not that a response meeting it must be accepted.
-/

namespace X509Spec.Ocsp

open Classical

/- RFC text (verbatim):
RFC 6960 4.1.1:
   The contents of CertID include the following fields:

   o  hashAlgorithm is the hash algorithm used to generate the
      issuerNameHash and issuerKeyHash values.

   o  issuerNameHash is the hash of the issuer's distinguished name
      (DN).  The hash shall be calculated over the DER encoding of the
      issuer's name field in the certificate being checked.

   o  issuerKeyHash is the hash of the issuer's public key.  The hash
      shall be calculated over the value (excluding tag and length) of
      the subject public key field in the issuer's certificate.

   o  serialNumber is the serial number of the certificate for which
      status is being requested.
-/
/-- The CertID of `cert`, issued by the holder of `issuerKey`, under hash
algorithm `alg` computed by `hash`. The value of the subjectPublicKey BIT
STRING is its bits (`(bitContent k).drop 1`, the same octets `keyHashOf`
hashes). -/
def certIdOf (alg : AlgorithmIdentifier) (hash : Bytes → Bytes) (cert : Parsed)
    (issuerKey : SubjectPublicKeyInfo) : CertId :=
  ⟨alg, hash cert.tbs.issuer.der.encode, hash ((bitContent issuerKey.subjectPublicKey).drop 1),
    cert.tbs.serialNumber⟩

/- RFC text (verbatim):
RFC 6960 3.2:
   Prior to accepting a signed response for a particular certificate as
   valid, OCSP clients SHALL confirm that:

   1. The certificate identified in a received response corresponds to
      the certificate that was identified in the corresponding request;

   2. The signature on the response is valid;

   3. The identity of the signer matches the intended recipient of the
      request;

   4. The signer is currently authorized to provide a response for the
      certificate in question;

   5. The time at which the status being indicated is known to be
      correct (thisUpdate) is sufficiently recent;

   6. When available, the time at or before which newer information will
      be available about the status of the certificate (nextUpdate) is
      greater than the current time.
-/
/-- What the client knows when it checks a response: the certificate in
question and its request (its CertID under the request's hash algorithm),
the issuing CA's name and the key that signed the certificate, signature
verification, its local configuration of OCSP signing authorities, the
signers it meant to ask, its recency policy, and the current time. -/
structure OcspClientContext where
  /- RFC text (verbatim):
  RFC 6960 3.2:
     1. The certificate identified in a received response corresponds to
        the certificate that was identified in the corresponding request;
  -/
  /-- The certificate in question. -/
  certificate : Parsed
  /- RFC text (verbatim):
  RFC 6960 4.2.2.2:
     Systems relying on OCSP responses MUST recognize a
     delegation certificate as being issued by the CA that issued the
     certificate in question only if the delegation certificate and the
     certificate being checked for revocation were signed by the same key.
  -/
  /-- The key that signed the certificate in question. -/
  issuerKey : SubjectPublicKeyInfo
  /- RFC text (verbatim):
  RFC 6960 4.1.1:
     o  hashAlgorithm is the hash algorithm used to generate the
        issuerNameHash and issuerKeyHash values.
  -/
  /-- The request's hash algorithm and the hash function it names. -/
  hashAlgorithm : AlgorithmIdentifier
  hash : Bytes → Bytes
  /- RFC text (verbatim):
  RFC 6960 3.2:
     2. The signature on the response is valid;
  -/
  signature : Path.SignatureVerification
  /- RFC text (verbatim):
  RFC 6960 4.2.2.2:
     They MAY provide a means of locally configuring one
     or more OCSP signing authorities and specifying the set of CAs for
     which each signing authority is trusted.
  -/
  /-- Keys of the OCSP signing authorities locally configured for the
  certificate in question. -/
  localAuthority : SubjectPublicKeyInfo → Prop
  /- RFC text (verbatim):
  RFC 6960 3.2:
     3. The identity of the signer matches the intended recipient of the
        request;
  -/
  /-- The signers (by key) the client meant its request for. -/
  intendedSigner : SubjectPublicKeyInfo → Prop
  /- RFC text (verbatim):
  RFC 6960 3.2:
     5. The time at which the status being indicated is known to be
        correct (thisUpdate) is sufficiently recent;
  -/
  recentEnough : DateTime → Prop
  /- RFC text (verbatim):
  RFC 6960 3.2:
     6. When available, the time at or before which newer information will
        be available about the status of the certificate (nextUpdate) is
        greater than the current time.
  -/
  time : DateTime

/- RFC text (verbatim):
RFC 6960 4.1.1:
   o  serialNumber is the serial number of the certificate for which
      status is being requested.
-/
/-- The CertID of the client's request. -/
def OcspClientContext.request (ctx : OcspClientContext) : CertId :=
  certIdOf ctx.hashAlgorithm ctx.hash ctx.certificate ctx.issuerKey

/- RFC text (verbatim):
RFC 6960 2.6:
   The key that signs a certificate's status information need not be the
   same key that signed the certificate.  A certificate's issuer
   explicitly delegates OCSP signing authority by issuing a certificate
   containing a unique value for the extended key usage extension
   (defined in [RFC5280], Section 4.2.1.12) in the OCSP signer's
   certificate.  This certificate MUST be issued directly to the
   responder by the cognizant CA.  See Section 4.2.2.2 for details.

RFC 6960 4.2.2.2:
   OCSP signing delegation SHALL be designated by the inclusion of
   id-kp-OCSPSigning in an extended key usage certificate extension
   included in the OCSP response signer's certificate.  This certificate
   MUST be issued directly by the CA that is identified in the request.

   The CA SHOULD use the same issuing key to issue a delegation
   certificate as that used to sign the certificate being checked for
   revocation.  Systems relying on OCSP responses MUST recognize a
   delegation certificate as being issued by the CA that issued the
   certificate in question only if the delegation certificate and the
   certificate being checked for revocation were signed by the same key.
-/
/-- A delegation certificate for the certificate in question: it decodes,
carries id-kp-OCSPSigning in its extended key usage extension, names the
certificate's issuer as its issuer, and its signature verifies with the key
that signed the certificate in question. -/
def DelegatedResponder (ctx : OcspClientContext) (c : Certificate) : Prop :=
  ∃ p : Parsed, p.cert = c ∧ p.Valid Recognition.full ∧
    (∃ purposes, p.HasV (.extKeyUsage purposes) ∧ oidKpOcspSigning ∈ purposes) ∧
    c.tbsCertificate.issuer.der.encode = ctx.certificate.tbs.issuer.der.encode ∧
    ctx.signature c.signatureAlgorithm ctx.issuerKey c.tbsCertificate.der.encode c.signatureValue

/- RFC text (verbatim):
RFC 6960 2.2:
   All definitive response messages SHALL be digitally signed.  The key
   used to sign the response MUST belong to one of the following:

   - the CA who issued the certificate in question

   - a Trusted Responder whose public key is trusted by the requestor

   - a CA Designated Responder (Authorized Responder, defined in
     Section 4.2.2.2) who holds a specially marked certificate issued
     directly by the CA, indicating that the responder may issue OCSP
     responses for that CA

RFC 6960 4.2.2.2:
   Systems or applications that rely on OCSP responses MUST be capable
   of detecting and enforcing the use of the id-kp-OCSPSigning value as
   described above.  They MAY provide a means of locally configuring one
   or more OCSP signing authorities and specifying the set of CAs for
   which each signing authority is trusted.  They MUST reject the
   response if the certificate required to validate the signature on the
   response does not meet at least one of the following criteria:

   1. Matches a local configuration of OCSP signing authority for the
      certificate in question, or

   2. Is the certificate of the CA that issued the certificate in
      question, or

   3. Includes a value of id-kp-OCSPSigning in an extended key usage
      extension and is issued by the CA that issued the certificate in
      question as stated above.
-/
/-- `key` may sign responses for the certificate in question: a locally
configured authority, the issuing CA's key, or the key of a delegation
certificate carried in the response. -/
def AuthorizedSigner (ctx : OcspClientContext) (b : BasicOcspResponse) (key : SubjectPublicKeyInfo) :
    Prop :=
  ctx.localAuthority key ∨ key.der.encode = ctx.issuerKey.der.encode ∨
    ∃ cs c, b.certs = some cs ∧ c ∈ cs ∧ c.tbsCertificate.subjectPublicKeyInfo.der.encode = key.der.encode ∧
      DelegatedResponder ctx c

/- RFC text (verbatim):
RFC 6960 3.2:
   2. The signature on the response is valid;

   3. The identity of the signer matches the intended recipient of the
      request;

   4. The signer is currently authorized to provide a response for the
      certificate in question;

RFC 6960 4.2.1:
   The value for signature SHALL be computed on the hash of the DER
   encoding of ResponseData.
-/
/-- The response is signed, over its DER ResponseData, by a signer the
client meant to ask and that is authorized for the certificate. -/
def SignedBy (ctx : OcspClientContext) (b : BasicOcspResponse) : Prop :=
  ∃ key, AuthorizedSigner ctx b key ∧ ctx.intendedSigner key ∧
    ctx.signature b.signatureAlgorithm key b.tbsResponseData.der.encode b.signature

/- RFC text (verbatim):
RFC 6960 2.2:
   OCSP responses can be of various types.  An OCSP response consists of
   a response type and the bytes of the actual response.  There is one
   basic type of OCSP response that MUST be supported by all OCSP
   servers and clients.  The rest of this section pertains only to this
   basic response type.

RFC 6960 4.2.1:
   The value for responseBytes consists of an OBJECT IDENTIFIER and a
   response syntax identified by that OID encoded as an OCTET STRING.

RFC 6960 3.2:
   Prior to accepting a signed response for a particular certificate as
   valid, OCSP clients SHALL confirm that:

   1. The certificate identified in a received response corresponds to
      the certificate that was identified in the corresponding request;

   5. The time at which the status being indicated is known to be
      correct (thisUpdate) is sufficiently recent;

   6. When available, the time at or before which newer information will
      be available about the status of the certificate (nextUpdate) is
      greater than the current time.
-/
/-- `response` is a successful basic OCSP response, signed as `SignedBy`
says, and `s` is its answer for the certificate in question: its CertID is
the request's, its thisUpdate is recent enough, and its nextUpdate, when
present, is after the current time. -/
def Accepts (ctx : OcspClientContext) (response : Bytes) (s : SingleResponse) : Prop :=
  ∃ (r : OcspResponse) (rb : ResponseBytes) (b : BasicOcspResponse),
    r.Syntax ∧ r.der.IsDer held ∧ r.der.encode = response ∧ r.responseStatus = 0 ∧ r.responseBytes = some rb ∧
    rb.responseType = idPkixOcspBasic ∧ b.Syntax ∧ b.der.IsDer held ∧ b.der.encode = rb.response ∧
    SignedBy ctx b ∧ s ∈ b.tbsResponseData.responses ∧
    s.certId.der.encode = ctx.request.der.encode ∧ ctx.recentEnough s.thisUpdate ∧
    ∀ n, s.nextUpdate = some n → ¬ DateTime.Le n ctx.time

/- RFC text (verbatim):
RFC 6960 3.2:
   Prior to accepting a signed response for a particular certificate as
   valid, OCSP clients SHALL confirm that:

RFC 6960 4.2.2.2:
   They MUST reject the
   response if the certificate required to validate the signature on the
   response does not meet at least one of the following criteria:

   Additional acceptance or rejection criteria may apply to either the
   response itself or to the certificate used to validate the signature
   on the response.
-/
/-- An OCSP client: from the context and a response, the status it accepts
for the certificate in question, or none. Every status it accepts is the
status of an answer it confirmed as `Accepts` says. -/
def OcspClientSpec (accept : OcspClientContext → Bytes → Option CertStatus) : Prop :=
  ∀ ctx response status, accept ctx response = some status →
    ∃ s, Accepts ctx response s ∧ s.certStatus = status

/- RFC text (verbatim):
RFC 6960 4.2.2.1:
   The thisUpdate and nextUpdate fields define a recommended validity
   interval.  This interval corresponds to the {thisUpdate, nextUpdate}
   interval in CRLs.  Responses whose nextUpdate value is earlier than
   the local system time value SHOULD be considered unreliable.
   Responses whose thisUpdate time is later than the local system time
   SHOULD be considered unreliable.
-/
/-- What a client SHOULD also require: thisUpdate not later than the local
time. -/
def ReliableTimes (ctx : OcspClientContext) (s : SingleResponse) : Prop :=
  DateTime.Le s.thisUpdate ctx.time

end X509Spec.Ocsp

end
