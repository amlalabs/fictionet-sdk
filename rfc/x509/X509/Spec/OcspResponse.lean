import X509.Spec.ProtoSpec
import X509.Spec.ProtoSpec.Tail10

section

/-!
# The OCSPResponse syntax (RFC 6960 §4.2.1)

The body of a stapled OCSP response is, by RFC 6066 §8, "a complete,
DER-encoded OCSP response (using the ASN.1 type OCSPResponse defined in
[RFC2560])". RFC 6960 obsoletes RFC 2560; the CertificateStatus, says
RFC 8446 §4.4.2.1, "is interpreted as defined in [RFC6960]". This file
states that ASN.1 type and its DER encoding, as RFC 6960 §4.2.1 and
Appendix B.1 give it,
including the BasicOCSPResponse that §4.2.1 makes the response of the
id-pkix-ocsp-basic type. It states syntax only; checking a response
(signature, responder authorization, status of the certificate) is OCSP
processing (RFC 6960 §3.2, §4.2.2), stated in `X509OcspValidation`.

The module is "DEFINITIONS EXPLICIT TAGS" (Appendix B.1), so every
context-specific tag wraps its value, except CertStatus, whose alternatives
are tagged IMPLICIT. Encodings use the DER model of `X509ProtoSpec`
(`Node`, `Node.IsDer held`).

| RFC section | Rule | Definition |
| --- | --- | --- |
| 6066 8; 6960 4.2.1, B.1 | An ocsp_response is one complete DER OCSPResponse: responseStatus, then responseBytes when present; no responseBytes with an error status. | `OcspResponse`, `OcspResponse.der`, `OcspResponse.Syntax`, `OcspResponseDer` |
| 6960 4.2.1 | ResponseBytes is a responseType OID and an OCTET STRING; for id-pkix-ocsp-basic the OCTET STRING is the DER encoding of BasicOCSPResponse. | `ResponseBytes`, `ResponseBytes.Syntax`, `idPkixOcspBasic` |
| 6960 4.2.1, 4.2.2.3 | BasicOCSPResponse, ResponseData (version v1, so absent in DER), ResponderID, SingleResponse, CertStatus and RevokedInfo. | `BasicOcspResponse`, `ResponseData`, `ResponderId`, `SingleResponse`, `CertStatus` |
| 6960 4.2.1, B.1 | KeyHash is the SHA-1 hash (160 bits) of the responder's subjectPublicKey BIT STRING value, excluding tag, length and number of unused bits. | `KeyHashSyntax`, `keyHashOf` |
| 6960 4.1.1 | CertID is hashAlgorithm, issuerNameHash, issuerKeyHash and serialNumber. | `CertId` |
| 5280 5.3.1 | revocationReason is a CRLReason value. | `CrlReasonValue` |
-/

namespace X509Spec.Ocsp

/- RFC text (verbatim):
RFC 5280 4.2.2.1:
   id-ad OBJECT IDENTIFIER ::= { id-pkix 48 }

   id-ad-caIssuers OBJECT IDENTIFIER ::= { id-ad 2 }

   id-ad-ocsp OBJECT IDENTIFIER ::= { id-ad 1 }

RFC 5280 4.2.2:
      id-pkix  OBJECT IDENTIFIER  ::=
               { iso(1) identified-organization(3) dod(6) internet(1)
                       security(5) mechanisms(5) pkix(7) }

RFC 6960 4.2.1:
   For a basic OCSP responder, responseType will be id-pkix-ocsp-basic.

   id-pkix-ocsp           OBJECT IDENTIFIER ::= { id-ad-ocsp }
   id-pkix-ocsp-basic     OBJECT IDENTIFIER ::= { id-pkix-ocsp 1 }
-/
/-- id-pkix-ocsp-basic, 1.3.6.1.5.5.7.48.1.1. -/
def idPkixOcspBasic : Oid := ⟨[1, 3, 6, 1, 5, 5, 7, 48, 1, 1]⟩

/- RFC text (verbatim):
RFC 6960 4.2.1:
   OCSPResponseStatus ::= ENUMERATED {
       successful            (0),  -- Response has valid confirmations
       malformedRequest      (1),  -- Illegal confirmation request
       internalError         (2),  -- Internal error in issuer
       tryLater              (3),  -- Try again later
                                   -- (4) is not used
       sigRequired           (5),  -- Must sign the request
       unauthorized          (6)   -- Request unauthorized
   }
-/
/-- The OCSPResponseStatus values; 4 is not used. -/
def ResponseStatusValue (v : Int) : Prop :=
  v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 5 ∨ v = 6

/- RFC text (verbatim):
RFC 5280 5.3.1:
   CRLReason ::= ENUMERATED {
        unspecified             (0),
        keyCompromise           (1),
        cACompromise            (2),
        affiliationChanged      (3),
        superseded              (4),
        cessationOfOperation    (5),
        certificateHold         (6),
             -- value 7 is not used
        removeFromCRL           (8),
        privilegeWithdrawn      (9),
        aACompromise           (10) }
-/
/-- The CRLReason values (RevokedInfo's revocationReason, imported by RFC
6960 Appendix B.1 from PKIX1Implicit88); 7 is not used. -/
def CrlReasonValue (v : Int) : Prop :=
  0 ≤ v ∧ v ≤ 10 ∧ v ≠ 7

/- RFC text (verbatim):
RFC 5280 4.1:
   Extensions  ::=  SEQUENCE SIZE (1..MAX) OF Extension

   Extension  ::=  SEQUENCE  {
        extnID      OBJECT IDENTIFIER,
        critical    BOOLEAN DEFAULT FALSE,
        extnValue   OCTET STRING
                    -- contains the DER encoding of an ASN.1 value
                    -- corresponding to the extension type identified
                    -- by extnID
                    }
-/
/-- Extensions (imported by RFC 6960 Appendix B.1 from PKIX1Explicit88): at
least one Extension, each with a valid extnID. -/
def ExtensionsSyntax (es : List Extension) : Prop :=
  es ≠ [] ∧ ∀ e ∈ es, e.extnID.valid

/- No RFC rule: the DER encoding of an Extensions value (RFC 5280 4.1), a helper -/
def extensionsDer (es : List Extension) : Node := seqDer (es.map Extension.der)

/- RFC text (verbatim):
RFC 6960 4.2.1:
   ResponseData ::= SEQUENCE {
      version              [0] EXPLICIT Version DEFAULT v1,
      responderID              ResponderID,
      producedAt               GeneralizedTime,
      responses                SEQUENCE OF SingleResponse,
      responseExtensions   [1] EXPLICIT Extensions OPTIONAL }

RFC 6960 B.1:
DEFINITIONS EXPLICIT TAGS ::=

X.690 11.7 (text in rfc-audit/itu-t-x690-202102.txt):
11.7.1    The encoding shall terminate with a "Z", as described in the Rec. ITU-T X.680 | ISO/IEC 8824-1 clause on
GeneralizedTime.

11.7.2    The seconds element shall always be present.
-/
/-- A GeneralizedTime value in DER (`genContent`, with `DateTime.Valid` for its
range). -/
def generalizedTimeDer (d : DateTime) : Node := .prim (Tag.univ 24) (genContent d)

/- RFC text (verbatim):
RFC 6960 4.1.1:
   CertID          ::=     SEQUENCE {
       hashAlgorithm       AlgorithmIdentifier,
       issuerNameHash      OCTET STRING, -- Hash of issuer's DN
       issuerKeyHash       OCTET STRING, -- Hash of issuer's public key
       serialNumber        CertificateSerialNumber }

RFC 5280 4.1:
   CertificateSerialNumber  ::=  INTEGER
-/
/-- CertID (RFC 6960 §4.1.1, used by SingleResponse). -/
structure CertId where
  /- RFC text (verbatim):
  RFC 6960 4.1.1:
     o  hashAlgorithm is the hash algorithm used to generate the
        issuerNameHash and issuerKeyHash values.
  -/
  hashAlgorithm : AlgorithmIdentifier
  /- RFC text (verbatim):
  RFC 6960 4.1.1:
     o  issuerNameHash is the hash of the issuer's distinguished name
        (DN).  The hash shall be calculated over the DER encoding of the
        issuer's name field in the certificate being checked.
  -/
  issuerNameHash : Bytes
  /- RFC text (verbatim):
  RFC 6960 4.1.1:
     o  issuerKeyHash is the hash of the issuer's public key.  The hash
        shall be calculated over the value (excluding tag and length) of
        the subject public key field in the issuer's certificate.
  -/
  issuerKeyHash : Bytes
  /- RFC text (verbatim):
  RFC 5280 4.1:
     CertificateSerialNumber  ::=  INTEGER
  -/
  serialNumber : Int

/- RFC text (verbatim):
RFC 6960 4.1.1:
   CertID          ::=     SEQUENCE {
       hashAlgorithm       AlgorithmIdentifier,
       issuerNameHash      OCTET STRING, -- Hash of issuer's DN
       issuerKeyHash       OCTET STRING, -- Hash of issuer's public key
       serialNumber        CertificateSerialNumber }
-/
def CertId.der (c : CertId) : Node :=
  seqDer [c.hashAlgorithm.der, octetsDer c.issuerNameHash, octetsDer c.issuerKeyHash,
    intDer c.serialNumber]

/- RFC text (verbatim):
RFC 6960 4.2.1:
   CertStatus ::= CHOICE {
       good        [0]     IMPLICIT NULL,
       revoked     [1]     IMPLICIT RevokedInfo,
       unknown     [2]     IMPLICIT UnknownInfo }

   RevokedInfo ::= SEQUENCE {
       revocationTime              GeneralizedTime,
       revocationReason    [0]     EXPLICIT CRLReason OPTIONAL }

   UnknownInfo ::= NULL
-/
/-- CertStatus. -/
inductive CertStatus where
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
         good        [0]     IMPLICIT NULL,
  -/
  | good
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
         revoked     [1]     IMPLICIT RevokedInfo,

     RevokedInfo ::= SEQUENCE {
         revocationTime              GeneralizedTime,
         revocationReason    [0]     EXPLICIT CRLReason OPTIONAL }
  -/
  | revoked (revocationTime : DateTime) (revocationReason : Option Int)
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
         unknown     [2]     IMPLICIT UnknownInfo }

     UnknownInfo ::= NULL
  -/
  | unknown

/- RFC text (verbatim):
RFC 6960 4.2.1:
   CertStatus ::= CHOICE {
       good        [0]     IMPLICIT NULL,
       revoked     [1]     IMPLICIT RevokedInfo,
       unknown     [2]     IMPLICIT UnknownInfo }

   RevokedInfo ::= SEQUENCE {
       revocationTime              GeneralizedTime,
       revocationReason    [0]     EXPLICIT CRLReason OPTIONAL }

   UnknownInfo ::= NULL
-/
/-- IMPLICIT tags replace the NULL and SEQUENCE tags: an empty primitive
[0] or [2], a constructed [1] with RevokedInfo's components. -/
def CertStatus.der : CertStatus → Node
  | .good => .prim (Tag.ctx 0) []
  | .revoked time reason =>
    .cons (Tag.ctx 1) ([generalizedTimeDer time] ++
      optDer reason (fun r => .cons (Tag.ctx 0) [.prim (Tag.univ 10) (intContent r)]))
  | .unknown => .prim (Tag.ctx 2) []

/- RFC text (verbatim):
RFC 6960 4.2.1:
   RevokedInfo ::= SEQUENCE {
       revocationTime              GeneralizedTime,
       revocationReason    [0]     EXPLICIT CRLReason OPTIONAL }
-/
def CertStatus.Syntax : CertStatus → Prop
  | .good | .unknown => True
  | .revoked time reason => DateTime.Valid time ∧ ∀ r, reason = some r → CrlReasonValue r

/- RFC text (verbatim):
RFC 6960 4.2.1:
   SingleResponse ::= SEQUENCE {
      certID                       CertID,
      certStatus                   CertStatus,
      thisUpdate                   GeneralizedTime,
      nextUpdate         [0]       EXPLICIT GeneralizedTime OPTIONAL,
      singleExtensions   [1]       EXPLICIT Extensions OPTIONAL }
-/
/-- SingleResponse. -/
structure SingleResponse where
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
        certID                       CertID,
  -/
  certId : CertId
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
        certStatus                   CertStatus,
  -/
  certStatus : CertStatus
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
        thisUpdate                   GeneralizedTime,
  -/
  thisUpdate : DateTime
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
        nextUpdate         [0]       EXPLICIT GeneralizedTime OPTIONAL,
  -/
  nextUpdate : Option DateTime
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
        singleExtensions   [1]       EXPLICIT Extensions OPTIONAL }
  -/
  singleExtensions : Option (List Extension)

/- RFC text (verbatim):
RFC 6960 4.2.1:
   SingleResponse ::= SEQUENCE {
      certID                       CertID,
      certStatus                   CertStatus,
      thisUpdate                   GeneralizedTime,
      nextUpdate         [0]       EXPLICIT GeneralizedTime OPTIONAL,
      singleExtensions   [1]       EXPLICIT Extensions OPTIONAL }
-/
def SingleResponse.der (s : SingleResponse) : Node :=
  seqDer ([s.certId.der, s.certStatus.der, generalizedTimeDer s.thisUpdate] ++
    optDer s.nextUpdate (fun d => .cons (Tag.ctx 0) [generalizedTimeDer d]) ++
    optDer s.singleExtensions (fun es => .cons (Tag.ctx 1) [extensionsDer es]))

/- RFC text (verbatim):
RFC 6960 4.2.1:
   SingleResponse ::= SEQUENCE {
      certID                       CertID,
      certStatus                   CertStatus,
      thisUpdate                   GeneralizedTime,
      nextUpdate         [0]       EXPLICIT GeneralizedTime OPTIONAL,
      singleExtensions   [1]       EXPLICIT Extensions OPTIONAL }
-/
def SingleResponse.Syntax (s : SingleResponse) : Prop :=
  s.certId.hashAlgorithm.algorithm.valid ∧ s.certStatus.Syntax ∧ DateTime.Valid s.thisUpdate ∧
  (∀ d, s.nextUpdate = some d → DateTime.Valid d) ∧
  (∀ es, s.singleExtensions = some es → ExtensionsSyntax es)

/- RFC text (verbatim):
RFC 6960 4.2.1:
   ResponderID ::= CHOICE {
      byName               [1] Name,
      byKey                [2] KeyHash }

   KeyHash ::= OCTET STRING -- SHA-1 hash of responder's public key
   (excluding the tag and length fields)

RFC 6960 B.1:
DEFINITIONS EXPLICIT TAGS ::=
-/
/-- ResponderID. The module's tags are EXPLICIT, so each alternative wraps
the Name or the KeyHash OCTET STRING. -/
inductive ResponderId where
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
        byName               [1] Name,
  -/
  | byName (name : DName)
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
        byKey                [2] KeyHash }
  -/
  | byKey (keyHash : Bytes)

/- RFC text (verbatim):
RFC 6960 4.2.1:
   ResponderID ::= CHOICE {
      byName               [1] Name,
      byKey                [2] KeyHash }

RFC 6960 B.1:
DEFINITIONS EXPLICIT TAGS ::=
-/
def ResponderId.der : ResponderId → Node
  | .byName name => .cons (Tag.ctx 1) [name.der]
  | .byKey keyHash => .cons (Tag.ctx 2) [octetsDer keyHash]

/- RFC text (verbatim):
RFC 6960 B.1:
KeyHash ::= OCTET STRING -- SHA-1 hash of responder's public key
                         -- (i.e., the SHA-1 hash of the value of the
                         -- BIT STRING subjectPublicKey [excluding
                         -- the tag, length, and number of unused
                         -- bits] in the responder's certificate)

RFC 3174 1:
   This document specifies a Secure Hash Algorithm, SHA-1, for computing
   a condensed representation of a message or a data file.  When a
   message of any length < 2^64 bits is input, the SHA-1 produces a
   160-bit output called a message digest.  The message digest can then,
   for example, be input to a signature algorithm which generates or
   verifies the signature for the message.  Signing the message digest
   rather than the message often improves the efficiency of the process
   because the message digest is usually much smaller in size than the
   message.
-/
/-- A KeyHash is a SHA-1 output: 160 bits, 20 octets. -/
def KeyHashSyntax (keyHash : Bytes) : Prop := keyHash.length = 20

/- RFC text (verbatim):
RFC 6960 4.2.1:
   KeyHash ::= OCTET STRING -- SHA-1 hash of responder's public key
   (excluding the tag and length fields)

RFC 6960 B.1:
KeyHash ::= OCTET STRING -- SHA-1 hash of responder's public key
                         -- (i.e., the SHA-1 hash of the value of the
                         -- BIT STRING subjectPublicKey [excluding
                         -- the tag, length, and number of unused
                         -- bits] in the responder's certificate)
-/
/-- The KeyHash of a responder whose certificate carries `key`: SHA-1
(`sha1`, the hash function, an input) of the subjectPublicKey BIT STRING's
value, without its tag, length and number-of-unused-bits octet
(`bitContent` is that octet followed by the bits). -/
def keyHashOf (sha1 : Bytes → Bytes) (key : SubjectPublicKeyInfo) : Bytes :=
  sha1 ((bitContent key.subjectPublicKey).drop 1)

/- RFC text (verbatim):
RFC 6960 4.2.1:
   ResponderID ::= CHOICE {
      byName               [1] Name,
      byKey                [2] KeyHash }

   KeyHash ::= OCTET STRING -- SHA-1 hash of responder's public key
   (excluding the tag and length fields)
-/
def ResponderId.Syntax : ResponderId → Prop
  | .byName name => name.Syntax
  | .byKey keyHash => KeyHashSyntax keyHash

/- RFC text (verbatim):
RFC 6960 4.2.1:
   ResponseData ::= SEQUENCE {
      version              [0] EXPLICIT Version DEFAULT v1,
      responderID              ResponderID,
      producedAt               GeneralizedTime,
      responses                SEQUENCE OF SingleResponse,
      responseExtensions   [1] EXPLICIT Extensions OPTIONAL }

RFC 6960 4.2.2.3:
   o  the version of the response syntax, which MUST be v1 (value is 0)
      for this version of the basic response syntax;

X.690 11.5 (text in rfc-audit/itu-t-x690-202102.txt):
The encoding of a set value or sequence value shall not include an encoding for any component value which is equal to its
default value.
-/
/-- ResponseData. The version MUST be v1, its DEFAULT, which DER does not
encode, so the version field never appears. -/
structure ResponseData where
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
        responderID              ResponderID,
  -/
  responderId : ResponderId
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
        producedAt               GeneralizedTime,
  -/
  producedAt : DateTime
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
        responses                SEQUENCE OF SingleResponse,
  -/
  responses : List SingleResponse
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
        responseExtensions   [1] EXPLICIT Extensions OPTIONAL }
  -/
  responseExtensions : Option (List Extension)

/- RFC text (verbatim):
RFC 6960 4.2.1:
   ResponseData ::= SEQUENCE {
      version              [0] EXPLICIT Version DEFAULT v1,
      responderID              ResponderID,
      producedAt               GeneralizedTime,
      responses                SEQUENCE OF SingleResponse,
      responseExtensions   [1] EXPLICIT Extensions OPTIONAL }

RFC 6960 4.2.2.3:
   o  the version of the response syntax, which MUST be v1 (value is 0)
      for this version of the basic response syntax;
-/
def ResponseData.der (r : ResponseData) : Node :=
  seqDer ([r.responderId.der, generalizedTimeDer r.producedAt,
      seqDer (r.responses.map SingleResponse.der)] ++
    optDer r.responseExtensions (fun es => .cons (Tag.ctx 1) [extensionsDer es]))

/- RFC text (verbatim):
RFC 6960 4.2.1:
   ResponseData ::= SEQUENCE {
      version              [0] EXPLICIT Version DEFAULT v1,
      responderID              ResponderID,
      producedAt               GeneralizedTime,
      responses                SEQUENCE OF SingleResponse,
      responseExtensions   [1] EXPLICIT Extensions OPTIONAL }
-/
def ResponseData.Syntax (r : ResponseData) : Prop :=
  r.responderId.Syntax ∧ DateTime.Valid r.producedAt ∧ (∀ s ∈ r.responses, s.Syntax) ∧
  (∀ es, r.responseExtensions = some es → ExtensionsSyntax es)

/- RFC text (verbatim):
RFC 6960 4.2.1:
   The value for response SHALL be the DER encoding of
   BasicOCSPResponse.

   BasicOCSPResponse       ::= SEQUENCE {
      tbsResponseData      ResponseData,
      signatureAlgorithm   AlgorithmIdentifier,
      signature            BIT STRING,
      certs            [0] EXPLICIT SEQUENCE OF Certificate OPTIONAL }
-/
/-- BasicOCSPResponse. -/
structure BasicOcspResponse where
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
        tbsResponseData      ResponseData,
  -/
  tbsResponseData : ResponseData
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
        signatureAlgorithm   AlgorithmIdentifier,
  -/
  signatureAlgorithm : AlgorithmIdentifier
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
        signature            BIT STRING,
  -/
  signature : List Bool
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
        certs            [0] EXPLICIT SEQUENCE OF Certificate OPTIONAL }
  -/
  certs : Option (List Certificate)

/- RFC text (verbatim):
RFC 6960 4.2.1:
   BasicOCSPResponse       ::= SEQUENCE {
      tbsResponseData      ResponseData,
      signatureAlgorithm   AlgorithmIdentifier,
      signature            BIT STRING,
      certs            [0] EXPLICIT SEQUENCE OF Certificate OPTIONAL }
-/
def BasicOcspResponse.der (b : BasicOcspResponse) : Node :=
  seqDer ([b.tbsResponseData.der, b.signatureAlgorithm.der, bitsDer b.signature] ++
    optDer b.certs (fun cs => .cons (Tag.ctx 0) [seqDer (cs.map Certificate.der)]))

/- RFC text (verbatim):
RFC 6960 4.2.1:
   BasicOCSPResponse       ::= SEQUENCE {
      tbsResponseData      ResponseData,
      signatureAlgorithm   AlgorithmIdentifier,
      signature            BIT STRING,
      certs            [0] EXPLICIT SEQUENCE OF Certificate OPTIONAL }
-/
def BasicOcspResponse.Syntax (b : BasicOcspResponse) : Prop :=
  b.tbsResponseData.Syntax ∧ b.signatureAlgorithm.algorithm.valid ∧
  ∀ cs, b.certs = some cs → ∀ c ∈ cs, c.Syntax

/- RFC text (verbatim):
RFC 6960 4.2.1:
   The value for responseBytes consists of an OBJECT IDENTIFIER and a
   response syntax identified by that OID encoded as an OCTET STRING.

   ResponseBytes ::=       SEQUENCE {
       responseType   OBJECT IDENTIFIER,
       response       OCTET STRING }
-/
/-- ResponseBytes. -/
structure ResponseBytes where
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
         responseType   OBJECT IDENTIFIER,
  -/
  responseType : Oid
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
         response       OCTET STRING }
  -/
  response : Bytes

/- RFC text (verbatim):
RFC 6960 4.2.1:
   ResponseBytes ::=       SEQUENCE {
       responseType   OBJECT IDENTIFIER,
       response       OCTET STRING }
-/
def ResponseBytes.der (r : ResponseBytes) : Node :=
  seqDer [oidDer r.responseType, octetsDer r.response]

/- RFC text (verbatim):
RFC 6960 4.2.1:
   The value for responseBytes consists of an OBJECT IDENTIFIER and a
   response syntax identified by that OID encoded as an OCTET STRING.

RFC 6960 4.2.1:
   For a basic OCSP responder, responseType will be id-pkix-ocsp-basic.

RFC 6960 4.2.1:
   The value for response SHALL be the DER encoding of
   BasicOCSPResponse.
-/
/-- A valid responseType; for id-pkix-ocsp-basic the response OCTET STRING
holds exactly the DER encoding of a BasicOCSPResponse. The syntax of other
response types is defined by their OIDs, not by RFC 6960. -/
def ResponseBytes.Syntax (r : ResponseBytes) : Prop :=
  r.responseType.valid ∧
  (r.responseType = idPkixOcspBasic →
    ∃ b : BasicOcspResponse, b.Syntax ∧ b.der.IsDer held ∧ b.der.encode = r.response)

/- RFC text (verbatim):
RFC 6960 4.2.1:
   An OCSP response at a minimum consists of a responseStatus field
   indicating the processing status of the prior request.  If the value
   of responseStatus is one of the error conditions, the responseBytes
   field is not set.

   OCSPResponse ::= SEQUENCE {
      responseStatus         OCSPResponseStatus,
      responseBytes          [0] EXPLICIT ResponseBytes OPTIONAL }
-/
/-- OCSPResponse. `responseStatus` is the OCSPResponseStatus value. -/
structure OcspResponse where
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
        responseStatus         OCSPResponseStatus,
  -/
  responseStatus : Int
  /- RFC text (verbatim):
  RFC 6960 4.2.1:
        responseBytes          [0] EXPLICIT ResponseBytes OPTIONAL }
  -/
  responseBytes : Option ResponseBytes

/- RFC text (verbatim):
RFC 6960 4.2.1:
   OCSPResponse ::= SEQUENCE {
      responseStatus         OCSPResponseStatus,
      responseBytes          [0] EXPLICIT ResponseBytes OPTIONAL }
-/
def OcspResponse.der (r : OcspResponse) : Node :=
  seqDer ([.prim (Tag.univ 10) (intContent r.responseStatus)] ++
    optDer r.responseBytes (fun b => .cons (Tag.ctx 0) [b.der]))

/- RFC text (verbatim):
RFC 6960 4.2.1:
   An OCSP response at a minimum consists of a responseStatus field
   indicating the processing status of the prior request.  If the value
   of responseStatus is one of the error conditions, the responseBytes
   field is not set.

RFC 6960 4.2.1:
   OCSPResponseStatus ::= ENUMERATED {
       successful            (0),  -- Response has valid confirmations
       malformedRequest      (1),  -- Illegal confirmation request
       internalError         (2),  -- Internal error in issuer
       tryLater              (3),  -- Try again later
                                   -- (4) is not used
       sigRequired           (5),  -- Must sign the request
       unauthorized          (6)   -- Request unauthorized
   }
-/
/-- A defined status; an error status (every value but successful) has no
responseBytes. -/
def OcspResponse.Syntax (r : OcspResponse) : Prop :=
  ResponseStatusValue r.responseStatus ∧
  (r.responseStatus ≠ 0 → r.responseBytes = none) ∧
  ∀ b, r.responseBytes = some b → b.Syntax

/- RFC text (verbatim):
RFC 6066 8:
   An "ocsp_response" contains a complete, DER-encoded OCSP response
   (using the ASN.1 type OCSPResponse defined in [RFC2560]).  Only one
   OCSP response may be sent.

RFC 8446 4.4.2.1:
   Specifically, the body of the
   "status_request" extension from the server MUST be a
   CertificateStatus structure as defined in [RFC6066], which is
   interpreted as defined in [RFC6960].
-/
/-- `bytes` is exactly one complete DER OCSPResponse, nothing after it. -/
def OcspResponseDer (bytes : Bytes) : Prop :=
  ∃ r : OcspResponse, r.Syntax ∧ r.der.IsDer held ∧ r.der.encode = bytes

end X509Spec.Ocsp

end
