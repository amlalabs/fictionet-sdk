import Tls.Spec.SchemeKeys
import X509.Spec.Algorithms

section
namespace Tls

/-! ### §4.2.3, §4.4.3 Signature verification by the reference algorithms -/

/- RFC text (verbatim):
RFC 8446 4.2.3:
   RSASSA-PKCS1-v1_5 algorithms:  Indicates a signature algorithm using
      RSASSA-PKCS1-v1_5 [RFC8017] with the corresponding hash algorithm
      as defined in [SHS].

   ECDSA algorithms:  Indicates a signature algorithm using ECDSA
      [ECDSA], the corresponding curve as defined in ANSI X9.62 [ECDSA]
      and FIPS 186-4 [DSS], and the corresponding hash algorithm as
      defined in [SHS].
-/
/-- The hash function of each digest, as the X.509 algorithm RFCs name it. -/
def SignatureHash.digest : SignatureHash → X509Spec.Algorithms.DigestAlgorithm
  | .sha1 => .sha1
  | .sha256 => .sha256
  | .sha384 => .sha384
  | .sha512 => .sha512

/- RFC text (verbatim):
RFC 8446 4.2.3:
   RSASSA-PKCS1-v1_5 algorithms:  Indicates a signature algorithm using
      RSASSA-PKCS1-v1_5 [RFC8017] with the corresponding hash algorithm
      as defined in [SHS].

   ECDSA algorithms:  Indicates a signature algorithm using ECDSA
      [ECDSA], the corresponding curve as defined in ANSI X9.62 [ECDSA]
      and FIPS 186-4 [DSS], and the corresponding hash algorithm as
      defined in [SHS].  The signature is represented as a DER-encoded
      [X690] ECDSA-Sig-Value structure.

   RSASSA-PSS RSAE algorithms:  Indicates a signature algorithm using
      RSASSA-PSS [RFC8017] with mask generation function 1.  The digest
      used in the mask generation function and the digest being signed
      are both the corresponding hash algorithm as defined in [SHS].
      The length of the Salt MUST be equal to the length of the output
      of the digest algorithm.

   EdDSA algorithms:  Indicates a signature algorithm using EdDSA as
      defined in [RFC8032] or its successors.  Note that these
      correspond to the "PureEdDSA" algorithms and not the "prehash"
      variants.

   RSASSA-PSS PSS algorithms:  Indicates a signature algorithm using
      RSASSA-PSS [RFC8017] with mask generation function 1.  The digest
      used in the mask generation function and the digest being signed
      are both the corresponding hash algorithm as defined in [SHS].
      The length of the Salt MUST be equal to the length of the digest
      algorithm.
-/
/-- The signature algorithm each scheme names: PKCS #1 v1.5 or RSASSA-PSS
with MGF1, both digests the scheme's and a salt of the digest's length;
ECDSA with the scheme's hash; pure Ed25519 or Ed448. -/
def SignatureParameters.algorithm : SignatureParameters → X509Spec.Algorithms.SignatureAlgorithm
  | .pkcs1 h => .rsaPkcs1 h.digest
  | .pss h _ => .rsaPss ⟨h.digest, h.digest, h.length⟩
  | .ecdsa h _ => .ecdsa h.digest
  | .ed25519 => .ed25519
  | .ed448 => .ed448

/- RFC text (verbatim):
RFC 8446 4.2.3:
   RSASSA-PSS PSS algorithms:  Indicates a signature algorithm using
      RSASSA-PSS [RFC8017] with mask generation function 1.  The digest
      used in the mask generation function and the digest being signed
      are both the corresponding hash algorithm as defined in [SHS].
      The length of the Salt MUST be equal to the length of the digest
      algorithm.  If the public key is carried in an X.509 certificate,
      it MUST use the RSASSA-PSS OID [RFC5756].

RFC 4055 1.2:
   When a certificate conveys an RSA public key with the id-RSASSA-PSS
   object identifier, the certificate user MUST only use the certified
   RSA public key for RSASSA-PSS operations, and, if RSASSA-PSS-params
   is present, the certificate user MUST perform those operations using
   the one-way hash function, mask generation function, and trailer
   field identified in the subject public key algorithm identifier
   parameters within the certificate.

RFC 4055 3.3:
   3.  The key is identified by the id-RSASSA-PSS signature algorithm
       identifier and the parameters are present.  In this case all
       parameters in the signature structure algorithm identifier MUST
       match the parameters in the key structure algorithm identifier
       except the saltLength field.  The saltLength field in the
       signature parameters MUST be greater or equal to that in the key
       parameters field.
-/
/-- An id-RSASSA-PSS key fits an rsa_pss_pss scheme with digest `hash`:
absent parameters, or RSASSA-PSS-params naming that digest for the hash
and for MGF1 and a salt length no greater than the scheme's. -/
def PssKeyParametersFit (hash : SignatureHash) (key : X509Spec.SubjectPublicKeyInfo) : Prop :=
  ∀ parameters, key.algorithm.parameters = some parameters →
    ∃ p : X509Spec.Algorithms.PssParams, p.Encodes parameters ∧ p.hash = hash.digest ∧
      p.mgfHash = hash.digest ∧ p.saltLength ≤ hash.length

/- RFC text (verbatim):
RFC 4055 1.2:
   When a certificate conveys an RSA public key with the id-RSASSA-PSS
   object identifier, the certificate user MUST only use the certified
   RSA public key for RSASSA-PSS operations, and, if RSASSA-PSS-params
   is present, the certificate user MUST perform those operations using
   the one-way hash function, mask generation function, and trailer
   field identified in the subject public key algorithm identifier
   parameters within the certificate.
-/
/-- §4.2.3 with RFC 4055: the key parameters a scheme requires. Only the
RSASSA-PSS PSS schemes have a rule (`PssKeyParametersFit`). -/
def SchemeKeyParameters (scheme : UInt16) (key : X509Spec.SubjectPublicKeyInfo) : Prop :=
  match signatureParameters scheme with
  | some (.pss h true) => PssKeyParametersFit h key
  | _ => True

/- RFC text (verbatim):
RFC 8032 5.1.7:
   3.  Check the group equation [8][S]B = [8]R + [8][k]A'.  It's
       sufficient, but not required, to instead check [S]B = R + [k]A'.

RFC 8032 5.2.7:
   3.  Check the group equation [4][S]B = [4]R + [4][k]A'.  It's
       sufficient, but not required, to instead check [S]B = R + [k]A'.

RFC 5480 2.2:
   Implementations of Elliptic Curve Cryptography according to this
   document MUST support the uncompressed form and MAY support the
   compressed form of the ECC public key.

RFC 8446 4.2.3:
      private_use(0xFE00..0xFFFF),
-/
/-- The verifier: the choices RFC 8032 and RFC 5480 leave to it, and the
verification of private and future schemes, which no RFC here defines. -/
structure SignaturePrimitives where
  choices : X509Spec.Algorithms.VerifierChoices
  other : Bytes → UInt16 → Bytes → Bytes → Prop

/- RFC text (verbatim):
RFC 8446 4.4.3:
   The algorithm field specifies the signature algorithm used (see
   Section 4.2.3 for the definition of this type).  The signature is a
   digital signature using that algorithm.

RFC 8446 4.2.3:
   Each SignatureScheme value lists a single signature algorithm that
   the client is willing to verify.  The values are indicated in
   descending order of preference.  Note that a signature algorithm
   takes as input an arbitrary-length message, rather than a digest.
   Algorithms which traditionally act on a digest should be defined in
   TLS to first hash the input with a specified hash algorithm and then
   proceed as usual.
-/
/-- §4.2.3, §4.4.3: the signature on `content` with the scheme verifies
under the public key of the entry `cert`. For every scheme of §4.2.3 it is
the reference algorithm's verdict (`X509Spec.Algorithms.ReferenceAccepts`)
under the entry's key, which is of the kind the scheme is defined for
(`SchemeKey`) and fits the algorithm (`X509Spec.Algorithms.KeyFits`, which
holds an id-RSASSA-PSS key to its parameters); an ECDSA signature is a DER
ECDSA-Sig-Value. A private or future scheme is verified by `other`. -/
def TlsSignatureVerifies (p : SignaturePrimitives) (cert : Bytes) (scheme : UInt16)
    (content signature : Bytes) : Prop :=
  match signatureParameters scheme with
  | some params => ∃ key k, EntryKey cert key ∧ SchemeKey scheme key ∧
      X509Spec.Algorithms.PublicKey.Of key k ∧ X509Spec.Algorithms.KeyFits params.algorithm k ∧
      (∀ h curve, params = .ecdsa h curve → EcdsaSignatureDer signature) ∧
      X509Spec.Algorithms.ReferenceAccepts p.choices params.algorithm k content signature
  | none => ¬ Sig.IsUnallocatedLegacyPair scheme ∧ p.other cert scheme content signature

end Tls
end
