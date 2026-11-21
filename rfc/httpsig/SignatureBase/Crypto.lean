module

public import SignatureBase.Verification
public import CryptoSpec.Hmac
public import CryptoSpec.Rsa
public import CryptoSpec.Ecdsa
public import CryptoSpec.Ed25519

/-!
# The registered algorithms and signature creation

RFC 9421 §3.3 names `HTTP_SIGN` and `HTTP_VERIFY` and §§3.3.1–3.3.6 say which
cryptographic function each registered algorithm is. `Primitives` left the
functions open, and `Verifier.httpVerify` was not tied to them, so a verifier
whose `HTTP_VERIFY` accepted every signature met `verify`. This file fixes the
functions to the ones the RFC cites, as the crypto specification
(`core/verification/crypto-spec`) states them, and states what a verifier
that uses the registry owes (`Verifier.UsesRegistry`).

RFC 9421 §3.1 says "a signer MUST apply the following algorithm", and the
package had no rule for it. `Creates` states it.

| RFC section | Requirement | Definition |
| --- | --- | --- |
| 9421 §§3.3.1–3.3.6 | Each registered algorithm signs and verifies with the cited function. | `rfcPrimitives`, `registeredSign` |
| 9421 §3.2 step 8, §3.3 | HTTP_VERIFY is the algorithm's verification, on key material appropriate for it; `alg` values come from the registry. | `Verifier.UsesRegistry`, `keyFits` |
| 9421 §3.1 | The signer's creation time, covered components, signature base and HTTP_SIGN. | `Creates` |
| 9421 §§3.1, 4.1, 4.2 | The signature and its parameters are added to the message. | `withSignature` |
-/

@[expose] public section

namespace SignatureBase

open CryptoSpec

/- States no RFC rule: the same octets as the crypto specification writes them. -/
def toCrypto (bytes : List UInt8) : Wire.Bytes := bytes.map fun b => Wire.byte b.toNat

/- States no RFC rule: the same octets as this package writes them. -/
def ofCrypto (bytes : Wire.Bytes) : List UInt8 := bytes.map fun b => UInt8.ofNat b.val

/- RFC text (verbatim):
RFC 9421 3.3:
     For each verification method, HTTP_VERIFY takes as its input the
     regenerated signature base defined in Section 2.5 as a byte array
     (M), the verification key material (Kv), and the presented signature
     to be verified as a byte array (S), and outputs the verification
     result (V) as a Boolean:

     HTTP_VERIFY (M, Kv, S) -> V

RFC 9421 3.3.1:
     To verify using this algorithm, the verifier applies the RSASSA-PSS-
     VERIFY ((n, e), M, S) function [RFC8017] using the public key portion
     of the verification key material (n, e) and the signature base (M)
     recreated as described in Section 3.2.

RFC 9421 3.3.3:
     To sign and verify using this algorithm, the signer applies the HMAC
     function [RFC2104] with the shared signing key (K) and the signature
     base (text) (Section 2.5).

RFC 9421 3.3.4:
     To verify using this algorithm, the verifier applies the ECDSA
     signature algorithm defined in [FIPS186-5] using the public key
     portion of the verification key material and the signature base
     recreated as described in Section 3.2.

RFC 9421 3.3.6:
     To verify using this algorithm, the signer applies the Ed25519
     algorithm defined in Section 5.1.7 of [RFC8032] using the public key
     portion of the verification key material (A) and the signature base
     recreated as described in Section 3.2.
-/
/-- Verification key material for the registered algorithms: an RSA public
key (n, e), a shared HMAC key, an elliptic-curve public point in the
uncompressed SEC 1 form, or an Ed25519 public key A. -/
inductive KeyMaterial where
  | rsa (key : RsaPublicKey)
  | shared (secret : List UInt8)
  | ecdsa (point : Wire.Bytes)
  | ed25519 (publicKey : Wire.Bytes)

/- RFC text (verbatim):
RFC 9421 3.2:
     8.  If the key material is appropriate for the algorithm, apply the
         appropriate HTTP_VERIFY cryptographic verification algorithm to
         the signature, recalculated signature base, key material, and
         signature value.

RFC 9421 3.3:
     An HTTP message signature MUST use a cryptographic digital signature
     or MAC method that is appropriate for the key material, environment,
     and needs of the signer and verifier.
-/
/-- The kind of key material each registered algorithm takes. -/
def keyFits : RegisteredAlgorithm → KeyMaterial → Bool
  | .rsaPssSha512, .rsa _ | .rsaV15Sha256, .rsa _ => true
  | .hmacSha256, .shared _ => true
  | .ecdsaP256Sha256, .ecdsa _ | .ecdsaP384Sha384, .ecdsa _ => true
  | .ed25519, .ed25519 _ => true
  | _, _ => false

/- RFC text (verbatim):
RFC 9421 3.3.1:
     To verify using this algorithm, the verifier applies the RSASSA-PSS-
     VERIFY ((n, e), M, S) function [RFC8017] using the public key portion
     of the verification key material (n, e) and the signature base (M)
     recreated as described in Section 3.2.  The mask generation function
     is MGF1 as specified in [RFC8017] with a hash function of SHA-512
     [RFC6234].  The salt length (sLen) is 64 bytes.  The hash function
     (Hash) SHA-512 [RFC6234] is applied to the signature base to create
     the digest content to which the verification function is applied.

RFC 9421 3.3.2:
     To verify using this algorithm, the verifier applies the RSASSA-
     PKCS1-V1_5-VERIFY ((n, e), M, S) function [RFC8017] using the public
     key portion of the verification key material (n, e) and the signature
     base (M) recreated as described in Section 3.2.  The hash function
     SHA-256 [RFC6234] is applied to the signature base to create the
     digest content to which the verification function is applied.

RFC 9421 3.3.3:
     To sign and verify using this algorithm, the signer applies the HMAC
     function [RFC2104] with the shared signing key (K) and the signature
     base (text) (Section 2.5).  The hash function SHA-256 [RFC6234] is
     applied to the signature base to create the digest content to which
     the HMAC is applied, giving the signature result.

RFC 9421 3.3.4:
     To verify using this algorithm, the verifier applies the ECDSA
     signature algorithm defined in [FIPS186-5] using the public key
     portion of the verification key material and the signature base
     recreated as described in Section 3.2.  The hash function SHA-256
     [RFC6234] is applied to the signature base to create the digest
     content to which the signature verification function is applied (M).

RFC 9421 3.3.5:
     To verify using this algorithm, the verifier applies the ECDSA
     signature algorithm defined in [FIPS186-5] using the public key
     portion of the verification key material and the signature base
     recreated as described in Section 3.2.  The hash function SHA-384
     [RFC6234] is applied to the signature base to create the digest
     content to which the signature verification function is applied (M).

RFC 9421 3.3.6:
     To verify using this algorithm, the signer applies the Ed25519
     algorithm defined in Section 5.1.7 of [RFC8032] using the public key
     portion of the verification key material (A) and the signature base
     recreated as described in Section 3.2.  The signature base is taken
     as the input message (M) with no prehash function.  The signature to
     be verified is processed as the 64-octet concatenation of R and S as
     specified in Section 5.1.7 of [RFC8032].
-/
/-- The functions §§3.3.1–3.3.6 cite. RFC 8032 §5.1.7 lets the Ed25519
verifier check the cofactored or the cofactorless equation (`cofactored`).
On key material of another kind each verification is false (`keyFits`
keeps it from being used); HMAC's value there is never compared, since step 8
first asks whether the key is appropriate. -/
def rfcPrimitives (cofactored : Bool) : Primitives KeyMaterial where
  rsassaPssSha512 key base signature := match key with
    | .rsa key => rsaPssVerify sha512 sha512 64 key (toCrypto base) (toCrypto signature)
    | _ => false
  rsassaPkcs1Sha256 key base signature := match key with
    | .rsa key => rsaPkcs1Verify .sha256 key (toCrypto base) (toCrypto signature)
    | _ => false
  hmacSha256 key text := match key with
    | .shared secret => ofCrypto (hmac sha256 (toCrypto secret) (toCrypto text))
    | _ => []
  ecdsaP256Sha256 key base r s := match key with
    | .ecdsa point =>
      ecdsaVerifyDigest secp256r1 point (sha256Digest (toCrypto base)) (Wire.beBytes 32 r ++ Wire.beBytes 32 s)
    | _ => false
  ecdsaP384Sha384 key base r s := match key with
    | .ecdsa point =>
      ecdsaVerifyDigest secp384r1 point (sha384Digest (toCrypto base)) (Wire.beBytes 48 r ++ Wire.beBytes 48 s)
    | _ => false
  ed25519 key base signature := match key with
    | .ed25519 publicKey => ed25519Verify cofactored publicKey (toCrypto base) (toCrypto signature)
    | _ => false

/- RFC text (verbatim):
RFC 9421 3.2:
     8.  If the key material is appropriate for the algorithm, apply the
         appropriate HTTP_VERIFY cryptographic verification algorithm to
         the signature, recalculated signature base, key material, and
         signature value.  The HTTP_VERIFY primitive and several concrete
         algorithms are defined in Section 3.3.

RFC 9421 3.3:
     Which method to use can
     be communicated through the explicit algorithm (alg) signature
     parameter (Section 2.3), by reference to the key material, or through
     mutual agreement between the signer and verifier.  Signature
     algorithms selected using the alg parameter MUST use values from the
     "HTTP Signature Algorithms" registry (Section 6.2).
-/
/-- A verifier that uses the registered algorithms (`registered` says which of
its algorithms is which registry entry): for each, `HTTP_VERIFY` is the
function §3.3 cites, key material is appropriate only when it is of the
algorithm's kind, and an `alg` value selects the registry entry of that
name. -/
structure Verifier.UsesRegistry {Algorithm : Type} (verifier : Verifier KeyMaterial Algorithm)
    (registered : Algorithm → Option RegisteredAlgorithm) (cofactored : Bool) : Prop where
  httpVerify : ∀ algorithm entry, registered algorithm = some entry →
    verifier.httpVerify algorithm = registeredVerify (rfcPrimitives cofactored) entry
  appropriate : ∀ algorithm entry key, registered algorithm = some entry →
    verifier.appropriate key algorithm = true → keyFits entry key = true
  registry : ∀ value algorithm, verifier.registry value = some algorithm →
    registered algorithm = initialRegistry value

/- RFC text (verbatim):
RFC 9421 3.3:
     For each signing method, HTTP_SIGN takes as its input the signature
     base defined in Section 2.5 as a byte array (M) and the signing key
     material (Ks), and outputs the resultant signature as a byte array
     (S):

     HTTP_SIGN (M, Ks)  ->  S

RFC 9421 3.1:
     1.  The signer chooses an HTTP signature algorithm and key material
         for signing from the set of potential signing algorithms.  The
         set of potential algorithms is determined by the application and
         is out of scope for this document.  The signer MUST choose key
         material that is appropriate for the signature's algorithm and
         that conforms to any requirements defined by the algorithm, such
         as key size or format.
-/
/-- Signing key material for the registered algorithms: an RSA private key,
a shared HMAC key, an elliptic-curve private scalar, or an Ed25519 private
key. -/
inductive SigningKey where
  | rsa (key : RsaPrivateKey)
  | shared (secret : List UInt8)
  | ecdsa (scalar : Wire.Bytes)
  | ed25519 (privateKey : Wire.Bytes)

/- RFC text (verbatim):
RFC 9421 3.3.1:
     To sign using this algorithm, the signer applies the RSASSA-PSS-SIGN
     (K, M) function defined in [RFC8017] with the signer's private
     signing key (K) and the signature base (M) (Section 2.5).  The mask
     generation function is MGF1 as specified in [RFC8017] with a hash
     function of SHA-512 [RFC6234].  The salt length (sLen) is 64 bytes.
     The hash function (Hash) SHA-512 [RFC6234] is applied to the
     signature base to create the digest content to which the digital
     signature is applied.  The resulting signed content byte array (S) is
     the HTTP message signature output used in Section 3.1.

RFC 9421 3.3.2:
     To sign using this algorithm, the signer applies the RSASSA-
     PKCS1-V1_5-SIGN (K, M) function defined in [RFC8017] with the
     signer's private signing key (K) and the signature base (M)
     (Section 2.5).  The hash SHA-256 [RFC6234] is applied to the
     signature base to create the digest content to which the digital
     signature is applied.  The resulting signed content byte array (S) is
     the HTTP message signature output used in Section 3.1.

RFC 9421 3.3.3:
     To sign and verify using this algorithm, the signer applies the HMAC
     function [RFC2104] with the shared signing key (K) and the signature
     base (text) (Section 2.5).  The hash function SHA-256 [RFC6234] is
     applied to the signature base to create the digest content to which
     the HMAC is applied, giving the signature result.

     For signing, the resulting value is the HTTP message signature output
     used in Section 3.1.

RFC 9421 3.3.4:
     To sign using this algorithm, the signer applies the ECDSA signature
     algorithm defined in [FIPS186-5] using curve P-256 with the signer's
     private signing key and the signature base (Section 2.5).  The hash
     SHA-256 [RFC6234] is applied to the signature base to create the
     digest content to which the digital signature is applied (M).  The
     signature algorithm returns two integer values: r and s.  These are
     both encoded as big-endian unsigned integers, zero-padded to 32
     octets each.  These encoded values are concatenated into a single
     64-octet array consisting of the encoded value of r followed by the
     encoded value of s.  The resulting concatenation of (r, s) is a byte
     array of the HTTP message signature output used in Section 3.1.

RFC 9421 3.3.5:
     To sign using this algorithm, the signer applies the ECDSA signature
     algorithm defined in [FIPS186-5] using curve P-384 with the signer's
     private signing key and the signature base (Section 2.5).  The hash
     SHA-384 [RFC6234] is applied to the signature base to create the
     digest content to which the digital signature is applied (M).  The
     signature algorithm returns two integer values: r and s.  These are
     both encoded as big-endian unsigned integers, zero-padded to 48
     octets each.  These encoded values are concatenated into a single
     96-octet array consisting of the encoded value of r followed by the
     encoded value of s.

RFC 9421 3.3.6:
     To sign using this algorithm, the signer applies the Ed25519
     algorithm defined in Section 5.1.6 of [RFC8032] with the signer's
     private signing key and the signature base (Section 2.5).  The
     signature base is taken as the input message (M) with no prehash
     function.  The signature is a 64-octet concatenation of R and S as
     specified in Section 5.1.6 of [RFC8032], and this is taken as a byte
     array for the HTTP message signature output used in Section 3.1.
-/
/-- `HTTP_SIGN (M, Ks) -> S` for each registered algorithm. RSASSA-PSS takes
its salt and ECDSA its per-message secret k from `random`; the others ignore
it. `none` when the key material is not of the algorithm's kind (step 1) or
the cited function refuses. -/
def registeredSign : RegisteredAlgorithm → List UInt8 → SigningKey → Wire.Bytes →
    Option (List UInt8)
  | .rsaPssSha512, base, .rsa key, salt => (rsaPssSign sha512 64 key (toCrypto base) salt).map ofCrypto
  | .rsaV15Sha256, base, .rsa key, _ => (rsaPkcs1Sign .sha256 key (toCrypto base)).map ofCrypto
  | .hmacSha256, base, .shared secret, _ => some (ofCrypto (hmac sha256 (toCrypto secret) (toCrypto base)))
  | .ecdsaP256Sha256, base, .ecdsa scalar, k =>
    (ecdsaSignDigest secp256r1 scalar (sha256Digest (toCrypto base)) k).map ofCrypto
  | .ecdsaP384Sha384, base, .ecdsa scalar, k =>
    (ecdsaSignDigest secp384r1 scalar (sha384Digest (toCrypto base)) k).map ofCrypto
  | .ed25519, base, .ed25519 privateKey, _ => some (ofCrypto (ed25519Sign privateKey (toCrypto base)))
  | _, _, _, _ => none

/- RFC text (verbatim):
RFC 9421 2.3:
     created:  Creation time as a UNIX timestamp value of type Integer.
        Sub-second precision is not supported.  The inclusion of this
        parameter is RECOMMENDED.
-/
/-- The `created` signature parameter, when present. -/
def createdTime (input : Input) : Option Int :=
  match input.metadata.find? (fun parameter => parameter.1 == "created") with
  | some (_, .integer time) => some time
  | _ => none

/- RFC text (verbatim):
RFC 9421 3.1:
     Creation of an HTTP message signature is a process that takes as its
     input the signature context (including the target message) and the
     requirements for the application.  The output is a signature value
     and set of signature parameters that can be communicated to the
     verifier by adding them to the message.

     In order to create a signature, a signer MUST apply the following
     algorithm:

     1.  The signer chooses an HTTP signature algorithm and key material
         for signing from the set of potential signing algorithms.  The
         set of potential algorithms is determined by the application and
         is out of scope for this document.  The signer MUST choose key
         material that is appropriate for the signature's algorithm and
         that conforms to any requirements defined by the algorithm, such
         as key size or format.  The mechanism by which the signer chooses
         the algorithm and key material is out of scope for this document.

     2.  The signer sets the signature's creation time to the current
         time.

     4.  The signer creates an ordered set of component identifiers
         representing the message components to be covered by the
         signature and attaches signature metadata parameters to this set.
         The serialized value of this set is later used as the value of
         the Signature-Input field as described in Section 4.1.

         *  Each covered component identifier MUST be either (1) an HTTP
            field (Section 2.1) in the signature context or (2) a derived
            component listed in Section 2.2 or in the "HTTP Signature
            Derived Component Names" registry.

         *  The @signature-params derived component identifier MUST NOT be
            present in the list of covered component identifiers.

     5.  The signer creates the signature base using these parameters and
         the signature base creation algorithm (Section 2.5).

     6.  The signer uses the HTTP_SIGN primitive function to sign the
         signature base with the chosen signing algorithm using the key
         material chosen by the signer.  The HTTP_SIGN primitive and
         several concrete applications of signing algorithms are defined
         in Section 3.3.

     7.  The byte array output of the signature function is the HTTP
         message signature output value to be included in the Signature
         field as defined in Section 4.2.

RFC 9421 2.3:
     alg:  The HTTP message signature algorithm from the "HTTP Signature
        Algorithms" registry, as a String value.
-/
/-- RFC 9421 §3.1 for the registered algorithms: `signature` is what a signer
that applies the algorithm at time `now` produces over `input` in `context`
with `algorithm`, `key` and the random input `random`. Step 2: a `created`
parameter is the current time. Step 4: the covered components resolve in the
context (otherwise the base cannot be built), and `@signature-params` is not
among them (`validateInput`, inside `signatureBase`). An `alg` parameter
names the algorithm used. Steps 5 to 7: the signature is HTTP_SIGN over the
signature base. The `expires` time of step 3 is the application's. -/
structure Creates (fields : StructuredFields) (now : Int) (context : Context)
    (algorithm : RegisteredAlgorithm) (key : SigningKey) (random : Wire.Bytes)
    (input : Input) (signature : List UInt8) : Prop where
  created : ∀ time, createdTime input = some time → time = now
  alg : ∀ value, explicitAlgorithm input = some value → value = algorithm.name
  signed : ∃ base, signatureBase fields context input = .ok base ∧
    registeredSign algorithm (baseOctets base) key random = some signature

/- RFC text (verbatim):
RFC 9421 4.1:
     The Signature-Input field is a Dictionary Structured Field (defined
     in Section 3.2 of [STRUCTURED-FIELDS]) containing the metadata for
     one or more message signatures generated from components within the
     HTTP message.  Each member describes a single message signature.
     The member's key is the label that uniquely identifies the message
     signature within the HTTP message.  The member's value is the covered
     components ordered set serialized as an Inner List, including all
     signature metadata parameters identified by the label.

RFC 9421 4.2:
     The Signature field is a Dictionary Structured Field (defined in
     Section 3.2 of [STRUCTURED-FIELDS]) containing one or more message
     signatures generated from the signature context of the target
     message.  The member's key is the label that uniquely identifies the
     message signature within the HTTP message.  The member's value is a
     Byte Sequence containing the signature value for the message
     signature identified by the label.
-/
/-- The target message with one signature added as header fields
(§§4.1–4.2). -/
def withSignature (message : Message) (label : String) (input : Input) (signature : List UInt8) :
    Message :=
  { message with headers := message.headers ++
      [("Signature-Input", (renderSignatureInput [(label, input)]).toList.map fun c => UInt8.ofNat c.toNat),
       ("Signature", (renderSignature [(label, signature)]).toList.map fun c => UInt8.ofNat c.toNat)] }

end SignatureBase
