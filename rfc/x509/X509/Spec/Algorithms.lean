import X509.Spec.Algorithms.Part1

section

namespace X509Spec.Algorithms

open Classical

/- No RFC rule: the key-to-algorithm relation; each constructor has its RFC text -/
/-- `spki` carries the public key `k`. -/
inductive PublicKey.Of : SubjectPublicKeyInfo → PublicKey → Prop where
  /- RFC text (verbatim):
  RFC 3279 2.3.1:
     The rsaEncryption OID is intended to be used in the algorithm field
     of a value of type AlgorithmIdentifier.  The parameters field MUST
     have ASN.1 type NULL for this algorithm identifier.

  RFC 4055 1.2:
     The rsaEncryption object identifier continues to identify the subject
     public key when the RSA private key owner does not wish to limit the
     use of the public key exclusively to either RSASSA-PSS or RSAES-OAEP.
     In this case, the rsaEncryption object identifier MUST be used in the
     algorithm field within the subject public key information, and the
     parameters field MUST contain NULL.

  RFC 8017 3.1:
           n        the RSA modulus, a positive integer
           e        the RSA public exponent, a positive integer
  -/
  | rsa (n e : Nat) (positive : 0 < n ∧ 0 < e) :
      PublicKey.Of ⟨⟨oidRsaEncryption, some nullDer⟩, rsaPublicKeyBits n e⟩ (.rsa n e)
  /- RFC text (verbatim):
  RFC 4055 1.2:
     When the RSA private key owner wishes to limit the use of the public
     key exclusively to RSASSA-PSS, then the id-RSASSA-PSS object
     identifier MUST be used in the algorithm field within the subject
     public key information, and, if present, the parameters field MUST
     contain RSASSA-PSS-params.  The id-RSASSA-PSS object identifier value
     and the RSASSA-PSS-params syntax are fully described in Section 3.

  RFC 4055 3.1:
     The parameters may be
     either absent or present when used as subject public key information.
  -/
  | rsaPss (n e : Nat) (positive : 0 < n ∧ 0 < e) (parameters : Option Node)
      (params : Option PssParams)
      (encodes : (parameters = none ∧ params = none) ∨
        ∃ d p, parameters = some d ∧ params = some p ∧ p.Encodes d) :
      PublicKey.Of ⟨⟨oidRsassaPss, parameters⟩, rsaPublicKeyBits n e⟩ (.rsaPss n e params)
  /- RFC text (verbatim):
  RFC 3279 2.3.2:
     The id-dsa algorithm syntax includes optional domain parameters.
     These parameters are commonly referred to as p, q, and g.  When
     omitted, the parameters component MUST be omitted entirely.  That is,
     the AlgorithmIdentifier MUST be a SEQUENCE of one component: the
     OBJECT IDENTIFIER id-dsa.

     If the DSA domain parameters are present in the subjectPublicKeyInfo
     AlgorithmIdentifier, the parameters are included using the following
     ASN.1 structure:

        Dss-Parms  ::=  SEQUENCE  {
            p             INTEGER,
            q             INTEGER,
            g             INTEGER  }

     The DSA public key MUST be ASN.1 DER encoded as an INTEGER; this
     encoding shall be used as the contents (i.e., the value) of the
     subjectPublicKey component (a BIT STRING) of the SubjectPublicKeyInfo
     data element.

        DSAPublicKey ::= INTEGER -- public key, Y
  -/
  | dsa (y : Nat) (parameters : Option Node)
      (domain : parameters = none ∨ ∃ p q g : Int, parameters = some (seqDer [intDer p, intDer q, intDer g])) :
      PublicKey.Of ⟨⟨oidDsa, parameters⟩, octetBits (intDer y).encode⟩ (.dsa y)
  /- RFC text (verbatim):
  RFC 5480 2.1.1:
     The parameter for id-ecPublicKey is as follows and MUST always be
     present:

       ECParameters ::= CHOICE {
         namedCurve         OBJECT IDENTIFIER
         -- implicitCurve   NULL
         -- specifiedCurve  SpecifiedECDomain
       }
         -- implicitCurve and specifiedCurve MUST NOT be used in PKIX.

     The AlgorithmIdentifier within SubjectPublicKeyInfo is the only place
     within a certificate where the elliptic curve domain parameters may
     be located.  If the elliptic curve domain parameters are not present,
     then clients MUST reject the certificate.

  RFC 5480 2.2:
     The subjectPublicKey from SubjectPublicKeyInfo is the ECC public key.
     ECC public keys have the following syntax:

       ECPoint ::= OCTET STRING

     Implementations of Elliptic Curve Cryptography according to this
     document MUST support the uncompressed form and MAY support the
     compressed form of the ECC public key.  The hybrid form of the ECC
     public key from [X9.62] MUST NOT be used.

        o The first octet of the OCTET STRING indicates whether the key is
          compressed or uncompressed.  The uncompressed form is indicated
          by 0x04 and the compressed form is indicated by either 0x02 or
          0x03 (see 2.3.3 in [SEC1]).  The public key MUST be rejected if
          any other value is included in the first octet.
  -/
  | ec (curve : Oid) (point : Bytes) (valid : curve.valid)
      (form : point.head? = some 2 ∨ point.head? = some 3 ∨ point.head? = some 4) :
      PublicKey.Of ⟨⟨oidEcPublicKey, some (oidDer curve)⟩, octetBits point⟩ (.ec curve point)
  /- RFC text (verbatim):
  RFC 8410 3:
     In this document, we define four new OIDs for identifying the
     different curve/algorithm pairs: the curves being curve25519 and
     curve448 and the algorithms being ECDH and EdDSA in pure mode.  For
     all of the OIDs, the parameters MUST be absent.

  RFC 8410 4:
     o  subjectPublicKey contains the byte stream of the public key.  The
        algorithms defined in this document always encode the public key
        as an exact multiple of 8 bits.
  -/
  | ed25519 (key : Bytes) : PublicKey.Of ⟨⟨oidEd25519, none⟩, octetBits key⟩ (.ed25519 key)
  /- RFC text (verbatim):
  RFC 8410 3:
     In this document, we define four new OIDs for identifying the
     different curve/algorithm pairs: the curves being curve25519 and
     curve448 and the algorithms being ECDH and EdDSA in pure mode.  For
     all of the OIDs, the parameters MUST be absent.

  RFC 8410 4:
     o  subjectPublicKey contains the byte stream of the public key.  The
        algorithms defined in this document always encode the public key
        as an exact multiple of 8 bits.
  -/
  | ed448 (key : Bytes) : PublicKey.Of ⟨⟨oidEd448, none⟩, octetBits key⟩ (.ed448 key)

/-! ## Which key each algorithm verifies with -/

/- RFC text (verbatim):
RFC 4055 1.2:
   When a certificate conveys an RSA public key with the id-RSASSA-PSS
   object identifier, the certificate user MUST only use the certified
   RSA public key for RSASSA-PSS operations, and, if RSASSA-PSS-params
   is present, the certificate user MUST perform those operations using
   the one-way hash function, mask generation function, and trailer
   field identified in the subject public key algorithm identifier
   parameters within the certificate.

RFC 4055 3.3:
   Three possible parameter validation scenarios exist for RSASSA-PSS
   signature values.

   1.  The key is identified by the rsaEncryption algorithm identifier.
       In this case no parameter validation is needed.

   2.  The key is identified by the id-RSASSA-PSS signature algorithm
       identifier, but the parameters field is absent.  In this case no
       parameter validation is needed.

   3.  The key is identified by the id-RSASSA-PSS signature algorithm
       identifier and the parameters are present.  In this case all
       parameters in the signature structure algorithm identifier MUST
       match the parameters in the key structure algorithm identifier
       except the saltLength field.  The saltLength field in the
       signature parameters MUST be greater or equal to that in the key
       parameters field.

RFC 3279 2.2.2:
   The DSA parameters in the subjectPublicKeyInfo field of the
   certificate of the issuer SHALL apply to the verification of the
   signature.

RFC 3279 2.2.3:
   The elliptic curve parameters in the subjectPublicKeyInfo field of
   the certificate of the issuer SHALL apply to the verification of the
   signature.

RFC 8410 3:
   The same algorithm identifiers are used for identifying a public key,
   a private key, and a signature (for the two EdDSA related OIDs).
-/
/-- The signature algorithm `s` can be verified with the key `k`. -/
def KeyFits : SignatureAlgorithm → PublicKey → Prop
  | .rsaPkcs1 _, .rsa _ _ => True
  | .rsaPss _, .rsa _ _ => True
  | .rsaPss _, .rsaPss _ _ none => True
  | .rsaPss p, .rsaPss _ _ (some kp) =>
      p.hash = kp.hash ∧ p.mgfHash = kp.mgfHash ∧ kp.saltLength ≤ p.saltLength
  | .dsa _, .dsa _ => True
  | .ecdsa _, .ec _ _ => True
  | .ed25519, .ed25519 _ => True
  | .ed448, .ed448 _ => True
  | _, _ => False

/-! ## Verification by the reference algorithms -/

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
-/
/-- The choices the RFCs leave to a verifier. -/
structure VerifierChoices where
  /-- RFC 8032 5.1.7 step 3: the cofactored group equation for Ed25519. -/
  ed25519Cofactored : Bool
  /-- RFC 8032 5.2.7 step 3: the cofactored group equation for Ed448. -/
  ed448Cofactored : Bool
  /-- RFC 5480 2.2: compressed ECC public keys are supported. -/
  compressedPoints : Bool
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 8017 3.1:
         n        the RSA modulus, a positive integer
         e        the RSA public exponent, a positive integer
-/
/-- The RSA public key (n, e) as the crypto specification takes it:
big-endian octets, as few as hold the value. -/
def rsaKey (n e : Nat) : CryptoSpec.RsaPublicKey :=
  ⟨Wire.beBytes ((CryptoSpec.bitLength n + 7) / 8) n, Wire.beBytes ((CryptoSpec.bitLength e + 7) / 8) e⟩

/- RFC text (verbatim):
RFC 5480 2.1.1.1:
   The namedCurve field in ECParameters uses object identifiers to name
   well-known curves.  This document publishes curve identifiers for the
   fifteen NIST-recommended curves [FIPS186-3].  Other documents can
   publish other name curve identifiers.
-/
/-- The named curves with an ECDSA reference in the crypto specification. -/
def ecdsaCurve (curve : Oid) : Option CryptoSpec.NistCurve :=
  if curve = oidSecp256r1 then some CryptoSpec.secp256r1
  else if curve = oidSecp384r1 then some CryptoSpec.secp384r1
  else if curve = oidSecp521r1 then some CryptoSpec.secp521r1
  else none

/- RFC text (verbatim):
RFC 5480 2.2:
      o The first octet of the OCTET STRING indicates whether the key is
        compressed or uncompressed.  The uncompressed form is indicated
        by 0x04 and the compressed form is indicated by either 0x02 or
        0x03 (see 2.3.3 in [SEC1]).  The public key MUST be rejected if
        any other value is included in the first octet.

SEC 1 2.3.4 (not an RFC; RFC 5480 2.2 names it):
  2. If M has length d(log2 q)/8e + 1 octets, proceed as follows:

        2.1. Parse M = Y k X as a single octet Y followed by d(log2 q)/8e octets X.
        2.2. Convert X to a field element xP of Fq using the conversion routine specified in Sec-
             tion 2.3.6. Output “invalid” and stop if the routine outputs “invalid”.
        2.3. If Y = 0216 , set ỹP = 0, and if Y = 0316 , set ỹP = 1. Otherwise output “invalid” and
             stop.
        2.4. Derive from xP and ỹP an elliptic curve point P = (xP , yP ), where:
          2.4.1. If q = p is an odd prime, compute the field element α ≡ x3P + axP + b (mod p), and
                 compute a square root β of α modulo p. Output “invalid” and stop if there are
                 no square roots of α modulo p, otherwise set yP = β if β ≡ ỹP (mod 2), and set
                 yP = p − β if β 6≡ ỹP (mod 2).
-/
/-- The ECPoint as the uncompressed point the ECDSA reference takes: an
uncompressed point as it is (the reference checks it), a compressed point
decompressed when the verifier supports the form, anything else none
("invalid"). For secp256r1, secp384r1 and secp521r1, p ≡ 3 (mod 4), so
α^((p+1)/4) is a square root of α when one exists. -/
def ecPoint (compressed : Bool) (c : CryptoSpec.NistCurve) (point : Bytes) : Option Wire.Bytes :=
  match point with
  | [] => none
  | t :: rest =>
    if t = 4 then some (toWire point)
    else if compressed = true ∧ (t = 2 ∨ t = 3) ∧ rest.length = c.coordLen then
      let x := Wire.beNat (toWire rest)
      if c.p ≤ x then none
      else
        let alpha := (x * x % c.p * x + (c.p - 3) * x + c.b) % c.p
        let beta := CryptoSpec.powMod c.p 528 alpha ((c.p + 1) / 4)
        if beta * beta % c.p ≠ alpha then none
        else
          let y := if beta % 2 = t.toNat - 2 then beta else (c.p - beta) % c.p
          some (Wire.byte 4 :: Wire.beBytes c.coordLen x ++ Wire.beBytes c.coordLen y)
    else none

/- RFC text (verbatim):
RFC 3279 2.2.3:
   When signing, the ECDSA algorithm generates two values.  These values
   are commonly referred to as r and s.  To easily transfer these two
   values as one signature, they MUST be ASN.1 encoded using the
   following ASN.1 structure:

      Ecdsa-Sig-Value  ::=  SEQUENCE  {
           r     INTEGER,
           s     INTEGER  }

RFC 5758 3.2:
   Encoding rules for ECDSA signature values are specified in RFC 3279
   [RFC3279], Section 2.2.3, and RFC 5480 [RFC5480].
-/
/-- The signature octets are the DER Ecdsa-Sig-Value (r, s), and `raw` is
r || s as the ECDSA reference takes it, each the length of n. A value too
large for that length is out of the reference's range [1, n-1] and has no
`raw`. -/
def EcdsaSigValue (c : CryptoSpec.NistCurve) (sig : Bytes) (raw : Wire.Bytes) : Prop :=
  ∃ r s : Nat, sig = (seqDer [intDer r, intDer s]).encode ∧
    r < 256 ^ c.orderLen ∧ s < 256 ^ c.orderLen ∧
    raw = Wire.beBytes c.orderLen r ++ Wire.beBytes c.orderLen s

/- No RFC rule: which algorithm and key pairs have a reference algorithm in the crypto specification -/
def Referenced : SignatureAlgorithm → PublicKey → Prop
  | .rsaPkcs1 h, .rsa _ _ => h.reference.isSome
  | .rsaPss p, .rsa _ _ => p.hash.reference.isSome ∧ p.mgfHash.reference.isSome
  | .rsaPss p, .rsaPss _ _ _ => p.hash.reference.isSome ∧ p.mgfHash.reference.isSome
  | .ecdsa h, .ec curve _ => h.reference.isSome ∧ (ecdsaCurve curve).isSome
  | .ed25519, .ed25519 _ => True
  | .ed448, .ed448 _ => True
  | _, _ => False

/- RFC text (verbatim):
RFC 5280 4.1.1.3:
   The signatureValue field contains a digital signature computed upon
   the ASN.1 DER encoded tbsCertificate.  The ASN.1 DER encoded
   tbsCertificate is used as the input to the signature function.  This
   signature value is encoded as a BIT STRING and included in the
   signature field.  The details of this process are specified for each
   of the algorithms listed in [RFC3279], [RFC4055], and [RFC4491].

RFC 8017 8.2.2:
   RSASSA-PKCS1-V1_5-VERIFY ((n, e), M, S)

   Input:

      (n, e)  signer's RSA public key
      M       message whose signature is to be verified, an octet string
      S       signature to be verified, an octet string of length k,
              where k is the length in octets of the RSA modulus n

RFC 8017 8.1.2:
   RSASSA-PSS-VERIFY ((n, e), M, S)

   Input:

      (n, e)  signer's RSA public key
      M       message whose signature is to be verified, an octet string
      S       signature to be verified, an octet string of length k,
              where k is the length in octets of the RSA modulus n

   Output:  "valid signature" or "invalid signature"

RFC 4055 3.1:
      saltLength

         The saltLength field is the octet length of the salt.

RFC 8032 5.1.7:
   1.  To verify a signature on a message M using public key A, with F
       being 0 for Ed25519ctx, 1 for Ed25519ph, and if Ed25519ctx or
       Ed25519ph is being used, C being the context, first split the
       signature into two 32-octet halves.

RFC 8032 5.2.7:
   1.  To verify a signature on a message M using context C and public
       key A, with F being 0 for Ed448 and 1 for Ed448ph, first split
       the signature into two 57-octet halves.
-/
/-- The reference algorithm accepts the signature octets `sig` on the
message `msg` under the key: RSASSA-PKCS1-v1_5-VERIFY, RSASSA-PSS-VERIFY
with the parameters' hash, MGF1 hash and salt length, ECDSA verification
of the message's digest under the decoded point, or Ed25519 or Ed448
verification. -/
def ReferenceAccepts (c : VerifierChoices) : SignatureAlgorithm → PublicKey → Bytes → Bytes → Prop
  | .rsaPkcs1 h, .rsa n e, msg, sig => ∃ r, h.reference = some r ∧
      CryptoSpec.rsaPkcs1Verify r (rsaKey n e) (toWire msg) (toWire sig) = true
  | .rsaPss p, .rsa n e, msg, sig => ∃ hr gr, p.hash.reference = some hr ∧
      p.mgfHash.reference = some gr ∧
      CryptoSpec.rsaPssVerify hr.fn gr.fn p.saltLength (rsaKey n e) (toWire msg) (toWire sig) = true
  | .rsaPss p, .rsaPss n e _, msg, sig => ∃ hr gr, p.hash.reference = some hr ∧
      p.mgfHash.reference = some gr ∧
      CryptoSpec.rsaPssVerify hr.fn gr.fn p.saltLength (rsaKey n e) (toWire msg) (toWire sig) = true
  | .ecdsa h, .ec curve point, msg, sig => ∃ r nc q raw, h.reference = some r ∧
      ecdsaCurve curve = some nc ∧ ecPoint c.compressedPoints nc point = some q ∧
      EcdsaSigValue nc sig raw ∧
      CryptoSpec.ecdsaVerifyDigest nc q (r.fn.digest (toWire msg)) raw = true
  | .ed25519, .ed25519 key, msg, sig =>
      CryptoSpec.ed25519Verify c.ed25519Cofactored (toWire key) (toWire msg) (toWire sig) = true
  | .ed448, .ed448 key, msg, sig =>
      CryptoSpec.ed448Verify c.ed448Cofactored (toWire key) (toWire msg) (toWire sig) = true
  | _, _, _, _ => False

/- RFC text (verbatim):
RFC 5280 4.1.1.2:
   The signatureAlgorithm field contains the identifier for the
   cryptographic algorithm used by the CA to sign this certificate.
   [RFC3279], [RFC4055], and [RFC4491] list supported signature
   algorithms, but other signature algorithms MAY also be supported.

RFC 5280 4.1.1.3:
   The signatureValue field contains a digital signature computed upon
   the ASN.1 DER encoded tbsCertificate.  The ASN.1 DER encoded
   tbsCertificate is used as the input to the signature function.  This
   signature value is encoded as a BIT STRING and included in the
   signature field.  The details of this process are specified for each
   of the algorithms listed in [RFC3279], [RFC4055], and [RFC4491].

RFC 5280 6.1.3:
         (1)  The signature on the certificate can be verified using
              working_public_key_algorithm, the working_public_key, and
              the working_public_key_parameters.
-/
/-- What the algorithm RFCs require of a signature `sig` over `msg` with
the algorithm identifier `alg` and the key `key`. For an identifier with
one of the object identifiers stated here: the identifier has the
parameters its RFC requires, the key is one of the stated keys and fits
the algorithm, and when the pair has a reference the signature is octets
the reference accepts. Other algorithms, and the pairs with no reference,
are verified by the implementation. -/
def SignatureVerifies (c : VerifierChoices) (alg : AlgorithmIdentifier)
    (key : SubjectPublicKeyInfo) (msg : Bytes) (sig : List Bool) : Prop :=
  SignatureOidKnown alg.algorithm →
    ∃ s k, SignatureAlgorithm.Of alg s ∧ PublicKey.Of key k ∧ KeyFits s k ∧
      (Referenced s k → ∃ octets, sig = octetBits octets ∧ ReferenceAccepts c s k msg octets)

/-! ## The decodings are unique -/

/- No RFC rule: the octet whose eight bits, most significant first, are these -/
def bitsOctet (l : List Bool) : UInt8 :=
  UInt8.ofNat (l.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0)

end X509Spec.Algorithms

end
