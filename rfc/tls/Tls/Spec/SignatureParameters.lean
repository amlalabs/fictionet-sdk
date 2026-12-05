import Tls.Spec.CertificateRequestContext
import Tls.Spec.NamedGroups
import Tls.Spec.SignatureSchemes

section
namespace Tls

/- RFC text (verbatim):
RFC 8446 4.2.3:
  enum {
      /* RSASSA-PKCS1-v1_5 algorithms */
      rsa_pkcs1_sha256(0x0401),
      rsa_pkcs1_sha384(0x0501),
      rsa_pkcs1_sha512(0x0601),

      /* ECDSA algorithms */
      ecdsa_secp256r1_sha256(0x0403),
      ecdsa_secp384r1_sha384(0x0503),
      ecdsa_secp521r1_sha512(0x0603),

      /* RSASSA-PSS algorithms with public key OID rsaEncryption */
      rsa_pss_rsae_sha256(0x0804),
      rsa_pss_rsae_sha384(0x0805),
      rsa_pss_rsae_sha512(0x0806),

      /* EdDSA algorithms */
      ed25519(0x0807),
      ed448(0x0808),

      /* RSASSA-PSS algorithms with public key OID RSASSA-PSS */
      rsa_pss_pss_sha256(0x0809),
      rsa_pss_pss_sha384(0x080a),
      rsa_pss_pss_sha512(0x080b),

      /* Legacy algorithms */
      rsa_pkcs1_sha1(0x0201),
      ecdsa_sha1(0x0203),

      /* Reserved Code Points */
      private_use(0xFE00..0xFFFF),
      (0xFFFF)
  } SignatureScheme;

RFC 8446 4.2.3:
  RSASSA-PSS RSAE algorithms:  Indicates a signature algorithm using
     RSASSA-PSS [RFC8017] with mask generation function 1.  The digest
     used in the mask generation function and the digest being signed
     are both the corresponding hash algorithm as defined in [SHS].
     The length of the Salt MUST be equal to the length of the output
     of the digest algorithm.  If the public key is carried in an X.509
     certificate, it MUST use the rsaEncryption OID [RFC5280].
-/
/-- §4.2.3: the digest algorithms of TLS signature schemes. -/
inductive SignatureHash where
  /- No RFC rule: names the four digests the schemes of §4.2.3 use -/
  | sha1 | sha256 | sha384 | sha512
  deriving DecidableEq

/- RFC text (verbatim):
RFC 8446 4.2.3:
  RSASSA-PSS RSAE algorithms:  Indicates a signature algorithm using
     RSASSA-PSS [RFC8017] with mask generation function 1.  The digest
     used in the mask generation function and the digest being signed
     are both the corresponding hash algorithm as defined in [SHS].
     The length of the Salt MUST be equal to the length of the output
     of the digest algorithm.  If the public key is carried in an X.509
     certificate, it MUST use the rsaEncryption OID [RFC5280].

RFC 6234 8.1.1:
  *      The five hashes are defined in these sizes:
  *              SHA-1           20 byte / 160 bit
  *              SHA-224         28 byte / 224 bit
  *              SHA-256         32 byte / 256 bit
  *              SHA-384         48 byte / 384 bit
  *              SHA-512         64 byte / 512 bit
  *
-/
/-- §4.2.3: digest output lengths fix the RSASSA-PSS salt length. -/
def SignatureHash.length : SignatureHash → Nat
  | .sha1 => 20
  | .sha256 => 32
  | .sha384 => 48
  | .sha512 => 64

/- RFC text (verbatim):
RFC 8446 4.2.3:
  Each SignatureScheme value lists a single signature algorithm that
  the client is willing to verify.  The values are indicated in
  descending order of preference.  Note that a signature algorithm
  takes as input an arbitrary-length message, rather than a digest.
  Algorithms which traditionally act on a digest should be defined in
  TLS to first hash the input with a specified hash algorithm and then
  proceed as usual.  The code point groups listed above have the
  following meanings:

RFC 8446 4.2.3:
  RSASSA-PSS RSAE algorithms:  Indicates a signature algorithm using
     RSASSA-PSS [RFC8017] with mask generation function 1.  The digest
     used in the mask generation function and the digest being signed
     are both the corresponding hash algorithm as defined in [SHS].
     The length of the Salt MUST be equal to the length of the output
     of the digest algorithm.  If the public key is carried in an X.509
     certificate, it MUST use the rsaEncryption OID [RFC5280].

RFC 8446 4.2.3:
  RSASSA-PSS PSS algorithms:  Indicates a signature algorithm using
     RSASSA-PSS [RFC8017] with mask generation function 1.  The digest
     used in the mask generation function and the digest being signed
     are both the corresponding hash algorithm as defined in [SHS].
     The length of the Salt MUST be equal to the length of the digest
     algorithm.  If the public key is carried in an X.509 certificate,
     it MUST use the RSASSA-PSS OID [RFC5756].  When used in
     certificate signatures, the algorithm parameters MUST be DER
     encoded.  If the corresponding public key's parameters are
     present, then the parameters in the signature MUST be identical to
     those in the public key.

RFC 8446 4.2.3:
  ECDSA algorithms:  Indicates a signature algorithm using ECDSA
     [ECDSA], the corresponding curve as defined in ANSI X9.62 [ECDSA]
     and FIPS 186-4 [DSS], and the corresponding hash algorithm as
     defined in [SHS].  The signature is represented as a DER-encoded
     [X690] ECDSA-Sig-Value structure.

RFC 8446 4.2.3:
  EdDSA algorithms:  Indicates a signature algorithm using EdDSA as
     defined in [RFC8032] or its successors.  Note that these
     correspond to the "PureEdDSA" algorithms and not the "prehash"
     variants.
-/
/-- §4.2.3: RSA key OID constraints, ECDSA curve constraints, and pure
EdDSA are part of the signature scheme, not implementation choices. -/
inductive SignatureParameters where
  /- RFC text (verbatim):
  RFC 8446 4.2.3:
    RSASSA-PKCS1-v1_5 algorithms:  Indicates a signature algorithm using
       RSASSA-PKCS1-v1_5 [RFC8017] with the corresponding hash algorithm
       as defined in [SHS].  These values refer solely to signatures
       which appear in certificates (see Section 4.4.2.2) and are not
       defined for use in signed TLS handshake messages, although they
       MAY appear in "signature_algorithms" and
       "signature_algorithms_cert" for backward compatibility with
       TLS 1.2.
  -/
  | pkcs1 (hash : SignatureHash)
  /- RFC text (verbatim):
  RFC 8446 4.2.3:
    RSASSA-PSS RSAE algorithms:  Indicates a signature algorithm using
       RSASSA-PSS [RFC8017] with mask generation function 1.  The digest
       used in the mask generation function and the digest being signed
       are both the corresponding hash algorithm as defined in [SHS].
       The length of the Salt MUST be equal to the length of the output
       of the digest algorithm.  If the public key is carried in an X.509
       certificate, it MUST use the rsaEncryption OID [RFC5280].

  RFC 8446 4.2.3:
    RSASSA-PSS PSS algorithms:  Indicates a signature algorithm using
       RSASSA-PSS [RFC8017] with mask generation function 1.  The digest
       used in the mask generation function and the digest being signed
       are both the corresponding hash algorithm as defined in [SHS].
       The length of the Salt MUST be equal to the length of the digest
       algorithm.  If the public key is carried in an X.509 certificate,
       it MUST use the RSASSA-PSS OID [RFC5756].  When used in
       certificate signatures, the algorithm parameters MUST be DER
       encoded.  If the corresponding public key's parameters are
       present, then the parameters in the signature MUST be identical to
       those in the public key.
  -/
  | pss (hash : SignatureHash) (pssKeyOid : Bool)
  /- RFC text (verbatim):
  RFC 8446 4.2.3:
    ECDSA algorithms:  Indicates a signature algorithm using ECDSA
       [ECDSA], the corresponding curve as defined in ANSI X9.62 [ECDSA]
       and FIPS 186-4 [DSS], and the corresponding hash algorithm as
       defined in [SHS].  The signature is represented as a DER-encoded
       [X690] ECDSA-Sig-Value structure.
  -/
  | ecdsa (hash : SignatureHash) (curve : Option UInt16)
  /- RFC text (verbatim):
  RFC 8446 4.2.3:
    EdDSA algorithms:  Indicates a signature algorithm using EdDSA as
       defined in [RFC8032] or its successors.  Note that these
       correspond to the "PureEdDSA" algorithms and not the "prehash"
       variants.
  -/
  | ed25519 | ed448

/- RFC text (verbatim):
RFC 8446 4.2.3:
  enum {
      /* RSASSA-PKCS1-v1_5 algorithms */
      rsa_pkcs1_sha256(0x0401),
      rsa_pkcs1_sha384(0x0501),
      rsa_pkcs1_sha512(0x0601),

      /* ECDSA algorithms */
      ecdsa_secp256r1_sha256(0x0403),
      ecdsa_secp384r1_sha384(0x0503),
      ecdsa_secp521r1_sha512(0x0603),

      /* RSASSA-PSS algorithms with public key OID rsaEncryption */
      rsa_pss_rsae_sha256(0x0804),
      rsa_pss_rsae_sha384(0x0805),
      rsa_pss_rsae_sha512(0x0806),

      /* EdDSA algorithms */
      ed25519(0x0807),
      ed448(0x0808),

      /* RSASSA-PSS algorithms with public key OID RSASSA-PSS */
      rsa_pss_pss_sha256(0x0809),
      rsa_pss_pss_sha384(0x080a),
      rsa_pss_pss_sha512(0x080b),

      /* Legacy algorithms */
      rsa_pkcs1_sha1(0x0201),
      ecdsa_sha1(0x0203),

      /* Reserved Code Points */
      private_use(0xFE00..0xFFFF),
      (0xFFFF)
  } SignatureScheme;

RFC 8446 4.2.3:
  RSASSA-PKCS1-v1_5 algorithms:  Indicates a signature algorithm using
     RSASSA-PKCS1-v1_5 [RFC8017] with the corresponding hash algorithm
     as defined in [SHS].  These values refer solely to signatures
     which appear in certificates (see Section 4.4.2.2) and are not
     defined for use in signed TLS handshake messages, although they
     MAY appear in "signature_algorithms" and
     "signature_algorithms_cert" for backward compatibility with
     TLS 1.2.

RFC 8446 4.2.3:
  ECDSA algorithms:  Indicates a signature algorithm using ECDSA
     [ECDSA], the corresponding curve as defined in ANSI X9.62 [ECDSA]
     and FIPS 186-4 [DSS], and the corresponding hash algorithm as
     defined in [SHS].  The signature is represented as a DER-encoded
     [X690] ECDSA-Sig-Value structure.

RFC 8446 4.2.3:
  RSASSA-PSS RSAE algorithms:  Indicates a signature algorithm using
     RSASSA-PSS [RFC8017] with mask generation function 1.  The digest
     used in the mask generation function and the digest being signed
     are both the corresponding hash algorithm as defined in [SHS].
     The length of the Salt MUST be equal to the length of the output
     of the digest algorithm.  If the public key is carried in an X.509
     certificate, it MUST use the rsaEncryption OID [RFC5280].

RFC 8446 4.2.3:
  EdDSA algorithms:  Indicates a signature algorithm using EdDSA as
     defined in [RFC8032] or its successors.  Note that these
     correspond to the "PureEdDSA" algorithms and not the "prehash"
     variants.

RFC 8446 4.2.3:
  RSASSA-PSS PSS algorithms:  Indicates a signature algorithm using
     RSASSA-PSS [RFC8017] with mask generation function 1.  The digest
     used in the mask generation function and the digest being signed
     are both the corresponding hash algorithm as defined in [SHS].
     The length of the Salt MUST be equal to the length of the digest
     algorithm.  If the public key is carried in an X.509 certificate,
     it MUST use the RSASSA-PSS OID [RFC5756].  When used in
     certificate signatures, the algorithm parameters MUST be DER
     encoded.  If the corresponding public key's parameters are
     present, then the parameters in the signature MUST be identical to
     those in the public key.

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
-/
/-- §4.2.3: parameters for every signature scheme allocated here. -/
def signatureParameters (s : UInt16) : Option SignatureParameters :=
  if s = Sig.rsaPkcs1Sha1 then some (.pkcs1 .sha1)
  else if s = Sig.rsaPkcs1Sha256 then some (.pkcs1 .sha256)
  else if s = Sig.rsaPkcs1Sha384 then some (.pkcs1 .sha384)
  else if s = Sig.rsaPkcs1Sha512 then some (.pkcs1 .sha512)
  else if s = Sig.rsaPssRsaeSha256 then some (.pss .sha256 false)
  else if s = Sig.rsaPssRsaeSha384 then some (.pss .sha384 false)
  else if s = Sig.rsaPssRsaeSha512 then some (.pss .sha512 false)
  else if s = Sig.rsaPssPssSha256 then some (.pss .sha256 true)
  else if s = Sig.rsaPssPssSha384 then some (.pss .sha384 true)
  else if s = Sig.rsaPssPssSha512 then some (.pss .sha512 true)
  else if s = Sig.ecdsaSha1 then some (.ecdsa .sha1 none)
  else if s = Sig.ecdsaSecp256r1Sha256 then some (.ecdsa .sha256 (some Group.secp256r1))
  else if s = Sig.ecdsaSecp384r1Sha384 then some (.ecdsa .sha384 (some Group.secp384r1))
  else if s = Sig.ecdsaSecp521r1Sha512 then some (.ecdsa .sha512 (some Group.secp521r1))
  else if s = Sig.ed25519 then some .ed25519
  else if s = Sig.ed448 then some .ed448
  else none

/- RFC text (verbatim):
RFC 3279 2.2.3:
  When signing, the ECDSA algorithm generates two values.  These values
  are commonly referred to as r and s.  To easily transfer these two
  values as one signature, they MUST be ASN.1 encoded using the
  following ASN.1 structure:

RFC 3279 2.2.3:
  Ecdsa-Sig-Value  ::=  SEQUENCE  {
       r     INTEGER,
       s     INTEGER  }

X.690 8.3.1 to 8.3.3:
  8.3.1        The encoding of an integer value shall be primitive. The contents octets shall consist of one or more octets.
  8.3.2      If the contents octets of an integer value encoding consist of more than one octet, then the bits of the first octet and
  bit 8 of the second octet:
               a)    shall not all be ones; and
               b)    shall not all be zero.
                    NOTE – These rules ensure that an integer value is always encoded in the smallest possible number of octets.

  8.3.3      The contents octets shall be a two's complement binary number equal to the integer value, and consisting of bits 8
  to 1 of the first octet, followed by bits 8 to 1 of the second octet, followed by bits 8 to 1 of each octet in turn up to and including
  the last octet of the contents octets.
-/
/-- §4.2.3 and X.690: a positive, minimally encoded DER INTEGER. -/
def DerPositiveInteger (b : Bytes) : Prop :=
  b ≠ [] ∧ beNat b > 0 ∧ (∀ first, b.head? = some first → first.toNat < 128) ∧
    (b.head? = some 0 → ∃ next, b[1]? = some next ∧ 128 ≤ next.toNat)

/- RFC text (verbatim):
RFC 8446 4.2.3:
  ECDSA algorithms:  Indicates a signature algorithm using ECDSA
     [ECDSA], the corresponding curve as defined in ANSI X9.62 [ECDSA]
     and FIPS 186-4 [DSS], and the corresponding hash algorithm as
     defined in [SHS].  The signature is represented as a DER-encoded
     [X690] ECDSA-Sig-Value structure.

RFC 3279 2.2.3:
  When signing, the ECDSA algorithm generates two values.  These values
  are commonly referred to as r and s.  To easily transfer these two
  values as one signature, they MUST be ASN.1 encoded using the
  following ASN.1 structure:

RFC 3279 2.2.3:
  Ecdsa-Sig-Value  ::=  SEQUENCE  {
       r     INTEGER,
       s     INTEGER  }

X.690 8.9.1:
  8.9.1        The encoding of a sequence value shall be constructed.

X.690 10.1:
  10.1      Length forms
  The definite form of length encoding shall be used, encoded in the minimum number of octets. [Contrast with 8.1.3.2 b).]
-/
/-- §4.2.3: ECDSA signatures are DER ECDSA-Sig-Value sequences. -/
def EcdsaSignatureDer (sig : Bytes) : Prop :=
  ∃ r s, DerPositiveInteger r ∧ DerPositiveInteger s ∧
    sig = derTlv 0x30 (derTlv 0x02 r ++ derTlv 0x02 s)

/- RFC text (verbatim):
RFC 5280 4.2.1.3:
      id-ce-keyUsage OBJECT IDENTIFIER ::=  { id-ce 15 }
-/
/-- §4.2.5 and RFC 5280 §4.2.1.3: id-ce-keyUsage. -/
def oidKeyUsage : Bytes := [0x55, 0x1D, 0x0F]

/- RFC text (verbatim):
RFC 8446 4.2.5:
  -  The Key Usage extension in a certificate matches the request when
     all key usage bits asserted in the request are also asserted in
     the Key Usage certificate extension.

RFC 5280 4.2.1.3:
  id-ce-keyUsage OBJECT IDENTIFIER ::=  { id-ce 15 }

RFC 5280 4.2.1.3:
  KeyUsage ::= BIT STRING {
       digitalSignature        (0),
       nonRepudiation          (1), -- recent editions of X.509 have
                            -- renamed this bit to contentCommitment
       keyEncipherment         (2),
       dataEncipherment        (3),
       keyAgreement            (4),
       keyCertSign             (5),
       cRLSign                 (6),
       encipherOnly            (7),
       decipherOnly            (8) }

X.690 8.6.1 to 8.6.2.3:
  8.6.1        The encoding of a bitstring value shall be either primitive or constructed at the option of the sender.
        NOTE – Where it is necessary to transfer part of a bit string before the entire bitstring is available, the constructed encoding is used.
  8.6.2        The contents octets for the primitive encoding shall contain an initial octet followed by zero, one or more subsequent
  octets.
  8.6.2.1 The bits in the bitstring value, commencing with the leading bit and proceeding to the trailing bit, shall be placed in
  bits 8 to 1 of the first subsequent octet, followed by bits 8 to 1 of the second subsequent octet, followed by bits 8 to 1 of each
  octet in turn, followed by as many bits as are needed of the final subsequent octet, commencing with bit 8.
        NOTE – The terms "leading bit" and "trailing bit" are defined in Rec. ITU-T X.680 | ISO/IEC 8824-1, 22.2.

  8.6.2.2 The initial octet shall encode, as an unsigned binary integer with bit 1 as the least significant bit, the number of
  unused bits in the final subsequent octet. The number shall be in the range zero to seven.
  8.6.2.3      If the bitstring is empty, there shall be no subsequent octets, and the initial octet shall be zero.

X.690 10.2:
  10.2        String encoding forms
  For bitstring, octetstring and restricted character string types, the constructed form of encoding shall not be used. (Contrast
  with 8.23.6.)

X.690 11.2:
  11.2        Unused bits
  11.2.1      Each unused bit in the final octet of the encoding of a bit string value shall be set to zero.
  11.2.2 Where Rec. ITU-T X.680 | ISO/IEC 8824-1, 22.7, applies, the bitstring shall have all trailing 0 bits removed before
  it is encoded.
       NOTE 1 – In the case where a size constraint has been applied, the abstract value delivered by a decoder to the application will be one
       of those satisfying the size constraint and differing from the transmitted value only in the number of trailing 0 bits.
       NOTE 2 – If a bitstring value has no 1 bits, then an encoder shall encode the value with a length of 1 and an initial octet set to 0.
-/
/-- §4.2.5, RFC 5280 §4.2.1.3 and DER named BIT STRING encoding:
bit zero is the most significant bit; trailing zero bits are omitted. -/
def KeyUsageValues (values : Bytes) (bits : List Nat) : Prop :=
  bits.Nodup ∧ (∀ b ∈ bits, b < 9) ∧
  let width := bits.foldl (fun n b => max n (b + 1)) 0
  let count := (width + 7) / 8
  let octets := (List.range count).map fun i => UInt8.ofNat
    ((bits.filter fun b => b / 8 == i).foldl (fun n b => n + 2 ^ (7 - b % 8)) 0)
  values = derTlv 0x03 ([UInt8.ofNat (count * 8 - width)] ++ octets)

end Tls
end
