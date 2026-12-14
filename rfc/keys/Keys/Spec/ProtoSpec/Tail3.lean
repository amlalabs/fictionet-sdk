import Keys.Spec.ProtoSpec.Tail2

section

namespace Keys

open Asn1Spec (Node Rules NodeEncodes Oid OidNode NullNode UIntNode IntNode OctetStr BitStr SetOfOrder CharacterContent DefaultComp bigEndian)

/- RFC text (verbatim):
RFC 4055 1.2:
  1.2.  RSA Public Keys

     RFC 3280 [PROFILE] specifies the profile for using X.509 Certificates
     in Internet applications.  When an RSA public key is used for
     RSASSA-PSS digital signatures or RSAES-OAEP key transport, the
     conventions specified in this section augment RFC 3280.

     Traditionally, the rsaEncryption object identifier is used to
     identify RSA public keys.  However, to implement all of the
     recommendations described in Security Considerations (Section 8), the
     certificate user needs to be able to determine the form of digital
     signature or key transport that the RSA private key owner associates
     with the public key.

     The rsaEncryption object identifier continues to identify the subject
     public key when the RSA private key owner does not wish to limit the
     use of the public key exclusively to either RSASSA-PSS or RSAES-OAEP.
     In this case, the rsaEncryption object identifier MUST be used in the
     algorithm field within the subject public key information, and the
     parameters field MUST contain NULL.

        rsaEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 1 }

     Further discussion of the conventions associated with use of the
     rsaEncryption object identifier can be found in RFC 3279 (see
     [PKALGS], Section 2.3.1).

     When the RSA private key owner wishes to limit the use of the public
     key exclusively to RSASSA-PSS, then the id-RSASSA-PSS object
     identifier MUST be used in the algorithm field within the subject
     public key information, and, if present, the parameters field MUST
     contain RSASSA-PSS-params.  The id-RSASSA-PSS object identifier value
     and the RSASSA-PSS-params syntax are fully described in Section 3.

     When the RSA private key owner wishes to limit the use of the public
     key exclusively to RSAES-OAEP, then the id-RSAES-OAEP object
     identifier MUST be used in the algorithm field within the subject
     public key information, and, if present, the parameters field MUST
     contain RSAES-OAEP-params.  The id-RSAES-OAEP object identifier value
     and the RSAES-OAEP-params syntax are fully described in Section 4.

     Note: It is not possible to restrict the use of a key to a set of
     algorithms (i.e., RSASSA-PSS and RSAES-OAEP).

     Regardless of the object identifier used, the RSA public key is
     encoded in the same manner in the subject public key information.
     The RSA public key MUST be encoded using the type RSAPublicKey type:

        RSAPublicKey  ::=  SEQUENCE  {
           modulus            INTEGER,    -- n
           publicExponent     INTEGER  }  -- e

     Here, the modulus is the modulus n, and publicExponent is the public
     exponent e.  The DER encoded RSAPublicKey is carried in the
     subjectPublicKey BIT STRING within the subject public key
     information.

     The intended application for the key MAY be indicated in the keyUsage
     certificate extension (see [PROFILE], Section 4.2.1.3).

     If the keyUsage extension is present in an end-entity certificate
     that conveys an RSA public key with the id-RSASSA-PSS object
     identifier, then the keyUsage extension MUST contain one or both of
     the following values:

        nonRepudiation; and
        digitalSignature.

     If the keyUsage extension is present in a certification authority
     certificate that conveys an RSA public key with the id-RSASSA-PSS
     object identifier, then the keyUsage extension MUST contain one or
     more of the following values:

        nonRepudiation;
        digitalSignature;
        keyCertSign; and
        cRLSign.

     When a certificate conveys an RSA public key with the id-RSASSA-PSS
     object identifier, the certificate user MUST only use the certified
     RSA public key for RSASSA-PSS operations, and, if RSASSA-PSS-params
     is present, the certificate user MUST perform those operations using
     the one-way hash function, mask generation function, and trailer
     field identified in the subject public key algorithm identifier
     parameters within the certificate.

     If the keyUsage extension is present in a certificate conveys an RSA
     public key with the id-RSAES-OAEP object identifier, then the
     keyUsage extension MUST contain only the following values:

        keyEncipherment; and
        dataEncipherment.

     However, both keyEncipherment and dataEncipherment SHOULD NOT be
     present.

     When a certificate that conveys an RSA public key with the
     id-RSAES-OAEP object identifier, the certificate user MUST only use
     the certified RSA public key for RSAES-OAEP operations, and, if
     RSAES-OAEP-params is present, the certificate user MUST perform those
     operations using the one-way hash function and mask generation
     function identified in the subject public key algorithm identifier
     parameters within the certificate.

RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].

RFC 4055 3.3:
  3.3.  RSASSA-PSS Signature Parameter Validation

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
-/
/-- What a key's algorithm identifier allows it to be used for.
RFC 4055 Section 1.2: rsaEncryption is used "when the RSA private key owner
does not wish to limit the use of the public key", and id-RSASSA-PSS when the
owner "wishes to limit the use of the public key exclusively to RSASSA-PSS".
RFC 5958 Section 2: privateKeyAlgorithm "identifies the private-key
algorithm", so the same identifier states the same limit on the key pair.
RFC 4055 Section 3.3: for an rsaEncryption key (scenario 1) and an
id-RSASSA-PSS key without parameters (scenario 2) "no parameter validation is
needed"; for an id-RSASSA-PSS key with parameters (scenario 3) every
signature's parameters must satisfy `PssParamsAllow`. A non-RSA key allows no
RSA use. -/
def KeyMaterial.Permits : KeyMaterial → RsaUse → Prop
  | .rsa _ _, _ => True
  | .rsaPss none _ _, .pssSignature _ => True
  | .rsaPss (some k) _ _, .pssSignature sig => PssParamsAllow k sig
  | .rsaPss _ _ _, .otherScheme => False
  | _, _ => False

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].
-/
/-- A OneAsymmetricKey: its fields and the key they carry. -/
structure OneAsymmetricKey where
  raw : RawOak
  material : KeyMaterial

/- States no RFC rule: two attribute lists that are the same SET OF value; states no rule of its own. -/
/-- A SET OF denotes an unordered collection: two readings with the same
components in another order mean the same thing (X.680 SET OF). -/
def AttrsEquiv : Option (List Attribute) → Option (List Attribute) → Prop
  | none, none => True
  | some xs, some ys =>
      ∃ zs, zs.Perm ys ∧
        List.Forall₂ (fun a b => a.attrType = b.attrType ∧ a.values.Perm b.values) xs zs
  | _, _ => False

/- States no RFC rule: two OneAsymmetricKey values that are the same abstract value (attribute SET OF order is not significant, X.680); states no rule of its own. -/
def OneAsymmetricKey.Equiv (a b : OneAsymmetricKey) : Prop :=
  a.raw.version = b.raw.version ∧
  a.raw.privateKeyAlgorithm = b.raw.privateKeyAlgorithm ∧
  a.raw.privateKey = b.raw.privateKey ∧
  AttrsEquiv a.raw.attributes b.raw.attributes ∧
  a.raw.publicKey = b.raw.publicKey ∧
  a.raw.extensions = b.raw.extensions ∧
  a.material = b.material

/- RFC text (verbatim):
RFC 8410 7:
  7.  Private Key Format

     "Asymmetric Key Packages" [RFC5958] describes how to encode a private
     key in a structure that both identifies what algorithm the private
     key is for and allows for the public key and additional attributes
     about the key to be included as well.  For illustration, the ASN.1
     structure OneAsymmetricKey is replicated below.  The algorithm-
     specific details of how a private key is encoded are left for the
     document describing the algorithm itself.

     OneAsymmetricKey ::= SEQUENCE {
        version Version,
        privateKeyAlgorithm PrivateKeyAlgorithmIdentifier,
        privateKey PrivateKey,
        attributes [0] IMPLICIT Attributes OPTIONAL,
        ...,
        [[2: publicKey [1] IMPLICIT PublicKey OPTIONAL ]],
        ...
     }

     PrivateKey ::= OCTET STRING

     PublicKey ::= BIT STRING

     For the keys defined in this document, the private key is always an
     opaque byte sequence.  The ASN.1 type CurvePrivateKey is defined in
     this document to hold the byte sequence.  Thus, when encoding a
     OneAsymmetricKey object, the private key is wrapped in a
     CurvePrivateKey object and wrapped by the OCTET STRING of the
     "privateKey" field.

     CurvePrivateKey ::= OCTET STRING

     To encode an EdDSA, X25519, or X448 private key, the "privateKey"
     field will hold the encoded private key.  The "privateKeyAlgorithm"
     field uses the AlgorithmIdentifier structure.  The structure is
     encoded as defined above.  If present, the "publicKey" field will
     hold the encoded key as defined in [RFC7748] and [RFC8032].

     The following is an example of a private key encoded using the
     textual encoding defined in [RFC7468].

     -----BEGIN PRIVATE KEY-----
     MC4CAQAwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     -----END PRIVATE KEY-----

     The following example, in addition to encoding the private key, has
     an attribute included as well as the public key.  As with the prior
     example, the textual encoding defined in [RFC7468] is used.

     -----BEGIN PRIVATE KEY-----
     MHICAQEwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     oB8wHQYKKoZIhvcNAQkJFDEPDA1DdXJkbGUgQ2hhaXJzgSEAGb9ECWmEzf6FQbrB
     Z9w7lshQhqowtrbLDFw4rXAxZuE=
     -----END PRIVATE KEY------

     NOTE: There exist some private key import functions that have not
     picked up the new ASN.1 structure OneAsymmetricKey that is defined in
     [RFC7748].  This means that they will not accept a private key
     structure that contains the public key field.  This means a balancing
     act needs to be done between being able to do a consistency check on
     the key pair and widest ability to import the key.
-/
/-- RFC 7748 Sections 5 and 6, through RFC 8410 Section 7: generated
X25519 and X448 public keys use the canonical output of encodeUCoordinate.
Receivers also accept equivalent noncanonical u encodings, so this cannot
be represented as a decoder rejection or a mathematical pair mismatch. -/
def OakGeneratorRules (k : RawOak) : Prop :=
  ∀ bits t priv, k.publicKey = some bits → NodeEncodes .ber t k.privateKey →
    OctetStr .ber .universal 4 t priv →
    (classify k.privateKeyAlgorithm.algorithm = .curve .x25519 → bitsToBytes bits = x25519Public priv) ∧
    (classify k.privateKeyAlgorithm.algorithm = .curve .x448 → bitsToBytes bits = x448Public priv)

/-! ## 9. Formats and conformance -/

/- States no RFC rule: the shape of a format statement; the rules are quoted on each format. -/
/-- A format: which octets denote which value, and which error codes a decoder
may report for an input (`must`: a MUST rule is broken; `may`: a check the
RFCs leave to the implementation fails). -/
structure Format (V : Type) where
  denotes : Rules → Bytes → V → Prop
  must : Rules → Bytes → Error → Prop
  may : Rules → Bytes → Error → Prop
  equiv : V → V → Prop
  /-- Encoding obligations that do not restrict receivers, such as the
  canonical public outputs in RFC 7748 Section 5. -/
  generatorRules : Rules → Bytes → V → Prop := fun _ _ _ => True

/- States no RFC rule: input that breaks no MUST rule of a format. -/
/-- Breaks no MUST rule: a decoder may accept it with this value. -/
def Format.Acceptable {V : Type} (F : Format V) (r : Rules) (b : Bytes) (v : V) : Prop :=
  F.denotes r b v ∧ ∀ e, ¬ F.must r b e

/- States no RFC rule: input that passes every check of a format. -/
/-- Passes every check: a decoder must accept it with this value. -/
def Format.Valid {V : Type} (F : Format V) (r : Rules) (b : Bytes) (v : V) : Prop :=
  F.Acceptable r b v ∧ ∀ e, ¬ F.may r b e

/- States no RFC rule: what a conforming decoder for a format does; the rules are quoted on each format. -/
/-- A conforming decoder for rules `r`. It accepts only acceptable input with
its meaning, rejects only with a permitted code, and accepts all valid input.
Input breaking a MUST rule has no acceptable reading, so it is rejected. -/
structure Format.Decoder {V : Type} (F : Format V) (r : Rules) (dec : Bytes → Except Error V) :
    Prop where
  ok_sound : ∀ b v, dec b = .ok v → ∃ v', F.Acceptable r b v' ∧ F.equiv v v'
  error_sound : ∀ b e, dec b = .error e → F.must r b e ∨ F.may r b e
  complete : ∀ b v, F.Valid r b v → ∃ v', dec b = .ok v' ∧ F.equiv v' v


end Keys

end
