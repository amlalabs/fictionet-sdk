import Keys.Spec.ProtoSpec.Tail6

section

namespace Keys

open Asn1Spec (Node Rules NodeEncodes Oid OidNode NullNode UIntNode IntNode OctetStr BitStr SetOfOrder CharacterContent DefaultComp bigEndian)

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
/-- RFC 5958 Section 2, the same rule for AsymmetricKeyPackage. -/
def PackageReceiver (km : KeyMath) (reg : Charsets.Iso2022.Register)
    (dec : Bytes → Except Error (List OneAsymmetricKey)) : Prop :=
  reg.Extends ∧ reg.Sound ∧ (asymmetricKeyPackage km reg).Decoder .ber dec

/- RFC text (verbatim):
RFC 5958 3:
  3.  Encrypted Private Key Info

     This section gives the syntax for encrypted private-key information,
     which is used by [P12].

     Encrypted private-key information shall have ASN.1 type
     EncryptedPrivateKeyInfo:

       EncryptedPrivateKeyInfo ::= SEQUENCE {
         encryptionAlgorithm  EncryptionAlgorithmIdentifier,
         encryptedData        EncryptedData }

       EncryptionAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { CONTENT-ENCRYPTION,
                                            { KeyEncryptionAlgorithms } }

       EncryptedData ::= OCTET STRING

     The fields in EncryptedPrivateKeyInfo are used as follows:

     - encryptionAlgorithm identifies the algorithm under which the
       private-key information is encrypted.

     - encryptedData is the result of encrypting the private-key
       information  (i.e., the PrivateKeyInfo).

     The encryption process involves the following two steps:

     1. The private-key information is encoded, yielding an octet string.
        Generators SHOULD use DER [X.690] and receivers MUST support BER
        [X.690], which also includes DER [X.690].

     2. The result of step 1 is encrypted with the secret key to give an
        octet string, the result of the encryption process.
-/
/-- RFC 5958 Section 3 step 1 imposes BER support on the plaintext, not
the outer EncryptedPrivateKeyInfo. The outer syntax has no specified
mandatory receiver encoding profile; both rule sets are represented. -/
def EpkiReceiver (reg : Charsets.Iso2022.Register)
    (dec : Bytes → Except Error EncryptedPrivateKeyInfo) : Prop :=
  reg.Extends ∧ reg.Sound ∧ ∃ r, (encryptedPrivateKeyInfo reg).Decoder r dec

/- RFC text (verbatim):
RFC 5915 4:
  4.  Other Considerations

     When generating a transfer encoding, generators SHOULD use
     Distinguished Encoding Rules (DER) [X.690] and receivers SHOULD be
     prepared to handle Basic Encoding Rules (BER) [X.690] and DER
     [X.690].

     Section 1 described a format for transporting EC private keys (i.e.,
     converting ECPrivateKey to PrivateKeyInfo [PKCS#8]); however, this
     format can also be used for local storage.

     Local storage of an unencrypted ECPrivateKey object is out of scope
     of this document.  However, one popular format uses the .pem file
     extension.  It is the PEM encoding, which is the Base64 encoding (see
     Section 4 of [RFC4648]), of the DER-encoded ECPrivateKey object that
     is sandwiched between:

     -----BEGIN EC PRIVATE KEY-----
     -----END EC PRIVATE KEY-----

     Another local storage format uses the .der file extension.  In this
     case, it is a DER [X.690] encoding of the ECPrivateKey object.

     Local storage of an encrypted ECPrivateKey object is out of scope of
     this document.  However, ECPrivateKey should be the format for the
     plaintext key being encrypted.  DER [X.690] encoding the ECPrivateKey
     will promote interoperability if the key is encrypted for transport
     to another party.  PEM encoding the DER-encoded ECPrivateKey is
     common; "Proc-Type:" and "DEK-INFO:" fields [RFC1421] followed by the
     DER-encoded ECPrivateKey are sandwiched between:

     -----BEGIN EC PRIVATE KEY-----
     -----END EC PRIVATE KEY-----
-/
/-- RFC 5915 Section 4: receivers "SHOULD be prepared to handle Basic Encoding
Rules (BER) [X.690] and DER". BER handling is a SHOULD, so a stand-alone
ECPrivateKey decoder conforms under either rule set. -/
def EcKeyReceiver (km : KeyMath) (dec : Bytes → Except Error EcKeyValue) : Prop :=
  ∃ r, (ecPrivateKey km).Decoder r dec


end Keys

end
