import Tls.Spec.ProtoSpec

section

/-!
# The key schedule bound to the connection (RFC 8446 7.1, 7.2, 7.3, 7.5, 4.6.1)

`TlsProtoSpec` takes the outputs of the key schedule as inputs: the Base
Keys of Finished (`HandshakeEnvironment.keys`), the binder keys
(`binderKey`), the early traffic material (`earlyEncrypt`, `earlyDecrypt`,
`earlyIv`) and the record protection of each traffic key (`ReadCrypto`,
`encrypt`, `iv`). This file states what §7 makes each of them, from the
same primitives `TlsProtoSpec` takes (`HashFns`: Hash, HMAC and
HKDF-Expand-Label) and the actual messages of the connection
(`historyMessages`, `transcriptHash`, with the message_hash rule of §4.4.1).

The PSKs the endpoint knows and the private key behind each key share it
sent are inputs (`ScheduleInputs`). The (EC)DHE shared secret is the §7.4
agreement of that private key with the peer's share, computed by the
shared crypto specification (`CryptoSpec.NamedGroup.group`, `DheOk`), and
the AEAD of each cipher suite is the one Appendix B.4 names (`suiteAead`).

| RFC section | Rule | Definition |
| --- | --- | --- |
| 7.1; 5869 2.2 | HKDF-Extract is HMAC with the salt as key; Derive-Secret is HKDF-Expand-Label over the transcript hash; an absent secret is Hash.length zeros. | `hkdfExtract`, `deriveSecret`, `zeroSecret` |
| 7.1 | The Early, Handshake and Master Secrets chain through Derive-Secret(., "derived", ""), with the PSK and the (EC)DHE shared secret as IKM. | `earlySecret`, `handshakeSecret`, `masterSecret`, `SelectedPsk`, `DheOk` |
| 4.2.8, 4.2.8.1, 4.2.8.2, 7.4 | The endpoint's key share is the public key of its private key; the (EC)DHE shared secret is the group's agreement of that private key with the peer's share, which refuses an invalid peer value and an all-zero X25519 or X448 result. | `namedGroup`, `DheOk` (the algorithms: `CryptoSpec.NamedGroup.group`) |
| 7.1, 4.2.11.2 | binder_key uses "ext binder" for external and "res binder" for resumption PSKs. | `binderKey`, `KeyScheduleBound` |
| 7.1, 4.2.10 | client_early_traffic_secret is over ClientHello with the first PSK. | `earlyTrafficSecret`, `KeyScheduleBound` |
| 7.1, 4.4 | Handshake traffic secrets are over ClientHello...ServerHello; application traffic secrets over ClientHello...server Finished; they are the Base Keys of Finished. | `throughServerHello`, `throughServerFinished`, `KeyScheduleBound` |
| 7.2 | application_traffic_secret_N+1 is HKDF-Expand-Label(application_traffic_secret_N, "traffic upd", "", Hash.length). | `nextTrafficSecret`, `applicationSecret` |
| 7.3, 5.2, 5.3 | Each record type's write_key and write_iv come from its sender's traffic secret; records are protected with the AEAD under them. | `writeKey`, `writeIv`, `AeadFns`, `suiteAead`, `TrafficKeysOk`, `KeyScheduleBound` |
| 7.5 | The exporter uses exporter_master_secret unless the application asks for the early one; no context equals an empty context. | `ExporterSecret`, `exporterValue`, `ExporterOk` |
| 4.6.1, 7.1 | A ticket's PSK is HKDF-Expand-Label(resumption_master_secret, "resumption", ticket_nonce, Hash.length), resumption_master_secret over ClientHello...client Finished. | `ticketPsk`, `throughClientFinished`, `TicketPskOk` |
-/

namespace Tls

/- RFC text (verbatim):
RFC 5869 2.2:
   HKDF-Extract(salt, IKM) -> PRK

   Options:
      Hash     a hash function; HashLen denotes the length of the
               hash function output in octets

   Inputs:
      salt     optional salt value (a non-secret random value);
               if not provided, it is set to a string of HashLen zeros.
      IKM      input keying material

   Output:
      PRK      a pseudorandom key (of HashLen octets)

   The output PRK is calculated as follows:

   PRK = HMAC-Hash(salt, IKM)

RFC 8446 7.1:
   The key derivation process makes use of the HKDF-Extract and
   HKDF-Expand functions as defined for HKDF [RFC5869], as well as the
   functions defined below:
-/
/-- HKDF-Extract(salt, IKM) = HMAC-Hash(salt, IKM). -/
def hkdfExtract (f : HashFns) (salt ikm : Bytes) : Bytes :=
  f.hmac salt ikm

/- RFC text (verbatim):
RFC 8446 7.1:
   -  "0" indicates a string of Hash.length bytes set to zero.

RFC 8446 7.1:
   If a given secret is not available, then the 0-value consisting of a
   string of Hash.length bytes set to zeros is used.  Note that this
   does not mean skipping rounds, so if PSK is not in use, Early Secret
   will still be HKDF-Extract(0, 0).  For the computation of the
-/
/-- The 0-value: Hash.length bytes set to zero. -/
def zeroSecret (h : HashAlg) : Bytes :=
  List.replicate h.length 0

/- RFC text (verbatim):
RFC 8446 7.1:
       Derive-Secret(Secret, Label, Messages) =
            HKDF-Expand-Label(Secret, Label,
                              Transcript-Hash(Messages), Hash.length)

   The Hash function used by Transcript-Hash and HKDF is the cipher
   suite hash algorithm.  Hash.length is its output length in bytes.
   Messages is the concatenation of the indicated handshake messages,
   including the handshake message type and length fields, but not
   including record layer headers.  Note that in some cases a zero-
   length Context (indicated by "") is passed to HKDF-Expand-Label.  The
   labels specified in this document are all ASCII strings and do not
   include a trailing NUL byte.
-/
/-- Derive-Secret(Secret, Label, Messages), with `msgs` the handshake
messages the transcript covers. -/
def deriveSecret (h : HashAlg) (f : HashFns) (secret label : Bytes) (msgs : List Handshake) :
    Bytes :=
  f.expandLabel secret label (transcriptHash f.hash msgs) h.length

/- RFC text (verbatim):
RFC 8446 7.1:
   Keys are derived from two input secrets using the HKDF-Extract and
   Derive-Secret functions.  The general pattern for adding a new secret
   is to use HKDF-Extract with the Salt being the current secret state
   and the Input Keying Material (IKM) being the new secret to be added.
   In this version of TLS 1.3, the two input secrets are:

   -  PSK (a pre-shared key established externally or derived from the
      resumption_master_secret value from a previous connection)

   -  (EC)DHE shared secret (Section 7.4)

RFC 8446 7.1:
             0
             |
             v
   PSK ->  HKDF-Extract = Early Secret

RFC 8446 7.1:
   If a given secret is not available, then the 0-value consisting of a
   string of Hash.length bytes set to zeros is used.  Note that this
   does not mean skipping rounds, so if PSK is not in use, Early Secret
   will still be HKDF-Extract(0, 0).  For the computation of the
-/
/-- Early Secret = HKDF-Extract(0, PSK), with the 0-value when no PSK is
in use. -/
def earlySecret (h : HashAlg) (f : HashFns) (psk : Option Bytes) : Bytes :=
  hkdfExtract f (zeroSecret h) (psk.getD (zeroSecret h))

/- RFC text (verbatim):
RFC 8446 7.1:
             v
       Derive-Secret(., "derived", "")
             |
             v
   (EC)DHE -> HKDF-Extract = Handshake Secret

RFC 8446 7.1:
   If a given secret is not available, then the 0-value consisting of a
   string of Hash.length bytes set to zeros is used.  Note that this
   does not mean skipping rounds, so if PSK is not in use, Early Secret
   will still be HKDF-Extract(0, 0).  For the computation of the
-/
/-- Handshake Secret = HKDF-Extract(Derive-Secret(Early Secret, "derived",
""), (EC)DHE), with the 0-value when no (EC)DHE secret is in use. -/
def handshakeSecret (h : HashAlg) (f : HashFns) (early : Bytes) (dhe : Option Bytes) : Bytes :=
  hkdfExtract f (deriveSecret h f early "derived".toUTF8.toList []) (dhe.getD (zeroSecret h))

/- RFC text (verbatim):
RFC 8446 7.1:
             v
       Derive-Secret(., "derived", "")
             |
             v
   0 -> HKDF-Extract = Master Secret
-/
/-- Master Secret = HKDF-Extract(Derive-Secret(Handshake Secret, "derived",
""), 0). -/
def masterSecret (h : HashAlg) (f : HashFns) (handshake : Bytes) : Bytes :=
  hkdfExtract f (deriveSecret h f handshake "derived".toUTF8.toList []) (zeroSecret h)

/- RFC text (verbatim):
RFC 8446 7.1:
   -  PSK (a pre-shared key established externally or derived from the
      resumption_master_secret value from a previous connection)

RFC 8446 7.1:
   will still be HKDF-Extract(0, 0).  For the computation of the
   binder_key, the label is "ext binder" for external PSKs (those
   provisioned outside of TLS) and "res binder" for resumption PSKs
   (those provisioned as the resumption master secret of a previous
   handshake).  The different labels prevent the substitution of one
   type of PSK for the other.
-/
/-- A PSK known to the endpoint, by identity: its secret, its hash
(§4.2.11: "Each PSK is associated with a single Hash algorithm"), and
whether it is a resumption PSK (provisioned as a ticket's PSK, `ticketPsk`,
of a previous handshake) rather than an external one. -/
structure SchedulePsk where
  secret : Bytes
  hash : HashAlg
  resumption : Bool

/- RFC text (verbatim):
RFC 8446 5.2:
   Since the ciphers might incorporate padding, the amount of overhead
   could vary with different lengths of plaintext.  Symbolically,

      AEADEncrypted =
          AEAD-Encrypt(write_key, nonce, additional_data, plaintext)

   The encrypted_record field of TLSCiphertext is set to AEADEncrypted.

   In order to decrypt and verify, the cipher takes as input the key,
   nonce, additional data, and the AEADEncrypted value.  The output is
   either the plaintext or an error indicating that the decryption
   failed.  There is no separate integrity check.  Symbolically,

      plaintext of encrypted_record =
          AEAD-Decrypt(peer_write_key, nonce,
                       additional_data, AEADEncrypted)

RFC 8446 5.3:
   Each AEAD algorithm will specify a range of possible lengths for the
   per-record nonce, from N_MIN bytes to N_MAX bytes of input [RFC5116].
   The length of the TLS per-record nonce (iv_length) is set to the
   larger of 8 bytes and N_MIN for the AEAD algorithm (see [RFC5116],
   Section 4).  An AEAD algorithm where N_MAX is less than 8 bytes
-/
/-- The AEAD algorithm of a cipher suite: its key length, its N_MIN, and
AEAD-Encrypt and AEAD-Decrypt taking the key, the nonce, the additional
data and the input. -/
structure AeadFns where
  keyLength : Nat
  nMin : Nat
  encrypt : Bytes → Bytes → Bytes → Bytes → Bytes
  decrypt : Bytes → Bytes → Bytes → Bytes → Option Bytes

/- RFC text (verbatim):
RFC 8446 Appendix B.4:
  A symmetric cipher suite defines the pair of the AEAD algorithm and
  hash algorithm to be used with HKDF.  Cipher suite names follow the
  naming convention:

RFC 8446 Appendix B.4:
              +------------------------------+-------------+
              | Description                  | Value       |
              +------------------------------+-------------+
              | TLS_AES_128_GCM_SHA256       | {0x13,0x01} |
              |                              |             |
              | TLS_AES_256_GCM_SHA384       | {0x13,0x02} |
              |                              |             |
              | TLS_CHACHA20_POLY1305_SHA256 | {0x13,0x03} |
              |                              |             |
              | TLS_AES_128_CCM_SHA256       | {0x13,0x04} |
              |                              |             |
              | TLS_AES_128_CCM_8_SHA256     | {0x13,0x05} |
              +------------------------------+-------------+

RFC 8446 Appendix B.4:
  The corresponding AEAD algorithms AEAD_AES_128_GCM, AEAD_AES_256_GCM,
  and AEAD_AES_128_CCM are defined in [RFC5116].
  AEAD_CHACHA20_POLY1305 is defined in [RFC8439].  AEAD_AES_128_CCM_8
  is defined in [RFC6655].  The corresponding hash algorithms are
  defined in [SHS].
-/
/-- Appendix B.4: the AEAD algorithm of each TLS 1.3 cipher suite. -/
def suiteAeadAlg (s : UInt16) : Option CryptoSpec.AeadAlg :=
  if s = Suite.aes128GcmSha256 then some .aes128Gcm
  else if s = Suite.aes256GcmSha384 then some .aes256Gcm
  else if s = Suite.chacha20Poly1305Sha256 then some .chacha20Poly1305
  else if s = Suite.aes128CcmSha256 then some .aes128Ccm
  else if s = Suite.aes128Ccm8Sha256 then some .aes128Ccm8
  else none

/-- The AEAD of cipher suite `s`: the algorithm Appendix B.4 names, as the
shared crypto specification states it (`CryptoSpec.AeadAlg.reference`). A
suite with no TLS 1.3 AEAD protects nothing: it encrypts to nothing and
decrypts nothing. -/
def suiteAead (s : UInt16) : AeadFns :=
  match suiteAeadAlg s with
  | some alg =>
    { keyLength := alg.params.keyLen
      nMin := alg.params.nMin
      encrypt := fun key nonce aad input =>
        ofWire ((alg.reference.encrypt (X509Spec.Algorithms.toWire key)
          (X509Spec.Algorithms.toWire nonce) (X509Spec.Algorithms.toWire input)
          (X509Spec.Algorithms.toWire aad)).getD [])
      decrypt := fun key nonce aad input =>
        (alg.reference.decrypt (X509Spec.Algorithms.toWire key)
          (X509Spec.Algorithms.toWire nonce) (X509Spec.Algorithms.toWire input)
          (X509Spec.Algorithms.toWire aad)).map ofWire }
  | none => ⟨0, 0, fun _ _ _ _ => [], fun _ _ _ _ => none⟩

/- RFC text (verbatim):
RFC 8446 7.1:
   Keys are derived from two input secrets using the HKDF-Extract and
   Derive-Secret functions.  The general pattern for adding a new secret
   is to use HKDF-Extract with the Salt being the current secret state
   and the Input Keying Material (IKM) being the new secret to be added.
   In this version of TLS 1.3, the two input secrets are:

   -  PSK (a pre-shared key established externally or derived from the
      resumption_master_secret value from a previous connection)

   -  (EC)DHE shared secret (Section 7.4)
-/
/-- The inputs of the key schedule for one connection: the PSKs the
endpoint knows, by identity; the private key behind the key share the
endpoint sent in each group (§4.2.8.1 X, §4.2.8.2 and §7.4.2 the secret
key); and the (EC)DHE shared secret, if one was computed, which `DheOk`
fixes as the §7.4 agreement of that private key with the peer's share. -/
structure ScheduleInputs where
  psk : Bytes → Option SchedulePsk
  privateKey : UInt16 → Option Bytes
  dhe : Option Bytes

/- RFC text (verbatim):
RFC 8446 7.1:
             +-----> Derive-Secret(., "ext binder" | "res binder", "")
             |                     = binder_key

RFC 8446 7.1:
   will still be HKDF-Extract(0, 0).  For the computation of the
   binder_key, the label is "ext binder" for external PSKs (those
   provisioned outside of TLS) and "res binder" for resumption PSKs
   (those provisioned as the resumption master secret of a previous
   handshake).  The different labels prevent the substitution of one
   type of PSK for the other.
-/
/-- binder_key = Derive-Secret(Early Secret, "ext binder" | "res binder",
"") of the PSK `p`, with the PSK's hash `h`. -/
def binderKey (h : HashAlg) (f : HashFns) (p : SchedulePsk) : Bytes :=
  deriveSecret h f (earlySecret h f (some p.secret))
    (if p.resumption then "res binder".toUTF8.toList else "ext binder".toUTF8.toList) []

/- RFC text (verbatim):
RFC 8446 7.1:
             +-----> Derive-Secret(., "c e traffic", ClientHello)
             |                     = client_early_traffic_secret

RFC 8446 4.2.10:
   connection which established the PSK.  The PSK used to encrypt the
   early data MUST be the first PSK listed in the client's
   "pre_shared_key" extension.
-/
/-- client_early_traffic_secret = Derive-Secret(Early Secret, "c e
traffic", ClientHello), for the PSK `p` and the first ClientHello `ch`. -/
def earlyTrafficSecret (h : HashAlg) (f : HashFns) (p : SchedulePsk) (ch : ClientHello) : Bytes :=
  deriveSecret h f (earlySecret h f (some p.secret)) "c e traffic".toUTF8.toList [clientHelloMsg ch]

/- RFC text (verbatim):
RFC 8446 7.2:
       application_traffic_secret_N+1 =
           HKDF-Expand-Label(application_traffic_secret_N,
                             "traffic upd", "", Hash.length)
-/
/-- application_traffic_secret_N+1 from application_traffic_secret_N. -/
def nextTrafficSecret (h : HashAlg) (f : HashFns) (secret : Bytes) : Bytes :=
  f.expandLabel secret "traffic upd".toUTF8.toList [] h.length

/- RFC text (verbatim):
RFC 8446 7.2:
   Once the handshake is complete, it is possible for either side to
   update its sending traffic keys using the KeyUpdate handshake message
   defined in Section 4.6.3.  The next generation of traffic keys is
   computed by generating client_/server_application_traffic_secret_N+1
   from client_/server_application_traffic_secret_N as described in this
   section and then re-deriving the traffic keys as described in
   Section 7.3.
-/
/-- application_traffic_secret_N, from application_traffic_secret_0. -/
def applicationSecret (h : HashAlg) (f : HashFns) (secret0 : Bytes) : Nat → Bytes
  | 0 => secret0
  | n + 1 => nextTrafficSecret h f (applicationSecret h f secret0 n)

/- RFC text (verbatim):
RFC 8446 7.3:
   [sender]_write_key = HKDF-Expand-Label(Secret, "key", "", key_length)
   [sender]_write_iv  = HKDF-Expand-Label(Secret, "iv", "", iv_length)
-/
/-- [sender]_write_key = HKDF-Expand-Label(Secret, "key", "", key_length). -/
def writeKey (f : HashFns) (secret : Bytes) (keyLength : Nat) : Bytes :=
  f.expandLabel secret "key".toUTF8.toList [] keyLength

/- RFC text (verbatim):
RFC 8446 7.3:
   [sender]_write_key = HKDF-Expand-Label(Secret, "key", "", key_length)
   [sender]_write_iv  = HKDF-Expand-Label(Secret, "iv", "", iv_length)

RFC 8446 5.3:
   Each AEAD algorithm will specify a range of possible lengths for the
   per-record nonce, from N_MIN bytes to N_MAX bytes of input [RFC5116].
   The length of the TLS per-record nonce (iv_length) is set to the
   larger of 8 bytes and N_MIN for the AEAD algorithm (see [RFC5116],
   Section 4).  An AEAD algorithm where N_MAX is less than 8 bytes
-/
/-- [sender]_write_iv = HKDF-Expand-Label(Secret, "iv", "", iv_length). -/
def writeIv (f : HashFns) (secret : Bytes) (ivLen : Nat) : Bytes :=
  f.expandLabel secret "iv".toUTF8.toList [] ivLen

/- No RFC rule: the messages through the `n`-th (from zero) message satisfying `p`, if it exists -/
def throughNth (p : Handshake → Bool) : Nat → List Handshake → Option (List Handshake)
  | _, [] => none
  | n, m :: rest =>
    if p m then
      match n with
      | 0 => some [m]
      | k + 1 => (throughNth p k rest).map (m :: ·)
    else (throughNth p n rest).map (m :: ·)

/- RFC text (verbatim):
RFC 8446 7.1:
             +-----> Derive-Secret(., "c hs traffic",
             |                     ClientHello...ServerHello)
             |                     = client_handshake_traffic_secret
             |
             +-----> Derive-Secret(., "s hs traffic",
             |                     ClientHello...ServerHello)
             |                     = server_handshake_traffic_secret
-/
/-- ClientHello...ServerHello: the main handshake through the ServerHello
(not a HelloRetryRequest). -/
def throughServerHello (msgs : List Handshake) : Option (List Handshake) :=
  throughNth (fun m => m.msgType == HsType.serverHello && !m.isRetry) 0 msgs

/- RFC text (verbatim):
RFC 8446 7.1:
             +-----> Derive-Secret(., "c ap traffic",
             |                     ClientHello...server Finished)
             |                     = client_application_traffic_secret_0
             |
             +-----> Derive-Secret(., "s ap traffic",
             |                     ClientHello...server Finished)
             |                     = server_application_traffic_secret_0
             |
             +-----> Derive-Secret(., "exp master",
             |                     ClientHello...server Finished)
             |                     = exporter_master_secret
-/
/-- ClientHello...server Finished: the main handshake through the first
Finished, which is the server's. -/
def throughServerFinished (msgs : List Handshake) : Option (List Handshake) :=
  throughNth (fun m => m.msgType == HsType.finished) 0 msgs

/- RFC text (verbatim):
RFC 8446 7.1:
             +-----> Derive-Secret(., "res master",
                                   ClientHello...client Finished)
                                   = resumption_master_secret
-/
/-- ClientHello...client Finished: the main handshake through the second
Finished, which is the client's. -/
def throughClientFinished (msgs : List Handshake) : Option (List Handshake) :=
  throughNth (fun m => m.msgType == HsType.finished) 1 msgs

/- RFC text (verbatim):
RFC 8446 7.1:
   Keys are derived from two input secrets using the HKDF-Extract and
   Derive-Secret functions.  The general pattern for adding a new secret
   is to use HKDF-Extract with the Salt being the current secret state
   and the Input Keying Material (IKM) being the new secret to be added.
   In this version of TLS 1.3, the two input secrets are:

   -  PSK (a pre-shared key established externally or derived from the
      resumption_master_secret value from a previous connection)

RFC 8446 7.1:
   There are multiple potential Early Secret values, depending on which
   PSK the server ultimately selects.  The client will need to compute
   one for each potential PSK; if no PSK is selected, it will then need
   to compute the Early Secret corresponding to the zero PSK.
-/
/-- The PSK the connection's key schedule uses: the one the ServerHello
selects (its "pre_shared_key" selected_identity in the last ClientHello's
identities), or none when the ServerHello selects no PSK. -/
def SelectedPsk (inp : ScheduleInputs) (history : List HandshakeEvent)
    (psk : Option SchedulePsk) : Prop :=
  ∃ ch sh, (historyClientHellos history).getLast? = some ch ∧
    sh ∈ historyServerHellos history ∧ ¬ sh.IsRetry ∧
    ((¬ HasExt sh.exts ExtType.preSharedKey ∧ psk = none) ∨
      ∃ (i : UInt16) (o : OfferedPsks) (identity : PskIdentity) (q : SchedulePsk),
        ExtIs sh.exts ExtType.preSharedKey preSharedKeySH i ∧ OfferedPsksOf ch o ∧
        o.identities[i.toNat]? = some identity ∧ inp.psk identity.identity = some q ∧
        psk = some q)

/- RFC text (verbatim):
RFC 8446 7.1:
   -  PSK (a pre-shared key established externally or derived from the
      resumption_master_secret value from a previous connection)

   -  (EC)DHE shared secret (Section 7.4)

RFC 8446 7.1:
   If a given secret is not available, then the 0-value consisting of a
   string of Hash.length bytes set to zeros is used.  Note that this
   does not mean skipping rounds, so if PSK is not in use, Early Secret
   will still be HKDF-Extract(0, 0).  For the computation of the
-/
/-- RFC 8446 §4.2.7: the named group of each code point, as the shared
crypto specification states its key agreement (`CryptoSpec.NamedGroup`).
Other code points (GREASE, private use, unassigned) name no group here. -/
def namedGroup (g : UInt16) : Option CryptoSpec.NamedGroup :=
  if g = Group.secp256r1 then some .secp256r1
  else if g = Group.secp384r1 then some .secp384r1
  else if g = Group.secp521r1 then some .secp521r1
  else if g = Group.x25519 then some .x25519
  else if g = Group.x448 then some .x448
  else if g = Group.ffdhe2048 then some .ffdhe2048
  else if g = Group.ffdhe3072 then some .ffdhe3072
  else if g = Group.ffdhe4096 then some .ffdhe4096
  else if g = Group.ffdhe6144 then some .ffdhe6144
  else if g = Group.ffdhe8192 then some .ffdhe8192
  else none

/- RFC text (verbatim):
RFC 8446 4.2.8:
   key_exchange:  Key exchange information.  The contents of this field
      are determined by the specified group and its corresponding
      definition.  Finite Field Diffie-Hellman [DH76] parameters are
      described in Section 4.2.8.1; Elliptic Curve Diffie-Hellman
      parameters are described in Section 4.2.8.2.

RFC 8446 4.2.8:
   server_share:  A single KeyShareEntry value that is in the same group
      as one of the client's shares.

RFC 8446 4.2.8.1:
   The opaque value contains the Diffie-Hellman
   public value (Y = g^X mod p) for the specified group (see [RFC7919]
   for group definitions) encoded as a big-endian integer and padded to
   the left with zeros to the size of p in bytes.

RFC 8446 4.2.8.1:
   Peers MUST validate each other's public key Y by ensuring that 1 < Y
   < p-1.  This check ensures that the remote peer is properly behaved
   and isn't forcing the local system into a small subgroup.

RFC 8446 4.2.8.2:
   For the curves secp256r1, secp384r1, and secp521r1, peers MUST
   validate each other's public value Q by ensuring that the point is a
   valid point on the elliptic curve.

RFC 8446 7.4.1:
   For finite field groups, a conventional Diffie-Hellman [DH76]
   computation is performed.  The negotiated key (Z) is converted to a
   byte string by encoding in big-endian form and left-padded with zeros
   up to the size of the prime.  This byte string is used as the shared
   secret in the key schedule as specified above.  Note that this
   construction differs from previous versions of TLS which removed
   leading zeros.

RFC 8446 7.4.2:
   For secp256r1, secp384r1, and secp521r1, ECDH calculations (including
   parameter and key generation as well as the shared secret
   calculation) are performed according to [IEEE1363] using the
   ECKAS-DH1 scheme with the identity map as the key derivation function
   (KDF), so that the shared secret is the x-coordinate of the ECDH
   shared secret elliptic curve point represented as an octet string.

RFC 8446 7.4.2:
   For X25519 and X448, the ECDH calculations are as follows:

   -  The public key to put into the KeyShareEntry.key_exchange
      structure is the result of applying the ECDH scalar multiplication
      function to the secret key of appropriate length (into scalar
      input) and the standard public basepoint (into u-coordinate point
      input).

   -  The ECDH shared secret is the result of applying the ECDH scalar
      multiplication function to the secret key (into scalar input) and
      the peer's public key (into u-coordinate point input).  The output
      is used raw, with no processing.

RFC 8446 7.4.2:
   Implementations MUST check whether the computed
   Diffie-Hellman shared secret is the all-zero value and abort if so, as
   described in Section 6 of [RFC7748].
-/
/-- §4.2.8, §7.4: the (EC)DHE input is present exactly when the ServerHello
carries a "key_share". Then the server's share and the client's share in
the same group (in the ClientHello the ServerHello answers) are the two
public values; the local endpoint's own one is the public key of its
private key in that group (§4.2.8.1 Y = g^X mod p; §7.4.2 the scalar
multiplication of the secret key and the basepoint), and the shared secret
is the group's agreement of that private key with the peer's public value
(§7.4.1, §7.4.2), as `CryptoSpec.NamedGroup.group` computes it: it refuses a
peer value that fails the §4.2.8.1 and §4.2.8.2 validation and an all-zero
X25519 or X448 result (§7.4.2), so a connection whose agreement is refused
has no (EC)DHE secret and cannot meet this rule. -/
def DheOk (inp : ScheduleInputs) (localServer : Bool) (history : List HandshakeEvent) : Prop :=
  ∀ sh ∈ historyServerHellos history, ¬ sh.IsRetry →
    (¬ HasExt sh.exts ExtType.keyShare ∧ inp.dhe = none) ∨
    ∃ (e : KeyShareEntry) (ng : CryptoSpec.NamedGroup) (ch : ClientHello)
      (shares : List KeyShareEntry) (c : KeyShareEntry) (priv : Bytes) (s : Wire.Bytes),
      ExtIs sh.exts ExtType.keyShare keyShareSH e ∧ namedGroup e.group = some ng ∧
      (historyClientHellos history).getLast? = some ch ∧
      ExtIs ch.exts ExtType.keyShare keyShareCH shares ∧ c ∈ shares ∧ c.group = e.group ∧
      inp.privateKey e.group = some priv ∧
      ng.group.PrivateKeyOk (X509Spec.Algorithms.toWire priv) ∧
      (if localServer then e else c).keyExchange =
        ofWire (ng.group.publicKey (X509Spec.Algorithms.toWire priv)) ∧
      ng.group.agree (X509Spec.Algorithms.toWire priv)
        (X509Spec.Algorithms.toWire (if localServer then c else e).keyExchange) = some s ∧
      inp.dhe = some (ofWire s)

/- RFC text (verbatim):
RFC 8446 7.3:
   [sender]_write_key = HKDF-Expand-Label(Secret, "key", "", key_length)
   [sender]_write_iv  = HKDF-Expand-Label(Secret, "iv", "", iv_length)

   [sender] denotes the sending side.  The value of Secret for each
   record type is shown in the table below.

       +-------------------+---------------------------------------+
       | Record Type       | Secret                                |
       +-------------------+---------------------------------------+
       | 0-RTT Application | client_early_traffic_secret           |
       |                   |                                       |
       | Handshake         | [sender]_handshake_traffic_secret     |
       |                   |                                       |
       | Application Data  | [sender]_application_traffic_secret_N |
       +-------------------+---------------------------------------+

RFC 8446 5.2:
   Since the ciphers might incorporate padding, the amount of overhead
   could vary with different lengths of plaintext.  Symbolically,

      AEADEncrypted =
          AEAD-Encrypt(write_key, nonce, additional_data, plaintext)

   The encrypted_record field of TLSCiphertext is set to AEADEncrypted.

   In order to decrypt and verify, the cipher takes as input the key,
   nonce, additional data, and the AEADEncrypted value.  The output is
   either the plaintext or an error indicating that the decryption
   failed.  There is no separate integrity check.  Symbolically,

      plaintext of encrypted_record =
          AEAD-Decrypt(peer_write_key, nonce,
                       additional_data, AEADEncrypted)
-/
/-- The record protection of traffic key `k`: received records are opened
with the peer's write_key and write_iv and sent records sealed with the
local ones, each derived from that side's traffic secret
(`secretOf server`). -/
def TrafficKeysOk (f : HashFns) (a : AeadFns) (rc : ReadCrypto)
    (encrypt : TrafficKey → Bytes → Bytes → Bytes → Bytes) (iv : TrafficKey → Bytes)
    (localServer : Bool) (k : TrafficKey) (secretOf : Bool → Bytes) : Prop :=
  rc.decrypt k = a.decrypt (writeKey f (secretOf (!localServer)) a.keyLength) ∧
  rc.iv k = writeIv f (secretOf (!localServer)) (ivLength a.nMin) ∧
  encrypt k = a.encrypt (writeKey f (secretOf localServer) a.keyLength) ∧
  iv k = writeIv f (secretOf localServer) (ivLength a.nMin)

/- RFC text (verbatim):
RFC 8446 7.1:
   The Hash function used by Transcript-Hash and HKDF is the cipher
   suite hash algorithm.  Hash.length is its output length in bytes.
   Messages is the concatenation of the indicated handshake messages,
   including the handshake message type and length fields, but not
   including record layer headers.  Note that in some cases a zero-

RFC 8446 7.1:
             0
             |
             v
   PSK ->  HKDF-Extract = Early Secret
             |
             +-----> Derive-Secret(., "ext binder" | "res binder", "")
             |                     = binder_key
             |
             +-----> Derive-Secret(., "c e traffic", ClientHello)
             |                     = client_early_traffic_secret
             |
             +-----> Derive-Secret(., "e exp master", ClientHello)
             |                     = early_exporter_master_secret
             v
       Derive-Secret(., "derived", "")
             |
             v
   (EC)DHE -> HKDF-Extract = Handshake Secret
             |
             +-----> Derive-Secret(., "c hs traffic",
             |                     ClientHello...ServerHello)
             |                     = client_handshake_traffic_secret
             |
             +-----> Derive-Secret(., "s hs traffic",
             |                     ClientHello...ServerHello)
             |                     = server_handshake_traffic_secret
             v
       Derive-Secret(., "derived", "")
             |
             v
   0 -> HKDF-Extract = Master Secret
             |
             +-----> Derive-Secret(., "c ap traffic",
             |                     ClientHello...server Finished)
             |                     = client_application_traffic_secret_0
             |
             +-----> Derive-Secret(., "s ap traffic",
             |                     ClientHello...server Finished)
             |                     = server_application_traffic_secret_0
             |
             +-----> Derive-Secret(., "exp master",
             |                     ClientHello...server Finished)
             |                     = exporter_master_secret
             |
             +-----> Derive-Secret(., "res master",
                                   ClientHello...client Finished)
                                   = resumption_master_secret

RFC 8446 7.1:
   will still be HKDF-Extract(0, 0).  For the computation of the
   binder_key, the label is "ext binder" for external PSKs (those
   provisioned outside of TLS) and "res binder" for resumption PSKs
   (those provisioned as the resumption master secret of a previous
   handshake).  The different labels prevent the substitution of one
   type of PSK for the other.

RFC 8446 7.3:
   [sender] denotes the sending side.  The value of Secret for each
   record type is shown in the table below.

       +-------------------+---------------------------------------+
       | Record Type       | Secret                                |
       +-------------------+---------------------------------------+
       | 0-RTT Application | client_early_traffic_secret           |
       |                   |                                       |
       | Handshake         | [sender]_handshake_traffic_secret     |
       |                   |                                       |
       | Application Data  | [sender]_application_traffic_secret_N |
       +-------------------+---------------------------------------+

   All the traffic keying material is recomputed whenever the underlying
   Secret changes (e.g., when changing from the handshake to Application
   Data keys or upon a key update).

RFC 8446 4.2.10:
   connection which established the PSK.  The PSK used to encrypt the
   early data MUST be the first PSK listed in the client's
   "pre_shared_key" extension.
-/
/-- The key schedule of the connection with message log `history`, for the
endpoint `localServer`: the PSK hashes the environment uses are the PSKs'
own; binder keys, early traffic material, the Base Keys of Finished and the
record protection of the handshake and application traffic keys are the
values §7.1 to §7.3 derive. The hash is the final ServerHello's cipher
suite hash (§7.1 "the cipher suite hash algorithm"); the early material
uses the PSK's hash and the suite stored with it. -/
def KeyScheduleBound (inp : ScheduleInputs) (env : HandshakeEnvironment) (localServer : Bool)
    (rc : ReadCrypto) (encrypt : TrafficKey → Bytes → Bytes → Bytes → Bytes)
    (iv : TrafficKey → Bytes) (history : List HandshakeEvent) : Prop :=
  (localServer = true → ∀ identity, env.knownPskHash identity = (inp.psk identity).map (·.hash)) ∧
  (localServer = false →
    ∀ identity q, inp.psk identity = some q → env.clientPskHash identity = q.hash) ∧
  (∀ identity q, inp.psk identity = some q →
    env.binderKey identity = binderKey q.hash (env.hashFns q.hash) q) ∧
  (∀ identity suite q ch, inp.psk identity = some q → suiteHash suite = some q.hash →
    (historyClientHellos history).head? = some ch →
    env.earlyEncrypt identity suite = (suiteAead suite).encrypt
      (writeKey (env.hashFns q.hash) (earlyTrafficSecret q.hash (env.hashFns q.hash) q ch)
        (suiteAead suite).keyLength) ∧
    env.earlyDecrypt identity suite = (suiteAead suite).decrypt
      (writeKey (env.hashFns q.hash) (earlyTrafficSecret q.hash (env.hashFns q.hash) q ch)
        (suiteAead suite).keyLength) ∧
    env.earlyIv identity suite =
      writeIv (env.hashFns q.hash) (earlyTrafficSecret q.hash (env.hashFns q.hash) q ch)
        (ivLength (suiteAead suite).nMin)) ∧
  DheOk inp localServer history ∧
  ∀ sh h psk, sh ∈ historyServerHellos history → ¬ sh.IsRetry →
    suiteHash sh.cipherSuite = some h → SelectedPsk inp history psk →
    let f := env.hashFns h
    let a := suiteAead sh.cipherSuite
    let msgs := historyMessages (mainHistory history)
    let hs := handshakeSecret h f (earlySecret h f (psk.map (·.secret))) inp.dhe
    let ms := masterSecret h f hs
    (∀ m, throughServerHello msgs = some m →
      let secretOf := fun server : Bool =>
        deriveSecret h f hs
          (if server then "s hs traffic".toUTF8.toList else "c hs traffic".toUTF8.toList) m
      env.keys.clientHandshake = secretOf false ∧
      env.keys.serverHandshake = secretOf true ∧
      TrafficKeysOk f a rc encrypt iv localServer .handshake secretOf) ∧
    (∀ m, throughServerFinished msgs = some m → ∀ n,
      let secretOf := fun server : Bool =>
        applicationSecret h f
          (deriveSecret h f ms
            (if server then "s ap traffic".toUTF8.toList else "c ap traffic".toUTF8.toList) m) n
      env.keys.clientApplication n = secretOf false ∧
      TrafficKeysOk f a rc encrypt iv localServer (.application n) secretOf)

/- RFC text (verbatim):
RFC 8446 7.5:
   Where Secret is either the early_exporter_master_secret or the
   exporter_master_secret.  Implementations MUST use the
   exporter_master_secret unless explicitly specified by the
   application.  The early_exporter_master_secret is defined for use in
   settings where an exporter is needed for 0-RTT data.  A separate
   interface for the early exporter is RECOMMENDED; this avoids the
   exporter user accidentally using an early exporter when a regular one
   is desired or vice versa.
-/
/-- The secret an exporter call uses: `regular` is exporter_master_secret,
`early` is early_exporter_master_secret, which the application must ask for
explicitly. -/
inductive ExporterSecret where
  | regular
  | early

/- RFC text (verbatim):
RFC 8446 7.5:
   The exporter value is computed as:

   TLS-Exporter(label, context_value, key_length) =
       HKDF-Expand-Label(Derive-Secret(Secret, label, ""),
                         "exporter", Hash(context_value), key_length)
-/
/-- TLS-Exporter(label, context_value, key_length) under `secret`. -/
def exporterValue (h : HashAlg) (f : HashFns) (secret label contextValue : Bytes)
    (keyLength : Nat) : Bytes :=
  f.expandLabel (deriveSecret h f secret label []) "exporter".toUTF8.toList
    (f.hash contextValue) keyLength

/- RFC text (verbatim):
RFC 8446 7.5:
   The exporter value is computed as:

   TLS-Exporter(label, context_value, key_length) =
       HKDF-Expand-Label(Derive-Secret(Secret, label, ""),
                         "exporter", Hash(context_value), key_length)

   Where Secret is either the early_exporter_master_secret or the
   exporter_master_secret.  Implementations MUST use the
   exporter_master_secret unless explicitly specified by the
   application.  The early_exporter_master_secret is defined for use in
   settings where an exporter is needed for 0-RTT data.  A separate
   interface for the early exporter is RECOMMENDED; this avoids the
   exporter user accidentally using an early exporter when a regular one
   is desired or vice versa.

   If no context is provided, the context_value is zero length.
   Consequently, providing no context computes the same value as
   providing an empty context.  This is a change from previous versions
   of TLS where an empty context produced a different output than an

RFC 8446 7.1:
             +-----> Derive-Secret(., "e exp master", ClientHello)
             |                     = early_exporter_master_secret

RFC 8446 7.1:
             +-----> Derive-Secret(., "exp master",
             |                     ClientHello...server Finished)
             |                     = exporter_master_secret
-/
/-- §7.5: the value `out` an exporter call with label `label`, context
`context` (none when the application gives none) and length `keyLength`
returns. With `regular` (the default, "unless explicitly specified by the
application") it uses exporter_master_secret over ClientHello...server
Finished, so only once that Finished is in the log; with `early` it uses
early_exporter_master_secret of the first offered PSK over the first
ClientHello. An absent context computes the value of an empty one. -/
def ExporterOk (inp : ScheduleInputs) (env : HandshakeEnvironment)
    (history : List HandshakeEvent) (secret : ExporterSecret) (label : Bytes)
    (context : Option Bytes) (keyLength : Nat) (out : Bytes) : Prop :=
  match secret with
  | .regular =>
    ∃ sh h psk m, sh ∈ historyServerHellos history ∧ ¬ sh.IsRetry ∧
      suiteHash sh.cipherSuite = some h ∧ SelectedPsk inp history psk ∧
      throughServerFinished (historyMessages (mainHistory history)) = some m ∧
      out = exporterValue h (env.hashFns h)
        (deriveSecret h (env.hashFns h)
          (masterSecret h (env.hashFns h)
            (handshakeSecret h (env.hashFns h)
              (earlySecret h (env.hashFns h) (psk.map (·.secret))) inp.dhe))
          "exp master".toUTF8.toList m)
        label (context.getD []) keyLength
  | .early =>
    ∃ ch o first q, (historyClientHellos history).head? = some ch ∧ OfferedPsksOf ch o ∧
      o.identities.head? = some first ∧ inp.psk first.identity = some q ∧
      out = exporterValue q.hash (env.hashFns q.hash)
        (deriveSecret q.hash (env.hashFns q.hash)
          (earlySecret q.hash (env.hashFns q.hash) (some q.secret))
          "e exp master".toUTF8.toList [clientHelloMsg ch])
        label (context.getD []) keyLength

/- RFC text (verbatim):
RFC 8446 4.6.1:
   The PSK associated with the ticket is computed as:

       HKDF-Expand-Label(resumption_master_secret,
                        "resumption", ticket_nonce, Hash.length)
-/
/-- The PSK associated with a ticket of nonce `nonce`. -/
def ticketPsk (h : HashAlg) (f : HashFns) (resumptionMaster nonce : Bytes) : Bytes :=
  f.expandLabel resumptionMaster "resumption".toUTF8.toList nonce h.length

/- RFC text (verbatim):
RFC 8446 4.6.1:
   The PSK associated with the ticket is computed as:

       HKDF-Expand-Label(resumption_master_secret,
                        "resumption", ticket_nonce, Hash.length)

RFC 8446 7.1:
             +-----> Derive-Secret(., "res master",
                                   ClientHello...client Finished)
                                   = resumption_master_secret
-/
/-- §4.6.1: `psk` is the PSK of ticket `t` issued on the connection with
message log `history`: derived from that connection's
resumption_master_secret, over ClientHello...client Finished, and the
ticket's nonce. A resumption PSK of a later connection
(`SchedulePsk.resumption`) is such a value. -/
def TicketPskOk (inp : ScheduleInputs) (env : HandshakeEnvironment)
    (history : List HandshakeEvent) (t : NewSessionTicket) (psk : Bytes) : Prop :=
  ∃ sh h p m, sh ∈ historyServerHellos history ∧ ¬ sh.IsRetry ∧
    suiteHash sh.cipherSuite = some h ∧ SelectedPsk inp history p ∧
    throughClientFinished (historyMessages (mainHistory history)) = some m ∧
    psk = ticketPsk h (env.hashFns h)
      (deriveSecret h (env.hashFns h)
        (masterSecret h (env.hashFns h)
          (handshakeSecret h (env.hashFns h)
            (earlySecret h (env.hashFns h) (p.map (·.secret))) inp.dhe))
        "res master".toUTF8.toList m)
      t.ticketNonce

end Tls

end
