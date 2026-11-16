import CryptoSpec.Bytes
import CryptoSpec.Hash
import CryptoSpec.Hmac
import CryptoSpec.Hkdf
import CryptoSpec.Tls13
import CryptoSpec.Aead
import CryptoSpec.Quic
import CryptoSpec.Ssh
import CryptoSpec.Montgomery
import CryptoSpec.Signature
import CryptoSpec.Examples
import CryptoSpec.Obligations

/-!
# The crypto specification TLS, QUIC, SSH and the key formats share

What each cryptographic primitive must satisfy, and the constructions built
on them, in one place. Hashes, AEAD algorithms, block and stream ciphers and
signature schemes are parameters ("deps are trait params"): every
construction is stated, and its facts proved, for any parameter that meets
its `Valid` predicate. Concrete definitions are given where a protocol names
one function and the RFC prints examples: the FIPS 180-4 hashes, X25519 and
X448. The RFC examples are checked when the package builds
(`CryptoSpec.Examples`); examples for the parameter primitives are
obligations (`CryptoSpec.Obligations`).

Out of scope here, and owned by the protocol specifications: Transcript-Hash
and its HelloRetryRequest rule (RFC 8446 4.4.1), record and packet layout
(RFC 8446 5.1, 5.2; RFC 9001 5.4.1, 5.4.2), when keys change and sequence
numbers reset (RFC 8446 5.3, 4.6.3; RFC 9001 6), mpint encoding (RFC 4251
5), and which signature scheme or group is negotiated.

## MUST table

| Source | Rule | Stated by |
| --- | --- | --- |
| RFC 2104 2 | HMAC = H(K XOR opad, H(K XOR ipad, text)), steps (1) to (7); ipad = 0x36 and opad = 0x5C repeated B times | `hmac`, `ipad`, `opad` |
| RFC 2104 2, 3 | a key longer than B is hashed first; the key is padded with zeros to B | `hmacKey`, `length_hmacKey`, `hmacKey_zeros` |
| RFC 2104 2 | HMAC has the hash's output length | `length_hmac` |
| RFC 2104 5 | truncation keeps the leftmost t octets (a choice); t ≥ L/2 and ≥ 80 bits is recommended | `hmacTrunc`, `length_hmacTrunc`, `HmacTruncRecommended` |
| RFC 2104 3 | keys shorter than L are discouraged, not refused | `HmacKeyRecommended` |
| RFC 5869 2.2 | PRK = HMAC-Hash(salt, IKM); an absent salt is HashLen zeros | `hkdfExtract`, `length_hkdfExtract`, `hkdfExtract_none` |
| RFC 5869 2.3 | T(i) = HMAC-Hash(PRK, T(i-1) \| info \| i); OKM is the first L octets of T(1) \| ... \| T(N), N = ceil(L/HashLen) | `hkdfNext`, `hkdfT`, `hkdfBlocks`, `hkdfExpand`, `length_hkdfExpand`, `hkdfExpand_prefix` |
| RFC 5869 2.3 | L ≤ 255 * HashLen, refused beyond; PRK of at least HashLen octets (the callers' domain) | `HkdfExpandOk`, `HkdfPrkOk`, `CryptoImpl.Obligations.hkdfExpand_eq` |
| RFC 8446 7.1 | HKDF-Expand-Label(Secret, Label, Context, Length) = HKDF-Expand(Secret, HkdfLabel, Length) | `expandLabel`, `length_expandLabel` |
| RFC 8446 7.1 | HkdfLabel: uint16 length; label<7..255> = "tls13 " + Label; context<0..255> | `hkdfLabel`, `tls13Prefix`, `HkdfLabelOk`, `ExpandLabelOk`, `hkdfLabel_injective` |
| RFC 8446 7.1 | Derive-Secret(Secret, Label, Messages) = HKDF-Expand-Label(Secret, Label, Transcript-Hash(Messages), Hash.length) | `deriveSecret`, `length_deriveSecret` |
| RFC 8446 7.1 | labels are ASCII, no trailing NUL | `ascii`, `tls13Prefix`, `ScheduleLabel.text` |
| RFC 8446 7.1 | Early, Handshake and Master Secret; "derived"; a missing secret is Hash.length zeros, rounds are not skipped | `earlySecret`, `derivedSecret`, `handshakeSecret`, `masterSecret`, `secretOrZero` |
| RFC 8446 7.1 | the secrets derived from each, with their labels; "ext binder" and "res binder" differ | `ScheduleLabel`, `scheduleSecret` |
| RFC 8446 7.2 | application_traffic_secret_N+1 with "traffic upd" | `nextTrafficSecret` |
| RFC 8446 7.3 | write_key with "key", write_iv with "iv" | `trafficKey`, `trafficIv` |
| RFC 8446 7.5 | TLS-Exporter; an absent context is the empty context; the secret is exporter_master_secret unless the application says otherwise (the TLS spec passes it) | `exporter` |
| RFC 8446 4.4.4 | finished_key and verify_data | `finishedKey`, `verifyData` |
| RFC 8446 5.3 | iv_length = max(8, N_MIN); nonce = padded sequence number XOR iv | `ivLength`, `xorNonce`, `length_xorNonce`, `xorNonce_injective` |
| RFC 8446 5.3 | an AEAD with N_MAX < 8 MUST NOT be used | `TlsAeadOk`, `AeadAlg.tlsAeadOk` |
| RFC 8446 5.2 | an AEAD MUST NOT expand by more than 255 octets | `TlsAeadOk`, `AeadAlg.tlsAeadOk` |
| RFC 8446 7.4.1, 7.4.2 | the shared secret has the group's fixed length; leading zeros MUST NOT be truncated | `KeyAgreement.Valid.length_agree`, `x25519Group_valid`, `x448Group_valid` |
| RFC 8446 4.2.8.1, 4.2.8.2; RFC 7748 5 | peers MUST validate public values; X25519 and X448 values are 32 and 56 octets, other lengths are refused | `KeyAgreement.PeerOk`, `KeyAgreement.Valid.refuses`, `montgomeryAgree`, `montgomeryAgree_length` |
| RFC 8446 7.4.2 | X25519, X448: public key is X(priv, base point); shared secret is X(priv, peer key), raw | `x25519Group`, `x448Group` |
| RFC 8446 7.4.2 | MUST check for the all-zero shared secret and abort | `montgomeryAgree` with `zeroCheck = true` |
| RFC 9001 5.1; RFC 9369 3.3.2 | "quic key", "quic iv", "quic hp" ("quicv2 ..." in version 2), zero-length Context; IV length max(8, N_MIN) | `QuicVersion`, `QuicVersion.keyLabel`, `QuicVersion.ivLabel`, `QuicVersion.hpLabel`, `quicKey`, `quicIv`, `quicHp` |
| RFC 9001 5.2; RFC 9369 3.3.1 | initial_salt of each version; SHA-256; "client in", "server in"; TLS 1.3 HKDF-Expand-Label MUST be used | `initialSalt`, `initialSecret`, `clientInitialSecret`, `serverInitialSecret` |
| RFC 9001 5.3 | nonce = 62-bit packet number padded to the IV length XOR IV | `xorNonce`, `quic_packet_nonces_distinct` |
| RFC 9001 5.3, 5.4.1 | a suite MUST NOT be negotiated without a header protection scheme; none for AES-128-CCM-8 | `AeadAlg.hpAlg`, `QuicAeadOk` |
| RFC 9001 5.3, 6.6, B | confidentiality and integrity limits of each AEAD QUIC uses, every one has both; higher limits for packets of at most 2^11 octets (a choice) | `AeadAlg.confidentialityLimit`, `AeadAlg.integrityLimit`, `twoPow21_5`, `twoPow26_5`, `quicAeadOk_limits` |
| RFC 9001 5.4.1 | a five-octet mask | `hpMask`, `length_aesMask`, `length_chachaMask` |
| RFC 9001 5.4.2 | 16-octet samples | `hpSampleLen` |
| RFC 9001 5.4.3 | mask = AES-ECB(hp_key, sample) | `aesMask`, `BlockCipher` |
| RFC 9001 5.4.4 | counter = sample[0..3] little-endian, nonce = sample[4..15], mask = ChaCha20 of five zeros | `chachaMask`, `ChaCha20` |
| RFC 9001 5.8; RFC 9369 3.3.3 | Retry Integrity Tag key and nonce of each version, from its retry secret | `retrySecret`, `retryKey`, `retryNonce` |
| RFC 9001 6.1; RFC 9369 3.3.2 | secret_<n+1> with "quic ku" ("quicv2 ku"); the header protection key is not updated | `QuicVersion.kuLabel`, `quicNextSecret` |
| RFC 4253 7.2 | the key exchange's hash MUST be used | the hash parameter of `sshKey` |
| RFC 4253 7.2 | HASH(K \|\| H \|\| X \|\| session_id), X = "A" to "F", K as mpint | `SshKeyUse`, `SshKeyUse.letter`, `sshKey` |
| RFC 4253 7.2 | key data MUST be taken from the beginning; extension by HASH(K \|\| H \|\| K1 \|\| ...) | `sshExtend`, `sshKey_short`, `sshKey_prefix`, `length_sshKey` |
| RFC 5116 2.1 | the key length is fixed, 1 to 255 octets | `AeadParams.Valid` |
| RFC 5116 2.1 | the ciphertext is at least as long as the plaintext | `AeadParams.Valid`, `Aead.Valid.length_encrypt` |
| RFC 5116 2.1 | out-of-range input: an error, and no other output | `Aead.Valid.encrypt_rejects`, `Aead.Valid.decrypt_rejects`; the `Option` result |
| RFC 5116 2.1 | an implementation MAY restrict the lengths further (a choice) | `Aead.pLimit`, `Aead.aLimit`, `Aead.Valid.limits_le`, `CryptoImpl.Obligations.aead_limits` |
| RFC 5116 2.1 | nonces are distinct for one key | `tls_record_nonces_distinct`, `quic_packet_nonces_distinct` |
| RFC 5116 2.1 | the key is not copied into N, P or A | on callers: `xorNonce` takes no key; the TLS and QUIC specs fix A to the header |
| RFC 5116 2.2 | decryption returns P for authentic inputs and FAIL otherwise | `Aead.Valid.decrypt_encrypt`, `Aead.Valid.encrypt_decrypt` |
| RFC 5116 4 | a fixed K_LEN; MUST accept every P ≤ P_MAX, A ≤ A_MAX and nonce in [N_MIN, N_MAX]; P_MAX, A_MAX > 0 | `AeadParams.Admits`, `Aead.Valid.encrypt_accepts`, `AeadParams.Valid` |
| RFC 5116 4 | each algorithm gives K_LEN, P_MAX, A_MAX, N_MIN, N_MAX, C_MAX and a length relation | `AeadParams`, `Aead.Valid.length_le_cMax` |
| RFC 5116 5.1 to 5.3; RFC 6655 3; RFC 8439 2.8 | the parameters of the TLS 1.3 AEADs | `AeadAlg.params`, `AeadAlg.params_valid`, `AeadAlg.ctLen_eq` |
| RFC 5116 3 | zero-length nonces when unique nonces cannot be made | not used: TLS and QUIC make unique nonces |
| RFC 7748 5 | X25519 MUST mask the most significant bit of the u-coordinate | `decodeU25519`, `decodeU25519_eq` |
| RFC 7748 5 | non-canonical u-coordinates MUST be accepted, as if reduced modulo p | `ladder`, `x25519_noncanonical` |
| RFC 7748 5 | scalar decoding: 2^254 + 8m and 2^447 + 4m | `clamp25519`, `clamp448`, `decodeScalar25519_form`, `decodeScalar448_form` |
| RFC 7748 5 | the ladder and x_2 * z_2^(p - 2) | `ladderStep`, `ladder`, `powMod`, `powMod_eq` |
| RFC 7748 5 | 32 and 56 octets little-endian; X25519's unused top bit MUST be zero | `x25519`, `x448`, `length_x25519`, `length_x448`, `x25519_msb_zero` |
| RFC 7748 6.1, 6.2 | base points 9 and 5; the all-zero check is a MAY | `x25519Base`, `x448Base`, `isAllZero`, `montgomeryAgree` |
| RFC 8032 5.1.5 to 5.1.7 | Ed25519: 32-octet keys, 64-octet signatures, deterministic | `SignatureScheme.IsEd25519Shape` |
| RFC 8032 5.1.7; RFC 8017 8; FIPS 186-4 6 | a signature verifies under the signer's public key | `SignatureScheme.Valid` |
| RFC 6234 6 (FIPS 180-4) | SHA-1, SHA-256, SHA-384, SHA-512 | `sha1`, `sha256`, `sha384`, `sha512`, `sha256_valid` and the others |

RFC-allowed choices are parameters: an absent or given salt (`hkdfExtract`),
HMAC truncation length (`hmacTrunc`), the all-zero check (`montgomeryAgree`),
an AEAD implementation's own length limits (`Aead.pLimit`, `Aead.aLimit`),
the signer's randomness (`SignatureScheme.sign`), and which hash, AEAD, group
or signature scheme a protocol uses.

## INTERFACE

The Rust that implements this lives in core as traits and generic functions.
Implementations of the primitives plug in behind the traits; the
constructions are written once over them. Lean names on the right.

```text
trait Hash {                                   HashState σ
    const OUT: usize;   const BLOCK: usize;    outLen, blockLen
    type State;
    fn start() -> State;                       init
    fn update(state: &mut State, data: &[u8]); update
    fn finish(state: State, out: &mut [u8]);   finish (out has OUT octets)
}
fn hmac<H: Hash>(key, text, out)                                   CryptoImpl.hmac
fn hkdf_extract<H: Hash>(salt: Option<&[u8]>, ikm, out)            CryptoImpl.hkdfExtract
fn hkdf_expand<H: Hash>(prk, info, out) -> Result<(), Refused>     CryptoImpl.hkdfExpand
fn expand_label<H: Hash>(secret, label, context, out)
    -> Result<(), Refused>                                         CryptoImpl.expandLabel
fn xor_nonce(iv, n: u64, out)                                      CryptoImpl.xorNonce
fn ssh_key<H: Hash>(k, h, use: SshKeyUse, session_id, out)         CryptoImpl.sshKey
trait Aead {                                   Aead, AeadParams
    const KEY, NONCE_MIN, NONCE_MAX, TAG: usize;
    const P_MAX, A_MAX: u64;
    fn seal(key, nonce, aad, data: &mut [u8], tag: &mut [u8])
        -> Result<(), Refused>;                encrypt: data then tag
    fn open(key, nonce, aad, data: &mut [u8], tag: &[u8])
        -> Result<(), Fail>;                   decrypt
}
trait BlockCipher { const KEY: usize;          BlockCipher
    fn encrypt_block(key, block: &mut [u8; 16]); }
trait ChaCha20 {                               ChaCha20
    fn apply(key: &[u8; 32], counter: u32, nonce: &[u8; 12], data: &mut [u8]); }
fn x25519(k: &[u8; 32], u: &[u8; 32]) -> [u8; 32]                  CryptoImpl.x25519
fn x448(k: &[u8; 56], u: &[u8; 56]) -> [u8; 56]                    CryptoImpl.x448
trait Signature {                              SignatureScheme
    fn public_key(private, out);
    fn sign(private, message, random, out) -> Result<usize, Refused>;
    fn verify(public, message, signature) -> bool; }
```

The glue from the translation to these names is conversion only: an output
buffer's final contents are the `Bytes` result, `Ok`/`Err` is `some`/`none`,
and `seal`'s data followed by its tag is `encrypt`'s ciphertext (every
algorithm here appends its tag, `AeadAlg.ctLen_eq`).

## Obligations

`CryptoImpl.Obligations` at the end of `CryptoSpec.Obligations` is the
statement an implementation proves, one field per obligation.
-/
