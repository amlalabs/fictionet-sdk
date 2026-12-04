module
public import CryptoSpec.Bytes
public import CryptoSpec.Hash
public import CryptoSpec.Hmac
public import CryptoSpec.Hkdf
public import CryptoSpec.Tls13
public import CryptoSpec.Aead
public import CryptoSpec.Quic
public import CryptoSpec.Ssh
public import CryptoSpec.Montgomery
public import CryptoSpec.KeyAgreement
public import CryptoSpec.Ed25519
public import CryptoSpec.Ed448
public import CryptoSpec.Aes
public import CryptoSpec.AesModes
public import CryptoSpec.ChaChaPoly
public import CryptoSpec.AeadValid
public import CryptoSpec.Signature
public import CryptoSpec.Rsa
public import CryptoSpec.Ecdsa
public import CryptoSpec.Obligations
public import CryptoSpec.Reference
public import CryptoSpec.Keccak
public import CryptoSpec.MlKem

@[expose] public section

/-!
# The crypto specification TLS, QUIC, SSH and the key formats share

What each cryptographic primitive must satisfy, and the constructions built
on them, in one place. Hashes, AEAD algorithms, block and stream ciphers,
key agreement groups and signature schemes are parameters ("deps are trait
params"): every construction is stated, and its facts proved, for any
parameter that meets its `Valid` predicate. Every primitive a protocol here
names also has a reference definition, which an implementation must equal
(`CryptoSpec.Obligations`): the FIPS 180-4 hashes, AES (FIPS 197), AES-GCM
and AES-CCM, ChaCha20 and Poly1305, X25519 and X448, ECDH on the NIST
curves, the RFC 7919 groups, Ed25519, Ed448, RSASSA-PSS and RSASSA-PKCS1-v1_5, and
ECDSA on the NIST curves. The RFC and NIST examples, and Wycheproof vectors
for RSA and ECDSA, are checked when the package builds
(`CryptoSpec.Examples`, `CryptoSpec.SignatureExamples`). The five reference
AEADs are proved to meet RFC 5116 (`CryptoSpec.AeadValid`).

What the package checks on examples and does not prove: that the elliptic
curve references agree (both sides of X25519, X448 and NIST-curve ECDH get
the same secret, and honest Ed25519 and ECDSA signatures verify). That is the
curves' group law; the examples of RFC 7748 6, RFC 5903 8, RFC 8032 7.1 and
RFC 6979 A.2 check it. Likewise honest RSA signatures verifying rests on
Euler's theorem for valid keys and is checked on the Wycheproof vectors.
Agreement in the finite field groups is proved (`ffdheGroup_agree_eq`).

Out of scope here, and owned by the protocol specifications: Transcript-Hash
and its HelloRetryRequest rule (RFC 8446 4.4.1), record and packet layout
(RFC 8446 5.1, 5.2; RFC 9001 5.4.1, 5.4.2), when keys change and sequence
numbers reset (RFC 8446 5.3, 4.6.3; RFC 9001 6), mpint encoding (RFC 4251
5), the framing of keys and signatures (X.509 SubjectPublicKeyInfo, the DER
ECDSA-Sig-Value of RFC 8446 4.2.3, SSH key and signature blobs of RFC 4253
6.6 and RFC 5656 3.1), and which signature scheme or group is negotiated.

## MUST table

The ML-KEM and hybrid requirements are listed in `CryptoSpec.MlKem` against
FIPS 203 and draft-ietf-tls-ecdhe-mlkem-05. `CryptoImpl.Obligations` binds
key generation, encapsulation, decapsulation and all three hybrid entry
points to those references, including malformed peer inputs.

| Source | Rule | Stated by |
| --- | --- | --- |
| RFC 2104 2 | HMAC = H(K XOR opad, H(K XOR ipad, text)), steps (1) to (7); ipad = 0x36 and opad = 0x5C repeated B times | `hmac`, `ipad`, `opad` |
| RFC 2104 2, 3 | a key longer than B is hashed first; the key is padded with zeros to B | `hmacKey`, `length_hmacKey`, `hmacKey_zeros` |
| RFC 2104 2 | HMAC has the hash's output length | `length_hmac` |
| RFC 2104 5 | truncation keeps the leftmost t octets (a choice); t ≥ L/2 and ≥ 80 bits is recommended | `hmacTrunc`, `length_hmacTrunc`, `HmacTruncRecommended` |
| RFC 2104 3 | keys shorter than L are discouraged, not refused | `HmacKeyRecommended` |
| RFC 5869 2.2 | PRK = HMAC-Hash(salt, IKM); an absent salt is HashLen zeros | `hkdfExtract`, `length_hkdfExtract`, `hkdfExtract_none` |
| RFC 5869 2.3 | T(i) = HMAC-Hash(PRK, T(i-1) \| info \| i); OKM is the first L octets of T(1) \| ... \| T(N), N = ceil(L/HashLen) | `hkdfNext`, `hkdfT`, `hkdfBlockCount`, `hkdfExpand`, `length_hkdfExpand`, `hkdfExpand_prefix` |
| RFC 5869 2.3 | L ≤ 255 * HashLen, refused beyond; PRK of at least HashLen octets (the callers' domain) | `HkdfExpandOk`, `HkdfPrkOk`, `Constructions.Obligations.hkdfExpand_eq` |
| RFC 8446 7.1 | HKDF-Expand-Label(Secret, Label, Context, Length) = HKDF-Expand(Secret, HkdfLabel, Length) | `expandLabel`, `length_expandLabel` |
| RFC 8446 7.1 | HkdfLabel: uint16 length; label<7..255> = "tls13 " + Label; context<0..255> | `hkdfLabel`, `tls13Prefix`, `HkdfLabelOk`, `ExpandLabelOk`, `hkdfLabel_injective` |
| RFC 8446 7.1 | Derive-Secret(Secret, Label, Messages) = HKDF-Expand-Label(Secret, Label, Transcript-Hash(Messages), Hash.length) | `deriveSecret`, `length_deriveSecret` |
| RFC 8446 7.1 | labels are ASCII, no trailing NUL | `ascii`, `tls13Prefix`, `ScheduleLabel.text` |
| RFC 8446 7.1 | Early, Handshake and Master Secret; "derived"; a missing secret is Hash.length zeros, rounds are not skipped | `earlySecret`, `derivedSalt`, `handshakeSecret`, `masterSecret`, `secretOrZero` |
| RFC 8446 7.1 | the secrets derived from each, with their labels; "ext binder" and "res binder" differ | `ScheduleLabel`, `scheduleSecret` |
| RFC 8446 7.2 | application_traffic_secret_N+1 with "traffic upd" | `nextTrafficSecret` |
| RFC 8446 7.3 | write_key with "key", write_iv with "iv" | `trafficKey`, `trafficIv` |
| RFC 8446 7.5 | TLS-Exporter; an absent context is the empty context; the secret is exporter_master_secret unless the application says otherwise (the TLS spec passes it) | `exporter` |
| RFC 8446 4.4.4 | finished_key and verify_data | `finishedKey`, `verifyData` |
| RFC 8446 5.3 | iv_length = max(8, N_MIN); nonce = padded sequence number XOR iv | `ivLength`, `xorNonce`, `length_xorNonce`, `xorNonce_injective` |
| RFC 8446 5.3 | an AEAD with N_MAX < 8 MUST NOT be used | `TlsAeadOk`, `AeadAlg.tlsAeadOk` |
| RFC 8446 5.2 | an AEAD MUST NOT expand by more than 255 octets | `TlsAeadOk`, `AeadAlg.tlsAeadOk` |
| RFC 8446 4.2.7 | the named groups: secp256r1, secp384r1, secp521r1, x25519, x448, ffdhe2048 to ffdhe8192 | `NamedGroup`, `NamedGroup.group`, `NamedGroup.group_sound` |
| RFC 8446 4.2.8.1; RFC 7919 A | Y = g^X mod p, g = 2, big-endian, left-padded to the size of p; the RFC 7919 primes | `ffdheGroup`, `ffdheLen`, `ffdhe2048P` to `ffdhe8192P` |
| RFC 8446 4.2.8.1 | peers MUST validate 1 < Y < p-1 | `ffdhePeerOk`, `ffdheGroup`, `KeyAgreement.Sound.refuses`, `ffdheGroup_sound` |
| RFC 8446 7.4.1 | Z is big-endian, left-padded with zeros up to the size of the prime (no keyword) | `ffdheGroup`, `KeyAgreement.Sound.length_agree`, `ffdheGroup_sound` |
| RFC 8446 7.4.1 | conventional Diffie-Hellman: both sides compute the same Z | `ffdheGroup_agree_eq` |
| RFC 8446 4.2.8.2; RFC 5903 3 | UncompressedPointRepresentation: legacy_form 4, X and Y of 32, 48, 66 octets; the curves | `NistCurve`, `NistCurve.encode`, `secp256r1`, `secp384r1`, `secp521r1` |
| RFC 8446 4.2.8.2 | peers MUST validate Q: not O, x and y in [0, p), on the curve; no subgroup check needed | `NistCurve.decode`, `NistCurve.onCurve`, `nistGroup`, `KeyAgreement.Sound.refuses`, `nistGroup_sound` |
| RFC 8446 7.4.2 | ECDH per IEEE 1363 ECKAS-DH1, the shared secret is the x-coordinate | `NistCurve.add`, `NistCurve.mul`, `nistGroup` |
| RFC 8446 7.4.2 | the x-coordinate (FE2OSP) has constant length; leading zeros MUST NOT be truncated | `nistGroup`, `KeyAgreement.Sound.length_agree`, `nistGroup_sound` |
| RFC 8446 4.2.8.2; RFC 7748 5 | X25519 and X448 values are 32 and 56 octets, other lengths are refused | `montgomeryAgree`, `montgomeryAgree_length`, `x25519Group_sound`, `x448Group_sound` |
| RFC 8446 7.4.2 | X25519, X448: public key is X(priv, base point); shared secret is X(priv, peer key), raw | `x25519Group`, `x448Group`, `x25519Group_sound`, `x448Group_sound` |
| RFC 8446 7.4.2 | MUST check for the all-zero shared secret and abort | `tlsX25519Group`, `tlsX448Group`, `tlsX25519Group_nonzero`, `tlsX448Group_nonzero` |
| RFC 9001 5.1; RFC 9369 3.3.2 | "quic key", "quic iv", "quic hp" ("quicv2 ..." in version 2), zero-length Context; IV length max(8, N_MIN) | `QuicVersion`, `QuicVersion.keyLabel`, `QuicVersion.ivLabel`, `QuicVersion.hpLabel`, `quicKey`, `quicIv`, `quicHp` |
| RFC 9001 5.2; RFC 9369 3.3.1 | initial_salt of each version; SHA-256; "client in", "server in"; TLS 1.3 HKDF-Expand-Label MUST be used | `initialSalt`, `initialSecret`, `clientInitialSecret`, `serverInitialSecret` |
| RFC 9001 5, 5.4.1; RFC 9369 3.3 | Initial packets use AES-128-GCM and AES-128 header protection independently of TLS negotiation | `initialAead`, `initialHp`, `initialKey`, `initialIv`, `initialHpKey` |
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
| RFC 5116 4 | an algorithm MUST NOT require any particular data format for the keys: every octet string of K_LEN octets is a key | `AeadParams.Admits` (a length test only), `Aead.Valid.encrypt_accepts`, `CryptoImpl.Obligations.aead_encrypt_eq` (on every admitted key) |
| RFC 5116 2.2, 4 | the five reference AEADs meet the inverse and length rules, so `aead_valid` and `aead_encrypt_eq` can be met together | `aeadOf_valid`, `aes128GcmRef_valid`, `aes256GcmRef_valid`, `aes128CcmRef_valid`, `aes128Ccm8Ref_valid`, `chacha20Poly1305Ref_valid`, `AeadAlg.reference_meets` |
| RFC 5116 5.1 to 5.3; RFC 6655 3; RFC 8439 2.8 | the parameters of the TLS 1.3 AEADs | `AeadAlg.params`, `AeadAlg.params_valid`, `AeadAlg.ctLen_eq` |
| RFC 5116 3 | zero-length nonces when unique nonces cannot be made | not used: TLS and QUIC make unique nonces |
| RFC 5116 5.1 to 5.3; RFC 6655 3; RFC 8439 2.8 | each TLS 1.3 AEAD is its algorithm: an implementation's encryption equals the reference on every accepted input | `AeadAlg.reference`, `aeadOf`, `CryptoImpl.Obligations.aead_encrypt_eq` |
| FIPS 197 4.2, 5.1.1 | GF(2^8) arithmetic modulo 0x11b; S-box = affine transform of the inverse | `xtime`, `gmul`, `ginv`, `sboxOf`, `sbox` |
| FIPS 197 5.1, 5.2 | Cipher: AddRoundKey, Nr - 1 rounds of SubBytes, ShiftRows, MixColumns, AddRoundKey, a last round without MixColumns; KeyExpansion; Nr = Nk + 6 | `aesCipher`, `keyExpansion`, `subBytes`, `shiftRows`, `mixColumns`, `addRoundKey`, `aes128`, `aes256` |
| SP 800-38D 6.2 to 6.5, 7.1 | GF(2^128) product, GHASH, inc_32, GCTR, J_0 for a 96-bit IV, C and T = GCTR(J_0, S) | `gf128Mul`, `ghash`, `inc32`, `gctr`, `gcmJ0`, `gcmSeal` |
| RFC 5116 5.1, 5.2 | AEAD_AES_128_GCM, AEAD_AES_256_GCM: 16-octet tag appended | `aes128GcmRef`, `aes256GcmRef` |
| RFC 3610 2.2; SP 800-38C A.2 | B_0 flags (Adata, M', L'), l(m); the encoding of l(a); padding; CBC-MAC; T is its first M octets | `ccmBlocks`, `ccmEncodeAadLen`, `pad16`, `cbcMac`, `ccmSeal` |
| RFC 3610 2.3 | A_i = flags L - 1, nonce, counter i; S_i = E(K, A_i); C = m XOR S_1 ...; U = T XOR S_0 | `ccmCounterBlock`, `ccmCtr`, `ccmSeal`, `ccmRecover` |
| RFC 5116 5.3; RFC 6655 3 | AEAD_AES_128_CCM (M = 16) and AEAD_AES_128_CCM_8 (M = 8), 12-octet nonces | `aes128CcmRef`, `aes128Ccm8Ref` |
| RFC 8439 2.1 to 2.4 | quarter round, the block function's state, 20 rounds, adding the input; the cipher with counter + j | `chachaQuarter`, `chachaBlock`, `chachaBlocks`, `chacha20Encrypt`, `chacha20` |
| RFC 8439 2.3, 2.4.1 | each successive block counter fits in 32 bits; the initial counter plus ceil(length / 64) is at most 2^32 | `ChaCha20.CounterOk`, `CryptoImpl.Obligations.chacha20_eq` |
| RFC 8439 2.5 | Poly1305: r clamped, blocks with 0x01 appended, modulo 2^130 - 5, plus s | `poly1305` |
| RFC 8439 2.6, 2.8 | the one-time key from block 0; ciphertext from counter 1; the MAC data with padding and 64-bit lengths | `poly1305KeyGen`, `chachaPolySeal`, `chacha20Poly1305Ref` |
| RFC 7748 5 | X25519 MUST mask the most significant bit of the u-coordinate | `decodeU25519`, `decodeU25519_eq` |
| RFC 7748 5 | non-canonical u-coordinates MUST be accepted, as if reduced modulo p | `ladder`, `x25519_noncanonical` |
| RFC 7748 5 | scalar decoding: 2^254 + 8m and 2^447 + 4m | `clamp25519`, `clamp448`, `decodeScalar25519_form`, `decodeScalar448_form` |
| RFC 7748 5 | the ladder and x_2 * z_2^(p - 2) | `ladderStep`, `ladder`, `powMod`, `powMod_eq` |
| RFC 7748 5 | 32 and 56 octets little-endian; X25519's unused top bit MUST be zero | `x25519`, `x448`, `length_x25519`, `length_x448`, `x25519_msb_zero` |
| RFC 7748 6.1, 6.2 | base points 9 and 5; the all-zero check is a MAY | `x25519Base`, `x448Base`, `isAllZero`, `montgomeryAgree` |
| RFC 8032 5.1 | Ed25519 parameters: p, d, L, B; the context MUST be empty (none is taken) | `edD`, `edL`, `edBase`, `ed25519Sign`, `ed25519Verify` |
| RFC 8032 5.1.2, 5.1.3 | point encoding; decoding fails for y ≥ p, for a non-square, and for x = 0 with x_0 = 1 | `edEncode`, `edDecode`, `edSqrtM1` |
| RFC 8032 5.1.4 | extended coordinates and the complete addition formulas | `EdPoint`, `edAdd`, `edMul`, `edEq` |
| RFC 8032 5.1.5 | key generation: SHA-512, prune, [s]B | `ed25519Scalar`, `ed25519PublicKey` |
| RFC 8032 5.1.6 | signing: r, R = [r]B, k, S = (r + k s) mod L | `ed25519Prefix`, `ed25519Sign` |
| RFC 8032 5.1.7 | verification: R, A decode and S < L, else invalid; k unreduced; [8][S]B = [8]R + [8][k]A', or [S]B = R + [k]A' (a choice) | `ed25519Verify`, `ed25519Verify_S_range`, `CryptoImpl.Obligations.ed25519_matches`, `CryptoImpl.Obligations.ed25519_rejects` |
| RFC 8032 5.1.5 to 5.1.7 | Ed25519: 32-octet keys, 64-octet signatures, deterministic | `SignatureScheme.IsEd25519Shape`, `ed25519_shape` |
| RFC 8032 5.2 | Ed448 parameters: p, d = -39081, L, B; H is SHAKE256(dom4(0, empty context) \|\| x, 114) | `ed448D`, `ed448L`, `ed448Base`, `ed448Dom` |
| RFC 8032 5.2.2, 5.2.3 | point encoding in 57 octets; decoding fails for y ≥ p, for a non-square, and for x = 0 with x_0 = 1 | `ed448Encode`, `ed448Decode` |
| RFC 8032 5.2.4 | projective coordinates and the complete addition formulas for a = 1 | `Ed448Point`, `ed448Add`, `ed448Mul`, `ed448Eq` |
| RFC 8032 5.2.5, 5.2.6 | key generation (SHAKE256, prune, [s]B) and signing | `ed448Scalar`, `ed448PublicKey`, `ed448Prefix`, `ed448Sign`, `ed448` |
| RFC 8032 5.2.7 | verification: two 57-octet halves, R and A decode and S < L, else invalid; k unreduced; [4][S]B = [4]R + [4][k]A', or [S]B = R + [k]A' (a choice) | `ed448Verify`, `ed448Verify_length`, `ed448Verify_S_range` |
| RFC 8032 5.1.7; RFC 8017 8; FIPS 186-4 6 | a signature verifies under the signer's public key | `SignatureScheme.Valid` (acceptance only; rejection is pinned by `SignatureScheme.Matches` with each reference) |
| RFC 8017 3.1, 3.2 | RSA keys: (n, e); (n, d) with n a product of at least two distinct odd primes, 3 ≤ e ≤ n - 1, 0 < d < n, e d ≡ 1 mod λ(n) | `RsaPublicKey`, `RsaPrivateKey`, `RsaPrivateKey.Valid`, `carmichael` |
| RFC 8017 4.1, 5.2.1, 5.2.2 | I2OSP refuses x ≥ 256^xLen; RSASP1 and RSAVP1 refuse a representative outside [0, n-1]; s = m^d mod n, m = s^e mod n | `i2osp`, `rsasp1`, `rsavp1`, `expMod`, `expMod_eq` |
| RFC 8017 B.2.1 | MGF1: "mask too long" past 2^32 hLen; Hash(seed \|\| C) for 4-octet counters, leading maskLen octets | `mgf1` |
| RFC 8017 9.1.1 | EMSA-PSS-ENCODE: encoding error when emLen < hLen + sLen + 2; M' = 00 x 8 \|\| mHash \|\| salt; DB = PS \|\| 01 \|\| salt; maskedDB with the top 8 emLen - emBits bits cleared; EM = maskedDB \|\| H \|\| bc | `emsaPssEncode`, `clearLeftBits` |
| RFC 8017 9.1.2 | EMSA-PSS-VERIFY with the options Hash and MGF1's hash apart: inconsistent unless emLen ≥ hLen + sLen + 2, last octet bc, top bits of maskedDB zero, DB = zeros \|\| 01 \|\| salt, and H = Hash(M') | `emsaPssVerify`, `leftBitsZero` |
| RFC 8017 8.1.1, 8.1.2 | RSASSA-PSS sign and verify: S of k octets, else invalid; RSAVP1 and I2OSP(m, emLen) errors are invalid; emBits = modBits - 1 | `rsaPssSign`, `rsaPssVerify`, `rsaPssVerify_length`, `rsaPssVerify_range` |
| RFC 8017 9.2 | EMSA-PKCS1-v1_5: T = DER DigestInfo (note 1); too short when emLen < tLen + 11; EM = 00 \|\| 01 \|\| PS(ff) \|\| 00 \|\| T; the BER verifier of note 2 is not offered | `SignatureHash.digestInfoPrefix`, `emsaPkcs1Encode` |
| RFC 8017 8.2.1, 8.2.2 | RSASSA-PKCS1-v1_5 sign and verify: S of k octets; valid exactly when I2OSP(s^e mod n, k) = EM' | `rsaPkcs1Sign`, `rsaPkcs1Verify`, `rsaPkcs1Verify_length`, `rsaPkcs1Verify_range`, `rsaPkcs1Verify_true` |
| RFC 8446 4.2.3 | RSASSA-PSS: MGF1 with the signature's hash, salt length equal to the digest length; rsa_pkcs1_*, rsa_pss_rsae_*, rsa_pss_pss_* with SHA-256, -384, -512 | `rsaPss`, `rsaPkcs1`, `SignatureHash` |
| RFC 8446 4.2.3; RFC 5656 6.2.1 | ECDSA on secp256r1, secp384r1, secp521r1 with SHA-256, -384, -512 | `ecdsa`, `EcdsaCurve`, `EcdsaCurve.curve` |
| RFC 4253 6.6; RFC 8332 3 | ssh-rsa (SHA-1), rsa-sha2-256, rsa-sha2-512: RSASSA-PKCS1-v1_5 | `rsaPkcs1`, `SignatureHash` |
| FIPS 186-4 6.3; SEC 1 4.1.3 | ECDSA signing: d and k in [1, n-1]; r = x([k]G) mod n, s = k^-1 (e + r d) mod n; r = 0 or s = 0 refused (a new k is needed); e is the leftmost min(N, outlen) bits of the hash | `ecdsaSignDigest`, `ecdsaDigestInt`, `NistCurve.orderInv` |
| FIPS 186-4 6.4; SEC 1 4.1.4, 3.2.2.1 | ECDSA verification: the public key is a valid point; r, s in [1, n-1]; R = [u1]G + [u2]Q not O; valid exactly when x_R mod n = r | `ecdsaVerifyDigest`, `ecdsaVerifyDigest_range`, `ecdsaVerifyDigest_pub` |
| RFC 8017 8; FIPS 186-4 6; RFC 8032 5.1 | an implementation of each scheme equals its reference: key format, public keys, signatures of valid keys, verification on every input | `SignatureScheme.Matches`, `CryptoImpl.Obligations.rsaPss_matches`, `rsaPkcs1_matches`, `ecdsa_matches`, `ed25519_matches` |
| RFC 6234 6 (FIPS 180-4) | SHA-1, SHA-256, SHA-384, SHA-512 | `sha1`, `sha256`, `sha384`, `sha512`, `sha256_valid` and the others |

RFC-allowed choices are parameters: an absent or given salt (`hkdfExtract`),
HMAC truncation length (`hmacTrunc`), the all-zero check outside TLS
(`montgomeryAgree`, `x25519Group`), an AEAD implementation's own length
limits (`Aead.pLimit`, `Aead.aLimit`), the signer's randomness
(`SignatureScheme.sign`: the RSASSA-PSS salt and the ECDSA k, however they
are drawn, FIPS 186-4 B.5 or RFC 6979), the Ed25519 group equation
(`CryptoImpl.ed25519Cofactored`), and which hash, AEAD, group or signature
scheme a protocol uses. Where RFC 8446 leaves a private key format open, the
package fixes one: an FFDHE exponent is a big-endian integer in
[1, (p-1)/2) (NIST SP 800-56A 5.6.1.1), and a NIST-curve private key a
coordinate-length big-endian integer in [1, n-1] (SEC 1 2.3.6), also for
ECDSA. An ECDSA signature is r || s at the length of n (the protocols' DER
and mpint forms are theirs to convert), and an RSA private key is RFC 8017
3.2's first representation (n, d), with e.

## INTERFACE

The Rust that implements this lives in core as traits and generic functions.
Implementations of the primitives plug in behind the traits; the
constructions are written once over them. Lean names on the right.

```text
trait IncrementalHash {                        IncrementalHash σ
    const OUT: usize;   const BLOCK: usize;    outLen, blockLen
    type State;
    fn start() -> State;                       init
    fn update(state: &mut State, data: &[u8]); update
    fn finish(state: State, out: &mut [u8]);   finish (out has OUT octets)
}
const MAX_BLOCK: usize = 128;                                      blockMax
fn hmac<H: IncrementalHash>(key, text, out)                        Constructions.hmac
fn hkdf_extract<H: IncrementalHash>(salt: Option<&[u8]>, ikm, out) Constructions.hkdfExtract
fn hkdf_expand<H: IncrementalHash>(prk, info, out)
    -> Result<(), Refused>                                         Constructions.hkdfExpand
fn expand_label<H: IncrementalHash>(secret, label, context, out)
    -> Result<(), Refused>                                         Constructions.expandLabel
fn xor_nonce(iv, n: u64, out)                                      Constructions.xorNonce
fn ssh_key<H: IncrementalHash>(k, h, use: SshKeyUse, session_id,
    out)                                                           Constructions.sshKey
TLS 1.3 schedule over IncrementalHash                              Constructions.tls13
    early_secret, derived_salt, handshake_secret, master_secret,
    derive_secret, schedule_secret, next_traffic_secret,
    traffic_key, traffic_iv, exporter, finished_key, verify_data     Tls13Schedule
trait Aead {                                   Aead, AeadParams
    const KEY, NONCE_MIN, NONCE_MAX: usize;     params.keyLen, nMin, nMax
    const TAG: usize;                          params.ctLen(0)
    const P_MAX, A_MAX, C_MAX: u64;             params.pMax, aMax, cMax
    const P_LIMIT, A_LIMIT: u64;                pLimit, aLimit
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
trait KeyAgreement {                           KeyAgreement (CryptoImpl.group)
    const SHARED: usize;                       sharedLen
    fn public_key(private, out);               publicKey
    fn agree(private, peer, out)
        -> Result<(), Refused>; }              agree
trait SignatureScheme {                        SignatureScheme Priv Pub
    type Private: ?Sized; type Public: ?Sized;  Priv, Pub
    fn public_key(private: &Self::Private,
        out: &mut Self::Public)
        -> Result<(), Refused>;                publicKey
    fn sign(private: &Self::Private, message, random,
        out: &mut [u8]) -> Result<usize, Refused>; sign
    fn verify(public: &Self::Public, message,
        signature) -> bool; }                  verify
struct RsaPublicKey<'a> { n: &'a [u8], e: &'a [u8] }          RsaPublicKey
struct RsaPrivateKey<'a> { n: &'a [u8], e: &'a [u8],
    d: &'a [u8] }                                              RsaPrivateKey
const ED25519_COFACTORED: bool;                CryptoImpl.ed25519Cofactored
ML-KEM-768 key_gen(d, z) -> Option<(encapsulation_key, decapsulation_key)>
    encaps(encapsulation_key, m) -> Option<(shared_key, ciphertext)>
    decaps(decapsulation_key, ciphertext) -> Option<shared_key>      CryptoImpl.mlKem768
SampleNTT optional iteration bound                                 CryptoImpl.mlKemLimit
X25519MLKEM768 offer(d, z, x) -> Option<(decapsulation_key, client_share)>
    server(client_share, m, y) -> Option<(server_share, shared_key)>
    client(decapsulation_key, x, server_share) -> Option<shared_key> CryptoImpl.x25519MlKem768Offer,
                                                                  x25519MlKem768Answer, x25519MlKem768Finish
```

Implementations: `CryptoImpl.ed25519` (`Private = Public = [u8]`),
`CryptoImpl.rsaPss h` and `CryptoImpl.rsaPkcs1 h` (the RSA key structs),
`CryptoImpl.ecdsa curve h` (`Private`: d, `Public`: the uncompressed point).

AEAD `P_MAX`, `A_MAX` and `C_MAX` are the algorithm's RFC parameters;
`P_LIMIT` and `A_LIMIT` are the implementation's supported lengths, bounded
above by those parameters (`Aead.Valid.limits_le`) and below by 2^16
(`CryptoImpl.Obligations.aead_limits`). `TAG` is the fixed appended tag
length: ciphertext length is plaintext length plus `TAG`. Requests outside
the implementation's limits are refused. Raw `ChaCha20.apply` has the caller
precondition `ChaCha20.CounterOk counter data.len()`, including its last
partial block. Its behavior beyond that domain is unspecified here.

For `public_key`, the caller supplies a valid private key and an output of
the scheme's public key shape: 32 octets for Ed25519, the uncompressed point
length `1 + 2 * coordLen` for ECDSA (65, 97 or 133 octets), or the RSA public
key struct. `Ok(())` exposes the filled
public key as `publicKey`. On these inputs the operation must succeed and
fill that key; an unsuitable output is refused. No unsized key is returned
by value. For RSA, `Private = RsaPrivateKey<'a>` and
`Public = RsaPublicKey<'a>` use the same lifetime: `public_key` assigns the
borrowed `n` and `e` fields from the private key into the output struct.

The glue from the translation to these names is conversion only: an output
buffer's final contents are the `Bytes` result; `Ok`/`Err` is `some`/`none`,
and for `sign`, `Ok(len)` is `some` of the first `len` octets of `out`;
`seal`'s data followed by its tag is `encrypt`'s ciphertext (every algorithm
here appends its tag, `AeadAlg.ctLen_eq`).

Octet strings cross the interface as slices, so the obligations cover every
input of at most `sliceMax` octets (the platform's `usize::MAX`), and
`IncrementalHash.Computes` speaks of
messages absorbed in parts of at most that length; the whole message has any
length. The generic constructions hold K0 in a buffer of `blockMax` (128)
octets, `MAX_BLOCK`, so their obligations cover hashes whose block is at most
that long: every hash the protocols use with them (SHA-1, SHA-256, SHA-384,
SHA-512).

## Obligations

`CryptoImpl.Obligations` at the end of `CryptoSpec.Obligations` is the
statement an implementation proves, one field per obligation. The generic
constructions' fields are `Constructions.Obligations`, which it extends: the
constructions use no primitive but the hash they are given, so their
obligations are met, and proved, apart from the primitives'.
`Constructions.reference_obligations` and `CryptoImpl.reference_obligations`
prove that a concrete reference instance satisfies all of them together.
The schedule includes every field of `Tls13Schedule.Obligations`;
`Tls13Schedule.reference_obligations` is its joint witness. Hybrid exchange
has different client and server operations because the server's ciphertext
depends on the client's encapsulation key; it is not a symmetric
`KeyAgreement.publicKey`/`agree` interface.
-/
