# Base crates

Foundation crates shared across Fictionet's protocols, interfaces, layers,
engines, and stack.

| Folder | Package | Role |
|---|---|---|
| `crates/base/core` | `fictionet-core` | State machines, layer composition (`Takes`, `Layer`, `Chain`, `Pair`), addresses, pools, RTT estimation, timers, and seeded entropy. Verification in `crates/base/core/verification/` (with specs in `admission-spec/`, `entropy-spec/`, and `rtt-spec/`); see [`core/verification/README.md`](core/verification/README.md). |
| `crates/base/core-examples` | `fictionet-core-examples` | Small example engines built on `fictionet-core` (pool engine and RFC 863 Discard), translated and verified in `crates/base/core-examples/verification/`; see [`core-examples/verification/README.md`](core-examples/verification/README.md). |
| `crates/base/codec` | `fictionet-codec` | `Parse`, `Emit`, byte machines (`SM`, `Source`), BER, LEB128, base64, UTF-8, and the Internet checksum. Verification in `crates/base/codec/verification/` and `crates/base/codec/verification/checksum-simd/`; see [`codec/verification/README.md`](codec/verification/README.md). |
| `crates/base/crypto` | `fictionet-crypto` | RustCrypto implementations of `fictionet-crypto-traits`, plus TLS 1.2 and QUIC key schedules over `fictionet-kdf`. |
| `crates/base/crypto/kdf` | `fictionet-kdf` | HMAC, HKDF, Expand-Label, TLS 1.3 key schedule, nonces, and SSH keys over any hash; verified in `crates/base/crypto/kdf/verification/` (see [`crypto/kdf/verification/README.md`](crypto/kdf/verification/README.md)). |
| `crates/base/crypto/traits` | `fictionet-crypto-traits` | No-std traits for hashes, AEAD ciphers, key exchanges, signature verification, and randomness, plus `CryptoProvider`. |
| `base/packet-pool` | `fictionet-packet-pool` | Fixed-slot packet pool over caller memory with handles that return slots on drop. |
| `crates/base/pz` | `fictionet-pz` | Provable zerocopy: fixed-offset wire structs in safe Rust with generated Lean proofs, backed by `crates/base/pz/derive` (`fictionet-pz-derive`), `crates/base/pz/layout` (`fictionet-pz-layout`), and `crates/base/pz/check` (`fictionet-pz-check`). Verification in `crates/base/pz/verification/` and `crates/base/pz/check/verification/`. |
| `crates/base/simd` | `fictionet-simd` | Fixed byte-lane operations with scalar fallback for Aeneas translation. Trust boundary in [`simd/TRUSTED.md`](simd/TRUSTED.md); verification in `crates/base/simd/verification/` and `crates/base/simd/verification/spec/`. |

## Commands

```bash
cargo test -p fictionet-core
CARGO_TARGET_DIR=<dir> cargo xtask aeneas core codec simd pz pz-check kdf core-examples
CARGO_TARGET_DIR=<dir> cargo xtask verify
```
