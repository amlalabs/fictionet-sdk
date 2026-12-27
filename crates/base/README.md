# Base

Parts the other crates are made of.

| Folder | Package | What it is |
|---|---|---|
| `core` | `fictionet-core` | The traits that join layers, addresses, timers, tables on your memory, random streams. |
| `core-examples` | `fictionet-core-examples` | Two small layers built on `core`, with their proofs. |
| `codec` | `fictionet-codec` | Reading and writing bytes, base64, UTF-8, BER, the Internet checksum. |
| `crypto` | `fictionet-crypto` | Hashes, ciphers and key exchange from RustCrypto, behind the traits in `crypto/traits`. |
| `crypto/kdf` | `fictionet-kdf` | HMAC, HKDF and the key schedules of TLS 1.3 and SSH. |
| `pz` | `fictionet-pz` | Structs that map packet headers, with proofs written by a derive macro. |
| `simd` | `fictionet-simd` | Operations on fixed blocks of bytes. [`TRUSTED.md`](simd/TRUSTED.md) lists what is not proved of them. |
