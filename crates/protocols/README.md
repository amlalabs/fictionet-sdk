# Protocols

Twenty-six `no_std` wire-format parser and encoder crates with no I/O. Each
crate pairs its Rust code (`src/`) with a Lean verification package
(`verification/`) holding its Aeneas translation
(`verification/generated/FictionetProto<Name>.lean`) and proofs against the
matching specification under `rfc/`.

| Folder | Package | Scope |
|---|---|---|
| `crates/protocols/asn1` | `fictionet-proto-asn1` | ASN.1 DER parsers and encoders |
| `crates/protocols/charsets` | `fictionet-proto-charsets` | Character repertoires and string preparation tables |
| `crates/protocols/dhcp` | `fictionet-proto-dhcp` | DHCP wire messages |
| `crates/protocols/dns` | `fictionet-proto-dns` | DNS wire messages, options, and framing |
| `crates/protocols/domain-names` | `fictionet-proto-domain-names` | DNS and URI domain-name syntax, wire encoding, and ASCII comparison |
| `crates/protocols/hpack` | `fictionet-proto-hpack` | HPACK header compression |
| `crates/protocols/http1` | `fictionet-proto-http1` | HTTP/1.1 wire messages |
| `crates/protocols/http2` | `fictionet-proto-http2` | HTTP/2 frames and wire messages |
| `crates/protocols/http3` | `fictionet-proto-http3` | HTTP/3 frames and wire messages |
| `crates/protocols/httpsig` | `fictionet-proto-httpsig` | HTTP Structured Fields and HTTP Message Signature bases |
| `crates/protocols/huffman` | `fictionet-proto-huffman` | HPACK Huffman coding |
| `crates/protocols/ip` | `fictionet-proto-ip` | IPv4, IPv6, and ICMP wire messages |
| `crates/protocols/jose` | `fictionet-proto-jose` | Allocation-free Ed25519 JOSE compact codec |
| `crates/protocols/json` | `fictionet-proto-json` | Bounded I-JSON and unpadded base64url codecs |
| `crates/protocols/keys` | `fictionet-proto-keys` | Public and private key wire encodings |
| `crates/protocols/link` | `fictionet-proto-link` | Ethernet, ARP, and NDP wire messages |
| `crates/protocols/modbus` | `fictionet-proto-modbus` | Modbus wire messages |
| `crates/protocols/mptcp` | `fictionet-proto-mptcp` | Multipath TCP wire options |
| `crates/protocols/prefix-int` | `fictionet-proto-prefix-int` | RFC 7541 prefix integers |
| `crates/protocols/qpack` | `fictionet-proto-qpack` | QPACK header compression |
| `crates/protocols/quic` | `fictionet-proto-quic` | QUIC wire messages, RTT estimation, and probe timers |
| `crates/protocols/ssh` | `fictionet-proto-ssh` | SSH wire messages |
| `crates/protocols/tcp` | `fictionet-proto-tcp` | TCP wire segments and options |
| `crates/protocols/tls` | `fictionet-proto-tls` | TLS wire records and handshake messages |
| `crates/protocols/udp` | `fictionet-proto-udp` | UDP wire datagrams |
| `crates/protocols/x509` | `fictionet-proto-x509` | X.509 certificate parsers and encoders |

## Commands

```bash
cargo test -p fictionet-proto-<name>
CARGO_TARGET_DIR=<dir> cargo xtask aeneas proto-<name>
CARGO_TARGET_DIR=<dir> cargo xtask verify
```
