# Protocols

Twenty-six `no_std` wire-format parser and encoder crates with no I/O. Each
crate pairs its Rust code (`src/`) with a Lean verification package
(`verification/`) holding its Aeneas translation
(`verification/generated/FictionetProto<Name>.lean`) and proofs against the
matching specification under `rfc/`.

| Folder | Package | Scope |
|---|---|---|
| `protocols/asn1` | `fictionet-proto-asn1` | ASN.1 DER parsers and encoders |
| `protocols/charsets` | `fictionet-proto-charsets` | Character repertoires and string preparation tables |
| `protocols/dhcp` | `fictionet-proto-dhcp` | DHCP wire messages |
| `protocols/dns` | `fictionet-proto-dns` | DNS wire messages, options, and framing |
| `protocols/domain-names` | `fictionet-proto-domain-names` | DNS and URI domain-name syntax, wire encoding, and ASCII comparison |
| `protocols/hpack` | `fictionet-proto-hpack` | HPACK header compression |
| `protocols/http1` | `fictionet-proto-http1` | HTTP/1.1 wire messages |
| `protocols/http2` | `fictionet-proto-http2` | HTTP/2 frames and wire messages |
| `protocols/http3` | `fictionet-proto-http3` | HTTP/3 frames and wire messages |
| `protocols/httpsig` | `fictionet-proto-httpsig` | HTTP Structured Fields and HTTP Message Signature bases |
| `protocols/huffman` | `fictionet-proto-huffman` | HPACK Huffman coding |
| `protocols/ip` | `fictionet-proto-ip` | IPv4, IPv6, and ICMP wire messages |
| `protocols/jose` | `fictionet-proto-jose` | Allocation-free Ed25519 JOSE compact codec |
| `protocols/json` | `fictionet-proto-json` | Bounded I-JSON and unpadded base64url codecs |
| `protocols/keys` | `fictionet-proto-keys` | Public and private key wire encodings |
| `protocols/link` | `fictionet-proto-link` | Ethernet, ARP, and NDP wire messages |
| `protocols/modbus` | `fictionet-proto-modbus` | Modbus wire messages |
| `protocols/mptcp` | `fictionet-proto-mptcp` | Multipath TCP wire options |
| `protocols/prefix-int` | `fictionet-proto-prefix-int` | RFC 7541 prefix integers |
| `protocols/qpack` | `fictionet-proto-qpack` | QPACK header compression |
| `protocols/quic` | `fictionet-proto-quic` | QUIC wire messages, RTT estimation, and probe timers |
| `protocols/ssh` | `fictionet-proto-ssh` | SSH wire messages |
| `protocols/tcp` | `fictionet-proto-tcp` | TCP wire segments and options |
| `protocols/tls` | `fictionet-proto-tls` | TLS wire records and handshake messages |
| `protocols/udp` | `fictionet-proto-udp` | UDP wire datagrams |
| `protocols/x509` | `fictionet-proto-x509` | X.509 certificate parsers and encoders |

## Commands

```bash
cargo test -p fictionet-proto-<name>
CARGO_TARGET_DIR=<dir> cargo xtask aeneas proto-<name>
CARGO_TARGET_DIR=<dir> cargo xtask verify proto-<name>
```
