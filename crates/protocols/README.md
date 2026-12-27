# Protocols

Reading and writing the packets of 26 protocols, one crate each. All are
`no_std` and do no I/O. The package in `<name>` is `fictionet-proto-<name>`, and
a program reaches it as `fictionet::protocols::<name>`.

Each has a `verification/` folder with its translation to Lean and proofs
against the rules in [`rfc/`](../../rfc/).

| Folder | What it reads and writes |
|---|---|
| `asn1` | ASN.1 DER parsers and encoders |
| `charsets` | Character repertoires and string preparation tables |
| `dhcp` | DHCP wire messages |
| `dns` | DNS wire messages, options, and framing |
| `domain-names` | DNS and URI domain-name syntax, wire encoding, and ASCII comparison |
| `hpack` | HPACK header compression |
| `http1` | HTTP/1.1 wire messages |
| `http2` | HTTP/2 frames and wire messages |
| `http3` | HTTP/3 frames and wire messages |
| `httpsig` | HTTP Structured Fields and HTTP Message Signature bases |
| `huffman` | HPACK Huffman coding |
| `ip` | IPv4, IPv6, and ICMP wire messages |
| `jose` | Allocation-free Ed25519 JOSE compact codec |
| `json` | Bounded I-JSON and unpadded base64url codecs |
| `keys` | Public and private key wire encodings |
| `link` | Ethernet, ARP, and NDP wire messages |
| `modbus` | Modbus wire messages |
| `mptcp` | Multipath TCP wire options |
| `prefix-int` | RFC 7541 prefix integers |
| `qpack` | QPACK header compression |
| `quic` | QUIC wire messages, RTT estimation, and probe timers |
| `ssh` | SSH wire messages |
| `tcp` | TCP wire segments and options |
| `tls` | TLS wire records and handshake messages |
| `udp` | UDP wire datagrams |
| `x509` | X.509 certificate parsers and encoders |
