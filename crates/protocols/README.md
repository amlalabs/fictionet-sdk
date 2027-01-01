# Protocols

Reading and writing protocols, one crate each. All are
`no_std` and do no I/O. The package in `<name>` is `fictionet-proto-<name>`.
Use the mail crates directly. The other protocols are available through
`fictionet::protocols::<name>`.

The rules live in [`rfc/`](../../rfc/). Crates with a Lean translation and
proofs keep them in `verification/`.
The mail rules (`rfc/message`, `rfc/sasl`, `rfc/smtp`, `rfc/imap`, `rfc/pop3`)
are written from the RFCs; no proof uses them yet, and they have not been reviewed.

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
| [`imap`](imap/) | IMAP commands, replies, literals, mailbox names and message sections |
| `ip` | IPv4, IPv6, and ICMP wire messages |
| `jose` | Allocation-free Ed25519 JOSE compact codec |
| `json` | Bounded I-JSON and unpadded base64url codecs |
| `keys` | Public and private key wire encodings |
| `link` | Ethernet, ARP, and NDP wire messages |
| `message` | Internet messages, address lists, dates and MIME parts |
| `modbus` | Modbus wire messages |
| `mptcp` | Multipath TCP wire options |
| [`pop3`](pop3/) | POP3 commands, status lines and dot transparency |
| `prefix-int` | RFC 7541 prefix integers |
| `qpack` | QPACK header compression |
| `quic` | QUIC wire messages, RTT estimation, and probe timers |
| `sasl` | PLAIN, LOGIN and SCRAM-SHA-256 exchanges |
| `smtp` | SMTP envelopes, replies, delivery status, MX ordering and retries |
| `ssh` | SSH wire messages |
| `tcp` | TCP wire segments and options |
| `tls` | TLS wire records and handshake messages |
| `udp` | UDP wire datagrams |
| `x509` | X.509 certificate parsers and encoders |
