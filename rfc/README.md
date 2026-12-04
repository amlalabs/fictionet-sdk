# RFC specifications

Formal Lean 4 specifications of the RFCs Fictionet implements, plus the
unmodified source texts they quote.

## Layout

- **36 top-level Lean packages** (each with its own `lakefile.lean`):
  `aauth`, `addresses`, `asn1`, `byte-stream`, `charsets`, `crypto`, `dhcp`,
  `dns`, `domain-names`, `hpack`, `http-semantics`, `http1`, `http2`, `http3`,
  `httpsig`, `huffman`, `ip`, `jose`, `json`, `keys`, `link`, `modbus`,
  `mptcp`, `prefix-int`, `prelude`, `qpack`, `quic`, `router`, `serial`,
  `sockets`, `ssh`, `tcp`, `timers`, `tls`, `udp`, and `x509`.
- **3 nested Lean packages**: `rfc/dns/names`, `rfc/quic/keys`, and `rfc/quic/tls`.
- **`rfc/texts/`**: unmodified plain-text RFCs and Internet-Drafts with `rfc/texts/SHA256SUMS`; see [`texts/README.md`](texts/README.md).

## Commands

```bash
# Build all Lean packages from the repository root
lake build

# Verify every verbatim RFC quote in rfc/ and layers/*/verification/rfc-form/
cargo xtask rfc-quotes
```
