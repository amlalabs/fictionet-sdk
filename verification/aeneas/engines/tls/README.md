The engine implements the direct certificate-authenticated TLS 1.3 server
handshake with TLS_AES_128_GCM_SHA256, X25519 and
ecdsa_secp256r1_sha256. It uses the existing protocol parsers and crypto
traits, owns no child engine, and allocates no buffers. The world supplies
the certificate, record and handshake storage to `Tls::server` and supplies
transmit buffers through `SM<B>`. Network and application outputs return
ownership of their buffers with the live byte ranges. Returning a buffer
replaces missing receive storage first, then transmit storage.

The public Rust names are `tls`, `Tls`, `Tls::server`, `Tls::state`,
`State`, `Command`, `Output` and `Error`. `State` has `Start`, `Negotiated`,
`ServerHello`, `EncryptedExtensions`, `Certificate`, `CertificateVerify`,
`WaitFinished`, `Connected`, `Closed` and `Failed`. `Command` has
`Application`, `KeyUpdate` and `Close`. `Output` has `Network`,
`Application`, `Closed` and `Failed`. `Error` has `Capacity`,
`UnexpectedMessage`, `BadRecordMac`, `RecordOverflow`, `HandshakeFailure`,
`IllegalParameter`, `DecodeError`, `DecryptError`, `ProtocolVersion`,
`InternalError`, `MissingExtension` and `KeyExhausted`.

The implementations are `SM<Piece<B>>` for incoming network bytes,
`SM<B>` for returned buffers, `SM<Command<B>>` for application commands,
and `Source<Output<B>>`. Each step retains at most one incoming piece,
processes at most one record, and releases at most one output. It does
not pull an input whose storage or output slot is occupied. The supplied
crypto types must implement the algorithms above; the existing crypto
traits do not contain wire algorithm identifiers.

`Spec.lean` defines the server states and allowed messages from RFC 8446
Appendix A.2, with the outgoing flight expanded into its individual
messages. It also describes retry, PSK, early-data and client-authentication
branches, even though the engine does not implement them. The direct path
is ClientHello, ServerHello, EncryptedExtensions, Certificate,
CertificateVerify, server Finished, client Finished, then application data
and KeyUpdate. Valid compatibility ChangeCipherSpec preserves a handshake
state; closure ends the connection and an error aborts it. The key-changing
transitions require their handshake messages to end their records.

`TlsState.lean` is Aeneas output from the actual `state.rs`, compiled as a
standalone module root to avoid translating unrelated engines or crypto
implementations. It contains `transition` and `application_allowed`.
The record processing body in `tls.rs` has not been translated. Regenerate
the translation from the repository root with these commands, using the
installed Charon and Aeneas binaries:

```sh
/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon rustc --preset=aeneas --error-on-warnings --start-from crate::transition --start-from crate::application_allowed --dest-file verification/aeneas/engines/tls/.lake/tls_state.llbc -- --crate-name tls_state --crate-type lib --edition=2024 engines/src/tls/state.rs
/home/souvik/tools/aeneas/bin/aeneas -backend lean -no-progress-bar -warnings-as-errors -abort-on-error -dest verification/aeneas/engines/tls verification/aeneas/engines/tls/.lake/tls_state.llbc
```

Theorems proved on that translation:

- Every transition terminates without panic and refines the RFC server
  relation, including fatal rejection.
- The application gate opens exactly in Connected.
- Entering Connected requires a verified peer Finished at a record boundary.
- The four key-changing handshake edges reject a partial record.
- Every finite transition history preserves peer authentication before the
  application gate opens and refines the RFC relation.
- Releasing data in WaitFinished violates the application gate property.

Not proved:

- Translation and refinement of the complete buffer, parser, transcript,
  record authentication and key installation code.
- `NoEarlyDelivery` and `KeysAtRecordBoundaries` for concrete record
  observations. Both statements exist in `Spec.lean`.
- Cryptographic primitive contracts, constant-time behavior, zeroization,
  arbitrary buffer implementations, and throughput or latency bounds.

Not implemented:

- TLS 1.2, a TLS client, HelloRetryRequest, PSK resumption, early data,
  client authentication, certificate chains and other algorithm suites.
- Outgoing handshake fragmentation; the single certificate must fit one
  record and is capped at 16300 bytes. Receive record and reassembly limits
  are the capacities supplied by the world.

The tests complete certificate-validated handshakes against in-process
rustls over transport cuts, exchange application bytes in both directions
through key updates, exercise backpressure, reject early application data
and incorrect or misaligned Finished, and serve HTTPS to OpenSSL and curl.
They also reject invalid tags, exhausted sequences, misaligned KeyUpdate,
and malformed PSK offers even when declining PSK authentication.
The test-only early-release control bypasses the Finished transition and
demonstrates the forbidden application output. Upstream test peers and
certificate generation use their own allocation and ownership machinery;
the engine has no allocator dependency.

Before its first commit, the test transport driver incorrectly fed new
chunks while an output or retained input piece occupied the engine. The
driver was corrected to obey backpressure and to process retained bytes;
the assertions that input is consumed only when accepted were retained.
