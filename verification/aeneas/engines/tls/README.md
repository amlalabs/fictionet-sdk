# TLS server

The server implements TLS 1.3 with TLS_AES_128_GCM_SHA256, X25519, and
ecdsa_secp256r1_sha256. Cryptography, entropy, the certificate, private key,
and writable byte storage are supplied by the world. The engine allocates
nothing and owns no child machine or application callback.

There is one input and one output per neighbor:

```rust
impl SM<Input<B>> for Tls<B, A, H, K, S, R>
impl Source<Network<B>> for Tls<B, A, H, K, S, R>
impl SM<Command<B>> for Tls<B, A, H, K, S, R>
impl Source<Output<B>> for Tls<B, A, H, K, S, R>
```

The network supplies `Input::Bytes(Piece<B>)` and transmit storage through
`Input::Buffer(B)`. The application supplies `Command::Application`,
`Command::KeyUpdate`, `Command::Close`, and receive storage through
`Command::Buffer(B)`. Each input retains at most one item until it can
proceed. This is one flow, with plain pulling and no flow names or credit.

`Source<Network<B>>::next` makes `Network::Bytes { bytes, length }` directly
from the handshake phase, pending command, key-update response, or alert.
It advances the outgoing handshake only when pulled. There is no output
queue. The world returns this buffer through `Input::Buffer`.
`Source<Output<B>>::next` transfers the retained authenticated receive
record as `Output::Application { bytes, start, length }`. It cannot
consume network output. The world returns receive storage through
`Command::Buffer`. A terminal `Output::Closed` or `Output::Failed` is
reported once. Close follows previously accepted writes.

Public names added: `Input`, `Input::Bytes`, `Input::Buffer`, `Network`,
`Network::Bytes` (fields `bytes`, `length`), and `Command::Buffer`.
Public names removed: `Output::Network` (fields `bytes`, `length`).
The `SM<Piece<B>>` and `SM<B>` implementations are replaced by
`SM<Input<B>>`; the application implementations remain. The other public
types, methods, and variants are unchanged.

## Verification

`Spec.lean` describes RFC 8446 Appendix A.2, including optional retry, PSK,
early-data, and client-authentication branches. The concrete server uses
the direct certificate-authenticated path. Key-changing messages must end
their records. The specification also identifies the direct server phases
that send a handshake flight or process network records.

`TlsState.lean` is Aeneas output from the actual `state.rs`, translated
as a standalone crate. It includes the transition, application gate,
handshake-flight predicate, network-receive predicate, and application
delivery predicate used by the engine. Regenerate from the repository root:

```sh
CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/io-tls-target systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G /home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon rustc --preset=aeneas --error-on-warnings --start-from crate::transition --start-from crate::application_allowed --start-from crate::flight_pending --start-from crate::receiving_allowed --start-from crate::delivery_allowed --dest-file verification/aeneas/engines/tls/.lake/tls_state.llbc -- --crate-name tls_state --crate-type lib --edition=2024 engines/src/tls/state.rs
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G /home/souvik/tools/aeneas/bin/aeneas -backend lean -no-progress-bar -warnings-as-errors -abort-on-error -dest verification/aeneas/engines/tls verification/aeneas/engines/tls/.lake/tls_state.llbc
```

Theorems on the translated Rust, with every previous theorem retained:

- Every transition terminates without panic and refines the RFC server
  relation, including fatal rejection.
- The application gate opens exactly in Connected. Entering Connected
  requires a verified peer Finished at a record boundary.
- All four key-changing handshake edges reject a partial record.
- Every finite transition history preserves peer authentication before
  the application gate opens and refines RFC reachability.
- Releasing data in WaitFinished violates the application gate property.
- The handshake-flight and receive predicates agree with the RFC phases.
  A pending handshake flight prevents network record processing.
- The delivery gate requires both retained data and Connected.
  Every finite translated history reaching an open delivery gate has
  checked the peer Finished at its record boundary.

Not proved:

- Translation or refinement of the complete input/output, buffer, parser,
  transcript, record-authentication, or key-installation implementation.
- The concrete observation properties `NoEarlyDelivery` and
  `KeysAtRecordBoundaries` defined in the specification.
- Cryptographic primitive contracts, constant-time behavior, zeroization,
  arbitrary buffer implementations, or throughput and latency bounds.

Tests preserve certificate-validated rustls handshakes across transport
cuts, application bytes in both directions through key updates, rejection
of early data and incorrect or misaligned Finished, malformed PSK offers,
invalid tags, exhausted sequences, and HTTPS interoperability with
OpenSSL and curl. Additional properties cover independent output pulling,
returned storage, ordered writes and close, and single terminal delivery.
The early-release control still demonstrates forbidden application output.

Unsupported behavior is unchanged: TLS 1.2, a client, HelloRetryRequest,
PSK resumption, early data, client authentication, certificate chains,
other algorithm suites, and outgoing handshake fragmentation. The single
certificate is capped at 16300 bytes and must fit one record. Incoming
record and handshake limits are the supplied buffer capacities.
