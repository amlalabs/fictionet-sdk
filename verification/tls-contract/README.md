# TLS replacement contract

Run `cargo xtask explore tls-contract tls-starttls tls-dns`. The baselines
must finish with `Holds`; each wrong public component must fail its named
property. Reaching a state or depth ceiling is not a verdict.

These checks run production `Secure`, `Switch`, listener routing and encrypted
DNS fronts. They specify replacement behavior, not arbitrary replacements'
cryptography. [The TLS area](../tls/README.md) uses a real rustls peer.

Secure and STARTTLS keys retain complete typed input histories plus observations.
They replay opaque production state, never merge it on a partial snapshot.
Listener and DNS transitions run complete deterministic world episodes and
retain callback observations. No live world remains behind a terminal key.

## Deferred applications

`explore/src/tls_contract_secure.rs` runs the real secure composition under
every ordering of two two-byte chunks, negotiation, failure, backpressure release,
and one control event. Failure can follow success. Two negotiated protocol values
are covered. Progress is checked after a finite release of backpressure, not
against an indefinitely starving scheduler.

| Property | Rust check |
| --- | --- |
| `Deferred` | The actual negotiation is established when construction runs. |
| `FactoryOnce` | Construction runs at most once. |
| `NegotiatedValue` | The application uses the selected protocol. |
| `NoPlaintextOutsideEstablished` | Every data callback observes actual establishment, including after failure. |
| `ExactlyOnce` | No received input offset repeats. |
| `InOrder` | Received bytes are a prefix of the independent input history. |
| `Progress`, `FactoryProgress` | After release, an established connection constructs the application and delivers all input. |
| `ControlProgress` | End, reset and written credit reach the application, including after failure. |

| Former control | Wrong public part and expected violation |
| --- | --- |
| `without_waitestablished` | Negotiation claims success while pending: `Deferred`. |
| `without_stopfailed` | Negotiation conceals failure: `NoPlaintextOutsideEstablished`. |
| `without_capturenegotiated` | Application uses the wrong protocol: `NegotiatedValue`. |
| `without_takebuffer` | Lower layer repeats a data event: `ExactlyOnce`. |
| `without_fifo` | Application reverses accepted bytes: `InOrder`. |
| `without_construct` | Negotiation conceals success: `FactoryProgress`. |
| `without_control` | Lower layer drops a control: `ControlProgress`. |
| `without_drain` | Application drops accepted plaintext: `Progress`. |
| `without_takefactory` | No control: the API consumes an `FnOnce` factory. |

## Listener selection

`explore/src/tls_contract_listener.rs` runs host installation, TCP acceptance,
certificate selection and application routing. Two listeners have two sites
each. The cases cover their independent installation orders, both listeners,
requested and negotiated exact/fallback/absent names, and empty/nonempty ALPN.
Cross-listener installation interleavings that commute share one setup.

| Property | Rust check |
| --- | --- |
| `FirstFactory`, `FactoryIsolation` | The invoked factory is the first installed on the accepting listener. |
| `CertificateIsolation` | Selection returns the requested site's actual certificate from that listener. |
| `ProtocolIsolation` | Selection advertises that site's list, including an empty list. |
| `CertificateUnchanged` | Shared chain and private key material remain unchanged. |
| `ApplicationAfterNegotiation`, `ApplicationOnce` | Construction follows negotiation and happens at most once. |
| `NegotiatedApplication` | Routing and connection metadata use negotiated name and protocol. |

Wrong selection jobs substitute another certificate or protocol list and must
fail `CertificateIsolation` or `ProtocolIsolation`
(`without_localcertificate`, `without_localprotocols`). A negotiator reporting
the requested rather than negotiated name must fail `NegotiatedApplication`
(`without_usenegotiated`).

The public API offers no callback that replaces the listener's stored first
factory or selects another listener's factory (`without_keepfirst`,
`without_localfactory`). Shared certificate material cannot be mutated through
the selected shared reference (`without_preservecertificate`). Construction
consumes `FnOnce` (`without_takefactory`). Secure's dishonest negotiation
control covers construction before establishment (`without_waitestablished`).

## STARTTLS

`explore/src/tls_starttls.rs` shares the actual mail session with integration
tests through `tests/support/starttls.rs`. Five concrete pieces split STARTTLS
and a pipelined command. Every coalescing of those boundaries is explored,
interleaved with whole or one-byte partial output completion. The exploration
ends at successor takeover; existing integration tests exercise the subsequent
real handshake and subscription handoff.

| Property | Rust check |
| --- | --- |
| `NoPlainPastBoundary` | The actual parser produces no reply to a command pipelined after STARTTLS. |
| `NoPlaintextReplay` | No nonempty data from before takeover reaches the secure successor. |
| `PlaintextFence` | Every plaintext output byte has completed at handover. |

The careful session and both careless variants (handing over or refusing data)
must hold. A wrong predecessor that keeps parsing fails `NoPlainPastBoundary`
(`without_stop`). Early handover fails `PlaintextFence` (`without_fence`).
A successor that inherits old data fails `NoPlaintextReplay`
(`without_discard`) for both careless variants. These are wrong public
`Layer`, `Handoff` and `Successor` implementations.

## Encrypted DNS

`explore/src/tls_contract_dns.rs` runs DoT and both DoH fronts over real
production TCP and HTTP framing, with replaceable negotiation and query service.
Two distinguishable messages cover both service completion orders, whole input
or a split after its first byte, and successful/failed negotiation. The peer
independently parses responses and DNS identities. This bound uses two queries;
the old abstract model used three.

| Property | Rust check |
| --- | --- |
| `EstablishedOnly` | Service admission observes actual success; failed negotiation admits and answers nothing. |
| `CompletedOnce` | Each query completes once. |
| `ResponseIdentity` | Each DNS identity appears once on its matching HTTP exchange where applicable. |
| `ByteOrder` | Response bytes decode as the corresponding DNS response. |
| `ResponseOrder` | DoT and HTTP/1 emit in completion order; HTTP/1 serializes requests. |
| `RequestOrder` | The stronger request-order claim is an expected failure for DoT and HTTP/2. |

Premature establishment fails `EstablishedOnly` (`without_gate`). A service
returning another query's answer fails `ResponseIdentity`
(`without_identity`); reversing answer bytes fails `ByteOrder`
(`without_prefix`). The service returns one future result: it cannot submit a
frontend generation twice or reorder the frontend's completed-answer queue.
There are no public service controls for `without_consume` or `without_fifo`.

DoT intentionally answers in completion order; HTTP/2 has independent exchanges.
Their request-order counterexamples exercise the correct code.

## Rust results

All baselines completed with `Holds`; every listed wrong part reported its
named violation. Both stronger request-order claims produced the expected
counterexample. No exploration reached a ceiling. Times exclude compilation
and STARTTLS fixture construction.

| Baseline | States | Time |
| --- | ---: | ---: |
| Secure | 1,796 | 4.13 ms |
| Listener selection | 145 | 560 ms |
| STARTTLS careful | 322 | 5.73 ms |
| STARTTLS hands over suffix | 322 | 4.33 ms |
| STARTTLS refuses suffix | 82 | 0.31 ms |
| DoT | 9 | 15.21 ms |
| HTTP/1 DoH | 9 | 7.98 ms |
| HTTP/2 DoH | 9 | 8.71 ms |

All four abstract models and their configs were deleted with these checks.
They had no dedicated trace emitter or xtask subcommand.

## Existing Kani checks

`kani/Buffers.rs` calls real `Chunk::advance` and `Chunk::split_to` over four
arbitrary bytes, every split, and two partial admissions. It checks cursor
arithmetic, byte identity, and exclusion of a selected plaintext prefix. Its
two stubbing controls remain. These harnesses and the TLS accounting harnesses
are unchanged and were not rerun in this lane.
