# TLS replacement contract

Run `cargo xtask explore tls-contract tls-starttls tls-dns`. The baselines
must finish with `Holds`; each control must find the property it names.
Reaching a state or depth ceiling is not a verdict.

These checks run production `Secure`, `Switch`, listener routing and encrypted
DNS fronts. They specify replacement behavior, not arbitrary replacements'
cryptography. [The TLS area](../tls/README.md) uses a real rustls peer.

Secure and STARTTLS key on the state the code holds, through snapshots
behind the `explore` feature (`Secure::snapshot`, `Chain::held`,
`Switch::held`, `Harness::room`, the TLS layer's snapshot), never on the
path of choices; Secure's baseline runs with the key audited. Listener and
DNS transitions run complete deterministic world episodes and retain
callback observations. No live world remains behind a terminal key.

Where a control breaks a rule of the production code, the rule is taken
out behind `explore` (off in every normal build) and chosen at run time,
in the same form as the world core's mutations.

## Deferred applications

`explore/src/tls_contract_secure.rs` runs the real secure composition under
every ordering of three two-byte chunks (`Bound`), negotiation, failure,
backpressure release, and one control event. Failure can follow success. Two
negotiated protocol values are covered. The environment may go quiet at any
point. `Secure_live.cfg`'s properties are a recurring predicate over the
finished graph (`owed`), with the application's release of backpressure as
the fair choice, as `LiveSpec` made `Deliver` fair.

| Property | Rust check |
| --- | --- |
| `Deferred` | The actual negotiation is established when construction runs. |
| `FactoryOnce` | Construction runs at most once. |
| `NegotiatedValue` | The application uses the selected protocol. |
| `NoPlaintextOutsideEstablished` | Every data callback observes actual establishment, including after failure. |
| `ExactlyOnce` | No received input offset repeats. |
| `InOrder` | Received bytes are a prefix of the independent input history. |
| `Progress`, `FactoryProgress` | Recurring: an established connection constructs the application and delivers all input. |
| `ControlProgress` | Recurring: end, reset and written credit reach the application, including after failure. |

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
| `without_takefactory` | A mutation of `Secure`: once used, the factory slot holds another factory instead of nothing (`Secure::keep_factory`), so the layer above is made again: `FactoryOnce`. An `FnOnce` cannot run twice, so the explorer hands in the second. |

The three progress controls must end on an execution that still owes the
property they name.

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
tests through `tests/support/starttls.rs`. Its key is the session's input,
output and counts, the TLS session it negotiated, what the switch holds and
what the harness holds. Five concrete pieces split STARTTLS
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
(`without_prefix`).

Over DNS over TLS the client also ends its side, and must read the server's
end within a second of its last answer (`Progress`). The two rules of the
front's queries the model dropped are mutations of `Queried` behind
`explore` (`DnsMutation` in `src/stdlib/world/net/dns/encrypted.rs`):

| Old control | Mutation | Must find |
| --- | --- | --- |
| `without_consume` | an answered query stays in the list of queries with the resolver (`KeepAsked`) | `Progress`: the connection never ends. The job runner answers each query once, so `CompletedOnce` cannot fail through it; the list is what lets the connection end. |
| `without_fifo` | the newest answer goes down first (`NewestFirst`) | `ResponseOrder` |

DoT intentionally answers in completion order; HTTP/2 has independent exchanges.
Their request-order counterexamples exercise the correct code.

## Rust results

All baselines completed with `Holds`; every control found the property it
names. Both stronger request-order claims produced the expected
counterexample. No exploration reached a ceiling. Times exclude compilation
and STARTTLS fixture construction. The old models' state counts, for
comparison: `Secure_base` 728, `Starttls_base` 28, `EncryptedDns_dot` 106.

| Baseline | States | Time |
| --- | ---: | ---: |
| Secure, key audited | 408 | 3.77 ms |
| Listener selection | 145 | 405 ms |
| STARTTLS careful | 26 | 0.79 ms |
| STARTTLS hands over suffix | 70 | 1.40 ms |
| STARTTLS refuses suffix | 20 | 0.39 ms |
| DoT | 9 | 7.54 ms |
| HTTP/1 DoH | 9 | 5.07 ms |
| HTTP/2 DoH | 9 | 5.17 ms |

All four abstract models and their configs were deleted with these checks.
They had no dedicated trace emitter or xtask subcommand.

## Existing Kani checks

`kani/Buffers.rs` calls real `Chunk::advance` and `Chunk::split_to` over four
arbitrary bytes, every split, and two partial admissions. It checks cursor
arithmetic, byte identity, and exclusion of a selected plaintext prefix. Its
two stubbing controls remain. These harnesses and the TLS accounting harnesses
are unchanged and were not rerun in this lane.

## Key audit baseline

These baselines ran on 2026-11-14 under the 6 GiB cap, after the Layer
contract and runner changes. The commit column names the merged source
with this audit series applied. Other bounds retain their earlier strength.

| Baseline | States | Transitions | Merges | Time | Verdict | Commit |
| --- | ---: | ---: | ---: | --- | --- | --- |
| STARTTLS Refuses | 20 | 36 | 17 | 835.73µs | Holds, key audited | 9fd7baa1f with these changes |
| encrypted DNS with independent query encodings | 41 | 48 | 8 | 61.82ms | Holds, key audited | 9fd7baa1f with these changes |
| encrypted DNS Dot | 9 | 8 | 0 | 37.53ms | Holds, key audited, no merges | 9fd7baa1f with these changes |

The original DoT graph has no merges. The additional baseline encodes the
two queries in either order, then consumes both encodings in the production
episode. Its merges cover caller preparation, not intermediate TLS steps.
