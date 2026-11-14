# QUIC

What is proved about Fictionet's QUIC, how to run it, and what is not
covered.

This replacement lane is partial: eight of the original twenty TLA+ modules
and twenty-three configs have been replaced and deleted. Twelve modules and
their sixty-nine configs remain for the claims listed below. The existing
Kani harnesses and interoperability tests are unchanged.

The engine is the vendored `quinn-proto` (package `fictionet-quinn-proto`),
over the workspace's rustls fork. The SDK puts it behind two layers on the
world's datagram carrier: `services::quic::QuicLayer`, one connection, and
`services::quic::Listener`, many connections on one socket. HTTP/3
(`web::httpd::Http3`) runs over either. The engine is sans-I/O: time,
entropy and datagrams come from the caller.

Four kinds of check appear, as in the rest of `verification/`:

- **Rust exploration** in `fictionet-explore` runs the production code over
  bounded choices and requires a completed graph verdict. State keys retain
  production state and caller observations; opaque connection state is not
  replaced with an output-only key.

- **Kani** harnesses in `kani/`, compiled into the production module
  under `cfg(kani)`, so they call the production functions. Counted
  harnesses (`counted_proof!`) run under the shared counting allocator and
  bound what a step allocates: its peak against what it reserved, and the
  bytes it asks for against a linear function of its input.
- **TLA+** models in `tla/`, each with a base config that must pass and
  controls that break one part of the model and must violate the property
  named on their first line. Resource models thread their storage through
  `verification/resources/tla/Resources.tla`.
- **Tests and replays**: the engine's tests, costed replays that hold real
  runs to the same allocation bounds, and interoperability runs against
  quiche and ngtcp2.

## Rust protocol explorations

Run the cases with `cargo xtask explore quic-amplification quic-completions
quic-flight quic-final-size quic-receive quic-tokens quic-versions
quic-version-information quic-http3 quic-send-storage`.

| Case | Production state and property |
| --- | --- |
| `quic-amplification` | The path's `Credit` and the transmit loop's `Batch`, including received, sent, validation, allowance and reserved capacity. `WithinCredit` includes every pending whole segment; `Refines` compares admission and sent accounting with the RFC allowance; refusal changes no reservation. Receipts and segments range through four units and sent bytes through twenty-four, with validation, clipping and partial sends. |
| `quic-completions` | One actual `UdpLayer` socket, three tracked or untracked sends, successful encoding or local drop, and every order of admission, handoff and urgent extraction with no receive credit. `AfterHandoff` checks retired send identities; `OnceInOrder` checks the notified prefix and uniqueness; `Bounded` checks pending work. The graph checks completion progress. |
| `quic-flight` | The actual prepared datagram and `Flight::take` gate used by `QuicLayer::take_command`. Four preparations can interleave with attempted handoff, retirement and completion. `OneOutstanding` and `Ownership` check the handoff count and payload; completion uses the production datagram port's urgency rule. A refused handoff must preserve the complete gate state. |
| `quic-final-size` | The actual `Recv::ingest`, `reset` and `stop` state, including assembler state and budget counters. Empty STREAM frames carry every offset through four; FIN and RESET declarations can arrive in any order. `WithinFinal` bounds received data; `Refines` checks RFC acceptance, immutable declarations and unchanged state on rejection. `NoFinal` is a declaration witness. |
| `quic-receive` | The actual QUIC receive ring, including head, contents, capacities, payload accounting, charge and budget state. Three frames range over payload and wire-limit boundaries with header widths one through three; reads interleave anywhere. `WireAdmission` distinguishes encoded length from storage cost, `WithinWindow` bounds retention, and an independent queue checks oldest-first eviction and delivery. `NoDelivery` is a witness. |
| `quic-versions` | Production version selection and downgrade functions over every preference order on version one, version two and one draft. The checks cover `ServerChoosesOffered`, `NoDowngrade` and `NoFalseRefusal` decisions. Full packet negotiation and authenticated transcript binding remain with `VersionNegotiation.tla`. |
| `quic-version-information` | Production transport parameter parsing of zero, known and unknown versions, lists through two entries, malformed lengths and duplicate parameters. `Decision` checks exact acceptance/error classification; `NoAcceptance` is a witness. The copying-caller control checks retained storage, while transient parser allocation remains the existing counted Kani harness's claim. |
| `quic-http3` | Production `Critical::accept` and `Sending::complete` guards over four calls and a two-byte flight. `OneOfEach` and `CompletionOwned` hold. Critical-stream closure and connection allocation remain with `Http3Critical.tla`; these guard checks do not replace that model. |

The completion controls deliver at admission (`AfterHandoff`), repeat an
already delivered batch (`OnceInOrder`), or withhold urgent completion behind
receive credit (deadlock). The flight controls return ownership before
retirement (`OneOutstanding`) or withhold urgent completion (deadlock).
The receive controls pass payload length as encoded length or reject according
to storage cost; both must violate `WireAdmission`.

Version callers that ignore the offered list, skip downgrade validation, or
also judge the negotiated version after validating the attempt must violate
`ServerChoosesOffered`, `NoDowngrade`, and `NoFalseRefusal`, respectively.
The parser callers that omit the connection version or copy the peer's list
must violate `Decision` and `PaidStorage`. HTTP/3 callers that forget the
uniqueness guard or overreport accepted completion bytes must violate
`OneOfEach` and `CompletionOwned`.

The public receive API cannot bypass the final-size guards. The public parser
cannot disable zero-version, chosen-version, duplicate or trailing-entry
validation. Those internal mutations have no Rust control through these APIs.
The reservation API cannot skip pending or whole-segment accounting; it checks
each reservation before admitting it. No production guard is disabled for a
control.

Besides the storage models below, these broader models remain:

| Retained model | Unreplaced properties |
| --- | --- |
| `DatagramSend` | `PaidBacking`, `Bounded`, `TracksStorage`, `AfterRetirement`, `Once`, and report reachability across actual engine packet retirement and backing lifetimes. |
| `Http3Critical` | `CriticalOpen` and `PaidStorage` on the complete HTTP/3 layer; the guard checks cover only `OneOfEach` and `CompletionOwned`. |
| `Listener` | `Bounded`, `RoutesCurrent`, `CompletionOwned`, `PaidStorage`, and `WithinBudget` on endpoint routes, draining connections and retained sends. |
| `ReceiveAdmission` | `AckAfterProcessing`, `ReliableFramesRetained`, `StoragePaid`, `StorageTracked`, and completion reachability across authenticated packet processing. |
| `VersionNegotiation` | `Agreement`, `ClientRunsOffered`, `SettlesOnChoice`, `ClientSingleVersion`, `ServerSingleVersion`, authenticated downgrade validation, and completion/upgrade/restart reachability. |
| `VersionInformation` | The parser decision and retained-copy checks run in Rust, but `PaidStorage` also requires a completed transient allocation check. The single Kani attempt with a sixty-second, four-GiB limit failed during dependency compilation because rustls's cipher harnesses reference its disabled `tls12` module. It has no verdict; the model and all controls remain. |

These need complete production connection observations or allocation-peak
checks. Their configurations and controls still run through `verify quic`;
partial function checks are not claimed as their replacements.

### Completed exploration runs

The following run completed every case with its expected verdict. No search
hit its state or depth ceiling. Times are exploration time, excluding builds.
Counts describe this run and are not assertions in the checks.

| Production case | States | Transitions | Time |
| --- | ---: | ---: | ---: |
| Amplification | 2,185 | 34,851 | 43.70 ms |
| UDP completions | 616 | 1,317 | 4.68 ms |
| Layer flight | 29 | 40 | 30.97 us |
| Final sizes | 115 | 1,280 | 338.22 us |
| Datagram receive | 893 | 6,443 | 6.47 ms |
| Address tokens | 605 | 1,512 | 7.03 ms |
| Version decisions | 8,449 | 8,448 | 17.97 ms |
| Version Information | 2,017 | 2,016 | 4.86 ms |
| HTTP/3 guards | 68 | 308 | 90.34 us |
| Send storage, zero descriptor units | 36 | 84 | 107.04 us |
| Send storage, four descriptor units | 196 | 668 | 1.22 ms |
| Send storage, eight descriptor units | 196 | 668 | 987.84 us |
| Send storage, twelve descriptor units | 195 | 685 | 2.75 ms |

| Control or reachability witness | Expected verdict | States | Transitions | Time |
| --- | --- | ---: | ---: | ---: |
| Completion at admission | `AfterHandoff` | 13 | 14 | 30.85 us |
| Repeated completion | `OnceInOrder` | 12 | 13 | 23.40 us |
| Completion behind receive credit | Deadlock | 416 | 878 | 1.99 ms |
| Reopened flight gate | `OneOutstanding` | 4 | 4 | 1.80 us |
| Flight completion behind receive credit | Deadlock | 11 | 14 | 5.36 us |
| Final declaration witness | `NoFinal` | 1 | 2 | 1.41 us |
| Payload length passed as wire length | `WireAdmission` | 53 | 65 | 98.18 us |
| Storage cost used for wire admission | `WireAdmission` | 44 | 54 | 72.32 us |
| Datagram delivery witness | `NoDelivery` | 1 | 1 | 1.96 us |
| Token client version omitted | `ClientVersion` | 6 | 8 | 41.33 us |
| Taken token reinserted | `TakenOnce` | 68 | 152 | 906.03 us |
| Token server version omitted | `ServerVersion` | 7 | 9 | 42.43 us |
| Token validation witness | `NoValidation` | 5 | 5 | 19.65 us |
| Client offer ignored | `ServerChoosesOffered` | 37 | 37 | 2.20 ms |
| Downgrade check omitted | `NoDowngrade` | 1 | 1 | 962.39 us |
| Negotiated version also judged | `NoFalseRefusal` | 37 | 37 | 997.04 us |
| Connection version unchecked | `Decision` | 253 | 253 | 7.80 ms |
| Peer version list copied | `PaidStorage` | 1 | 1 | 126.58 us |
| Parameter acceptance witness | `NoAcceptance` | 127 | 127 | 247.83 us |
| Critical stream identity forgotten | `OneOfEach` | 2 | 2 | 1.45 us |
| Completion bytes overreported | `CompletionOwned` | 9 | 10 | 4.49 us |

All nine QUIC explorer unit tests, 407 engine unit tests and 63 SDK QUIC unit
tests passed. Clippy passed
with warnings denied on every changed crate, and the documentation build and
format check passed. The one bounded Kani attempt has no verdict for the
dependency compilation reason above. No independent peers were run by this
lane. There were no trace emitters or commands exclusive to the deleted models;
the mixed Kani/TLA commands remain for the retained models.

## Rust storage explorations

`cargo xtask explore quic-tokens` replaces `TokenVersions.tla` and its five
configs. It explores four calls, three distinct issued tokens, wire versions
one and two, and both Retry and NEW_TOKEN payloads. The peer may present any
issued token under either version. Calls use the production `TokenMemoryCache`
and the production token encoder and decoder. Authentication is checked here;
token expiry and the connection's address-validation policy are outside this
exploration.

The key includes all issued tokens and their versions, tokens already taken,
the cache's lookup and occupied slots, token queues, capacities, and the LRU
and free-slot orders. There are no mutable clocks. The fixed key material and
token issuance time are configuration, and no abstract copy of the cache or
codec runs alongside the production code.

| Property | Rust check |
| --- | --- |
| `ClientVersion` | A token returned by `TokenStore::take` was issued under the requested wire version. |
| `ServerVersion` | A token accepted by the production decoder was issued under the receiving wire version. |
| `TakenOnce` | No distinct issued token is returned from the cache more than once. |
| `BoundedCount` | Tokens for both versions together occupy at most two entries for the server. |
| `NoValidation` | This reachability check is expected to fail when an issued token authenticates. |

The controls are wrong implementations of existing public interfaces, supplied
to the same calls and checks. A `TokenStore` that maps both versions into one
namespace must violate `ClientVersion`. A `TokenStore` that puts a taken token
back must violate `TakenOnce`. A `HandshakeTokenKey` that omits the version
from authenticated data must violate `ServerVersion`. Each expected violation,
including the validation witness, is retained in `cargo xtask explore`.

`cargo xtask explore quic-send-storage` additionally explores seven calls to the
production `SendBuffer`, with limits of zero, four, eight and twelve descriptor
units. The environment writes, acknowledges any written prefix, and discards.
The key includes every buffer field, retained segments, range sets, allocation
capacity, and all budget counters. At call boundaries it checks that capacity
is paid and tracked within the limit, acknowledgement preserves reusable
capacity and its charge, refusal preserves the buffer, discard releases its
storage, and payload counts and offsets match the calls. Five consecutive
writes reach descriptor growth; the following calls cover acknowledgement and
reuse. These checks do not observe allocator peaks inside a call.

The following storage models remain. Their replacement needs observations of
transient allocations as well as call-boundary state. Existing counted Kani
harnesses and allocation tests remain unchanged; a harness previously without
a verdict does not become proved by adding these explorations.

| Retained model | Properties and controls still requiring replacement |
| --- | --- |
| `DatagramStorage` | `PaidStorage`, `Bounded`, `TracksStorage`, and `FitsRing`, plus delivery reachability. Controls omit reservation, omit old storage while growing, or copy payloads on push; each must violate `PaidStorage`. Full replacement needs the old and new ring allocations observed during growth. |
| `PacketStorage` | `TypeOK`, `StoragePaid`, `StorageBounded`, `StorageTracked`, and `SplitReserved`. Missing copy reservation and release before the last view must violate `StoragePaid`; missing split reservation must violate `SplitReserved`. Full replacement needs backing and frozen-owner lifetimes through every split, freeze, slice and drop, including allocation peaks. |
| `ReassemblyStorage` | `TypeOK`, `StoragePaid`, `StorageBounded`, and `StorageTracked`. Controls omit descriptor reservation, moving storage or copy reservation, or release before the last slice; each must violate `StoragePaid`. Full replacement needs descriptor growth, compaction and shared output lifetime observations. |
| `SendBacking` | `TypeOK`, `BackingPaid`, `BackingBounded`, and `BackingTracked`. Copying on admission and releasing on a prefix acknowledgement must each violate `BackingPaid`. Full replacement needs actual send-source admission and shared backing lifetimes through acknowledgement, reset and source drop. |
| `SendDescriptors` | `TypeOK`, `DescriptorsPaid`, `DescriptorsBounded`, and `DescriptorsTracked`. Controls omit growth reservation, omit old storage while moving, or release capacity's payment on acknowledgement; each must violate `DescriptorsPaid`. The Rust exploration checks call boundaries; transient growth allocations still need observation. |
| `VersionResources` | `AllPaid`, `WithinLimits`, `ClientTracks`, and `ServerTracks`, plus refusal, upgrade and Retry-after-restart reachability. Controls omit opening or Retry-copy reservation, omit derivation or second-key-set room, retain tried keys during replacement, release before freeing, or ignore refusal. All but refusal must violate `AllPaid`; ignoring refusal must violate `WithinLimits`. Full replacement needs actual connection key and Retry lifetimes, complete connection snapshots and transient derivation allocation observations. |

## Running

`cargo xtask quic-verify` runs the proofs that guard the version two work
and the engine's receive and send storage. Every Kani harness must report
success and every config must do what its first line says.

| Command | Runs |
| --- | --- |
| `quic-verify versions` | [Version two and negotiation](#version-two-and-negotiation): packet types, Retry integrity, the negotiation decisions and Version Information in Kani; the `VersionNegotiation` configs |
| `quic-verify transport` | [Receive and send storage](#receive-and-send-storage) and [BBR](#bbr) in Kani; the `ReassemblyStorage`, `ReceiveAdmission` and `SendDescriptors` configs |
| `quic-verify resources` | [What negotiation holds](#what-negotiation-holds): the counted harnesses and the `VersionResources` configs |
| `quic-verify all` | all three |

Set `TLA2TOOLS` to `tla2tools.jar`, and `JAVA` to Java 11 or later if
`java` is not. Run under the workstation's memory cap, with the target
directory outside the tree:

```sh
export CARGO_TARGET_DIR=<outside the tree> CARGO_BUILD_JOBS=4
systemd-run --user --scope -q --slice=fictionet-work.slice -p MemoryMax=10G \
  -p MemorySwapMax=0 cargo xtask quic-verify all
```

Each Kani run takes a slot in the work slice and holds its target
directory (`xtask/src/kani_slot.rs`), and runs in a 10 GiB scope. Each
TLC run gets 4 GiB of heap in a 6 GiB scope. Output goes to a fresh
directory under `quic-verify/` in the target directory: Kani's log per
suite, and each config's TLC log.

The other areas' proofs ([Other proofs](#other-proofs)) are not in
`quic-verify` and run by hand. A Kani harness:

```sh
cargo kani -p <fictionet-quinn-proto or fictionet> --lib -Z stubbing -Z c-ffi \
  -Z mem-predicates -Z restrict-vtable --exact --harness <module path>::<name>
```

A TLC config, from `tla/`:

```sh
java -XX:+UseParallelGC -Xmx4g -DTLA-Library=<repository>/verification/resources/tla \
  -cp "$TLA2TOOLS" tlc2.TLC -workers 2 -metadir <outside the tree> \
  -config <config> <module>.tla
```

The engine's tests: `cargo test -p fictionet-quinn-proto`. The
interoperability crates have their own test binaries, since quiche's
BoringSSL and the system OpenSSL define the same symbols:
`cargo test --locked -p fictionet-quic-interop` and
`cargo test --locked -p fictionet-quic-ngtcp2`.

## Version two and negotiation

The engine runs QUIC version 2 ([RFC 9369](https://www.rfc-editor.org/rfc/rfc9369.html))
and compatible and incompatible version negotiation
([RFC 9368](https://www.rfc-editor.org/rfc/rfc9368.html)).

How the code works:

- `version.rs` names versions 1 and 2 and the drafts, and which are
  compatible: 1 and 2 both ways, every version with itself. A peer's list
  is a `VersionList`, an inline set of the versions the engine knows.
- Long header type bits follow the packet's version
  (`LongHeaderType::from_byte` and `to_byte`). The rustls adapter maps
  each version to the fork's key schedule (`interpret_version`), and Retry
  tags use the key and nonce of the Retry's own version (`retry_integrity`).
- Every connection sends Version Information (`TransportParameters`'
  `VersionInformation`). A server checks the client's Chosen Version
  against the version of its first flight; a client checks the server's
  against the negotiated version.
- A server chooses as its TLS session reads the whole ClientHello: the
  rustls fork's QUIC server calls `quic::AnswerClientParameters`, and the
  engine's `crypto::ServerParameters::answer` runs `select_compatible` on
  the transport parameters TLS read. The offer the server chooses from is
  therefore the one TLS authenticates. `Connection::switch_server_version`
  then derives the negotiated version's Initial keys, keeping the original
  receive keys until a Handshake packet in the negotiated version arrives.
- `connection/negotiation.rs` decides each long header a connection
  receives (`Negotiation::admit`): the current keys, the other version's
  keys, a client's trial of an offered version, or a drop. A client adopts
  a tried version once a packet authenticates under its keys, and settles
  on CRYPTO data. Handshake packets must be in the negotiated version,
  0-RTT stays in the original, and a client follows a Retry only in its
  original version before it settles.
- After Version Negotiation, `ClientNegotiation::react` ignores a list
  naming the Original Version, and any list after it reacted once.
  Otherwise the client restarts in its most preferred listed version
  (`Connection::restart_in_version`), and later applies RFC 9368 section
  4's downgrade check to the server's Version Information
  (`version::negotiation_was_genuine`).
- Session tickets carry the rustls `quic::Version` of their connection. A
  server resumes only a ticket of its connection's version, and a client
  offers only one of its first flight's. Versions 1 and 2 are kept apart;
  drafts of one family are not. Address tokens authenticate the exact wire
  version.

### Kani

`quic-verify versions` runs these. None stubs a production function.

| Harness (file) | Proves |
| --- | --- |
| `long_header_types_are_each_versions_rfc_bijection` (`version_packets.rs`) | for every 32-bit version and type, `to_byte` writes the RFC 9000 or RFC 9369 type bits with the form and fixed bits set, and `from_byte` reads them back and is one-to-one on the type bits |
| `version_one_and_two_never_share_a_type_byte` | no type's byte in one version reads as that type in the other |
| `decoding_types_a_long_header_by_its_own_version` | for any first byte with the form and fixed bits set and any version, with empty connection IDs, token and payload, `ProtectedHeader::decode` types the header by its own version's table; version 0 is Version Negotiation and unknown versions are refused |
| `encoded_{initial,zero_rtt,handshake,retry}_headers_decode_in_their_version` | `Header::encode` of each type in version 1 or 2 decodes as that type and version |
| `retry_integrity_and_type_bits_follow_the_version` (`retry_integrity.rs`) | for every 32-bit version, Retry tags use RFC 9369's key and nonce exactly for version 2, RFC 9001's for version 1 and drafts 33 and 34, other keys for drafts 29 to 32, and none otherwise; the adapter runs version 2's key schedule exactly when the type bits are version 2's |
| `a_retry_in_an_unknown_version_is_never_valid` | such a Retry gets no tag and never validates |
| `the_server_chooses_only_from_the_clients_offer` (`version_negotiation.rs`) | `select_compatible` answers in its own most preferred version that it supports, the client listed and the first flight converts to, and otherwise keeps the original |
| `a_client_reacts_once_never_to_its_own_version_and_by_preference` | `react` ignores a list naming the Original Version and any list after the first; otherwise it restarts in its most preferred listed version it supports, or fails |
| `the_downgrade_check_is_sound_and_complete` | when an honest server accepted the attempt and negotiated it or a compatible version both offered, `negotiation_was_genuine` passes exactly when no version the server reports precedes the attempt in the client's preference |
| `a_client_accepts_only_a_chosen_version_it_offered` | `check_server` accepts an honest compatible choice, and any Chosen Version exactly when it was offered |
| `{initial,zero_rtt,handshake,retry}_packets_are_admitted_only_in_their_version` | in every state, `admit` takes Handshake packets only in the current version, 0-RTT only on a server in the Original Version, an Initial of another version only with that version's retained keys or as a client's trial of an offered compatible version, and a Retry only in the Original Version before a client settles; every admitted version is one the decoder accepts |
| `version_information_validates_all_versions_and_the_peer_role` (`version_information.rs`) | `read_version_information` accepts a body exactly when no version is zero and, from a client, the Available Versions include the Chosen Version |

Lists in `version_negotiation.rs` are the known versions of three
arbitrary 32-bit values. The downgrade harness runs over two-entry lists
of each kind of version (1, 2, two drafts, an unknown), and each packet
kind has its own harness: wider ones ran CBMC past 10 GiB or past an hour.

The known answers of RFC 9369 Appendix A run through the engine's encoder,
protection and decoder in `packet/rfc9369_vectors.rs`: the client and
server Initial packets and the Retry. `packet.rs`'s `header_encoding` does
the same for a version 1 Initial, and the rustls fork checks its own
version 2 key vectors.

### TLA+ (`tla/VersionNegotiation.tla`)

One client and one server negotiate over versions 1, 2 and a draft
compatible with neither. The model's header names the code of each
action. An attacker on the path can, at any moment, deliver a Version
Negotiation packet listing any versions, a server Initial in any version
(Initial keys come from the connection ID), and a client Initial with any
offer to the server. It cannot make Handshake packets, and TLS
authenticates the client's offer. Honest messages stay in the network, so
they can be delayed, reordered, replayed or dropped. Every preference list
of both sides is checked, with every Original Version the client prefers.

Invariants of the base config:

- `Agreement`: a client that completes runs the server's version.
- `NoDowngrade`: the final version is one an honest network gives: the
  server's choice for the Original Version, or for the client's most
  preferred version the server lists.
- `NoFalseRefusal`: with no attacker, a client fails only when it shares
  no version with the server.
- `ServerChoosesOffered`: the server runs a supported version the client
  offered, compatible with the first flight.
- `ClientRunsOffered`: the client runs only a version it offered.
- `ClientSingleVersion`: once settled, a client holds and accepts only its
  version's Initial keys and packets, and Handshake keys of that version.
- `ServerSingleVersion`: the server drops the original Initial keys on a
  Handshake packet in the negotiated version and reads no original Initial
  after it.
- `SettlesOnChoice`: a client settles only on the server's choice, so an
  acknowledgment in the original version, sent before the server chose,
  does not settle it.

| Config | Change | Must |
| --- | --- | --- |
| `_base` | | pass |
| `_without_genuine` | no downgrade check | violate `NoDowngrade` |
| `_without_transcript` | the client's offer unauthenticated | violate `NoDowngrade` |
| `_without_server_offer` | the server ignores the client's list | violate `ServerChoosesOffered` |
| `_without_try_offered` | the client adopts any Initial's version | violate `ClientRunsOffered` |
| `_without_drop_other` | the server keeps the original keys | violate `ServerSingleVersion` |
| `_with_negotiated_judged` | the downgrade check judges the negotiated version, not the attempt | violate `NoFalseRefusal` |
| `_without_settle_on_crypto` | any Initial in the current version settles a client | violate `SettlesOnChoice` |
| `_reaches_completion`, `_reaches_upgrade`, `_reaches_restart_upgrade` | | violate `NoCompletion`, `NoUpgrade`, `NoRestartUpgrade` |

The model has no control for ignoring a list that names the Original
Version: with the downgrade check in place, reacting to such a list still
ends in a version `NoDowngrade` allows. The Kani `react` harness proves the
code ignores such lists.

### Tests

`tests/version.rs` runs two engines through version 2 handshakes, an
upgrade from version 1, a ClientHello spread over reordered Initial
packets, version 2 Retry, a Retry before an upgrade, Version Negotiation
into version 2, a restart followed by a Retry, an ignored Version
Negotiation followed by the real one, a refusal without a common version,
a forged Version Negotiation caught by the downgrade check, tickets bound
to their version, an Initial dropped for its connection ID that is not
acknowledged, and overlapping CRYPTO data that cannot rewrite the client's
offer. Each checks the version of every long header on the wire, and the
handshakes exchange stream data. The `versions` module of
`services/quic/tests.rs` runs two `QuicLayer`s through a version 2
handshake, an upgrade, a client offering only version 1, a version 2
Retry, a Retry before an upgrade and Version Negotiation into version 2.

## What negotiation holds

A connection is charged once, as it opens, for every Initial key set it may
hold, so no change of version waits for budget. A client's copy of a Retry
is charged before it is made. A server writes its Retry and Version
Negotiation packets in its send buffer.

| Path | Storage | Charge |
| --- | --- | --- |
| A connection opens (`Endpoint::connect`, `Endpoint::accept`) | its Initial keys, another version's beside them, and one set while it is derived | `Keys::INITIAL_ROOM`, taken before the first keys are derived and held until the Initial keys are dropped (`Connection::drop_initial_keys`) |
| A client tries an offered version, a server switches, a client restarts or follows a Retry | one more key set beside the current one | within the charge at opening: tried keys are freed before a restart or Retry derives new ones |
| A client follows a Retry | the Retry Pseudo-Packet its tag covers (`packet/retry.rs`, `PseudoPacket`) | the copy's length; a refusal discards that Retry |
| A server sends a Retry (`Endpoint::retry`) | the token and the Pseudo-Packet | none: both are built in the send buffer |
| A server sends Version Negotiation | the packet | none: it is written in the send buffer |
| Version Information, version choice | none | none |

`Keys::INITIAL_ROOM` is two key sets. rustls returns its keys as values,
and the engine puts each in a box, so a set is its four keys' sizes
(`Keys::HEAP`). A derivation allocates nothing else: its HKDF expanders
are inline values. A budget without that room refuses the connection:
`connect` returns `ConnectError::Budget`, and `accept` answers
`CONNECTION_REFUSED`.

### Kani

`quic-verify resources` runs these counted harnesses.

| Harness | Proves |
| --- | --- |
| `the_counter_sees_every_allocation` | the counting allocator's own check |
| `negotiation_decisions_allocate_nothing` | reading a Version Negotiation list, `react`, `admit` and `decodable` ask for no bytes |
| `a_server_tags_a_retry_in_its_send_buffer` | no bytes asked; the tag covers the Pseudo-Packet; the buffer holds the packet, then the tag |
| `a_client_copies_a_retry_only_within_its_charge` | a refusal asks for no bytes; otherwise the peak is within the charge and the bytes asked within the Retry's length plus 21 |
| `version_negotiation_is_written_in_the_send_buffer` | no bytes asked; IDs swapped, a greasing version, then the supported ones |
| `a_retry_token_is_sealed_in_place` | no bytes asked, at most `MAX_ENCODED` bytes of the buffer used, and the token opens again |
| `a_returned_token_never_allocates` | a returned token of up to `MAX_ENCODED + 1` bytes asks for no bytes; a longer one is refused |
| `version_choices_allocate_nothing` | `VersionList::known`, `compatible_with`, `select_compatible` and `negotiation_was_genuine` ask for no bytes |
| `version_information_is_encoded_in_place` | writing Version Information asks for no bytes |
| `version_information_body_checks_the_connection_without_allocating` | `read_version_information` classifies every body against the connection's version and asks for no bytes |

The token key in `token_storage.rs` is a masking stand-in for the AEAD
that checks its tag.

### TLA+ (`tla/VersionResources.tla`)

One client and one server connection each thread a store through
`Resources.tla` in the code's order: opening with its charge, trying an
offered version, adopting it, dropping tried keys, settling, restarting
after Version Negotiation, following a Retry (copy charged, checked and
freed, then new keys), a server accepting with or without an upgrade,
dropping retained keys, and dropping the Initial keys with their charge.
A Retry may follow a restart. The rest of each connection takes and frees
budget between steps, so any charge can be refused. Units: a key set is
2, the expanders 1, a Retry copy 1, and the limit 7.

| Config | Must |
| --- | --- |
| `_base` | pass `AllPaid`, `WithinLimits`, `ClientTracks`, `ServerTracks` |
| `_without_chargeatopen` | violate `AllPaid`: keys derived with nothing charged |
| `_without_coverderivation` | violate `AllPaid`: the room leaves out the expanders |
| `_without_covertwosets` | violate `AllPaid`: the room covers one key set |
| `_without_droptriedfirst` | violate `AllPaid`: a restart derives beside the current and tried keys |
| `_without_freefirst` | violate `AllPaid`: the room is released before the keys are freed |
| `_without_chargeretrycopy` | violate `AllPaid`: the Retry copy is uncharged |
| `_without_honorrefusal` | violate `WithinLimits`: a charge goes on past a refusal |
| `_reaches_refusal`, `_reaches_upgrade`, `_reaches_restart_retry` | violate `NeverRefused`, `NeverUpgraded`, `NeverRetriedAfterRestart` |

### Replays and tests

- `crypto::rustls::tests::initial_key_derivations_stay_within_their_room`
  runs real derivations through the counting allocator: drafts, versions
  1 and 2, both sides, and connection IDs of 0, 8 and 20 bytes. Each holds
  at most half the room, so the other half pays for the set beside it.
- `tests::version_budget::a_server_retry_allocates_nothing_beyond_its_buffer`
  costs `Endpoint::retry` in versions 1 and 2 with nothing allowed.
- `tests::version_budget` runs two engines under a budget. A server
  without the room refuses the connection, and a client without it does
  not connect. Opening charges the room and nothing else while an upgrade,
  and a restart followed by a Retry, complete. A client with no room for a
  Retry's copy discards it, then follows the next one once it has room; an
  uncharged copy fails this test, since the client then follows the first
  Retry.
- `packet::retry::tests` checks the Pseudo-Packet's layout and charge, and
  `rfc9369_vectors` runs RFC 9369's Retry through `write_tagged` and
  `PseudoPacket`.

## Receive and send storage

`Endpoint::set_budget` pays for what future connections buffer and copy:
stream and CRYPTO reassembly, stream send descriptors, received
application datagrams, Initial keys and a client's copy of a Retry. A
connection `accept` is given a budget of its own pays there instead
([Connection budgets and the listener](#connection-budgets-and-the-listener)).
Wire input is charged separately, as it enters through `PacketBuffer`.

- Reassembly (`connection/assembler.rs`) keeps one descriptor per received
  piece in a heap. Compaction sorts, removes duplicates and copies the
  useful bytes into one new backing, charged first, while the original wire
  owners stay alive; every contiguous run and application slice shares
  that backing and keeps its charge. A refused compaction still removes
  duplicate ranges in place and allocates nothing. An insertion that
  cannot be paid for ends the connection with an internal error; reliable
  data is never dropped silently.
- Send descriptors (`connection/send_buffer.rs`): a write must first take
  a `Place` from `SendBuffer::place`, which exists only once its
  descriptor is paid for. A refusal leaves the source, offset and flow
  control unchanged. Capacity and its charge are kept after
  acknowledgments, and released when the stream retires or resets.
- Both containers grow through `make_room` (`connection/places.rs`): the
  charge rises to the doubled capacity, and the old allocation, alive
  beside the new one while the descriptors move, is charged until it is
  freed. Only the current capacity stays charged.
- A packet is acknowledged only once its frames were read:
  `process_decrypted_packet` returns `Received::Read` or
  `Received::Discarded`, and only read packets enter the pending
  acknowledgments, as RFC 9000 section 13.1 asks. A storage refusal closes
  the connection without acknowledging the refused packet.

### Kani

`quic-verify transport` runs these counted harnesses, with the counter's
own check.

| Harness (file) | Proves |
| --- | --- |
| `reassembly_copy_refuses_before_allocating` (`reassembly.rs`) | a refused compaction copy asks for no bytes and charges nothing |
| `reassembly_copy_and_slices_fit_the_reservation` | a copy of any four bytes, sliced in two, peaks within its charge and asks for one byte per input byte plus one owner; both slices hold the input |
| `reassembly_descriptors_refuse_before_allocating` | a refused descriptor leaves the heap empty and asks for no bytes |
| `send_empty_descriptors_fit_their_reservation` (`send_descriptors.rs`) | taking places reserves four descriptors and allocates within that charge |
| `send_descriptors_refuse_before_allocating` | a refused place allocates nothing and leaves the buffer unchanged |
| `send_descriptors_fit_their_reservation` | a write through a place, then another place, stays within the charge and advances the offset by the write |
| `descriptor_growth_charges_the_old_places_while_they_move` (`places.rs`) | `make_room` grows a full heap of four descriptors to eight, peaking within twelve descriptors' charge and asking for eight; afterwards only the eight are charged |
| `descriptor_growth_without_room_for_the_move_allocates_nothing` | a budget with room for the eight new descriptors but not the four old ones beside them refuses the growth, which allocates nothing |

The growth harnesses run `make_room` on a heap of `u64` descriptors, built
full outside it. Growing the reassembly heap through five insertions, or a
`VecDeque`, ran CBMC out of 10 GiB, as did reading the written byte back
in `send_descriptors_fit_their_reservation`; the engine's tests read it.

### TLA+

| Model | Covers | Configs |
| --- | --- | --- |
| `ReassemblyStorage.tla` | descriptor growth, one shared compacted backing, retained source owners and application slices, in descriptor and backing units | `_base` passes `StoragePaid`, `StorageBounded`, `StorageTracked`; `_without_descriptors`, `_without_moving`, `_without_copy` and `_early_release` (payment released while a slice remains) violate `StoragePaid` |
| `SendDescriptors.tla` | the deque's capacity, entries, growth, acknowledgment and disposal, in descriptor units | `_base` passes `DescriptorsPaid`, `DescriptorsBounded`, `DescriptorsTracked`; `_without_reservation`, `_without_moving` and `_release_on_ack` violate `DescriptorsPaid` |
| `ReceiveAdmission.tla` | two protected packets of two reliable frames each, partial processing, storage refusal, malformed frames, packets discarded unread after authentication, and normal or closing acknowledgments | `_base` passes `AckAfterProcessing`, `ReliableFramesRetained`, `StoragePaid`, `StorageTracked`; `_before_frames` (acknowledging at authentication) violates `AckAfterProcessing`; `_reachable` violates `NoCompletedPacket` |

### Replays and tests

The engine's resource replays measure descriptor growth and reuse,
compaction copies from charged wire input of 1, 64, 1200 and 16384 bytes
per fragment, and descriptor and copy refusal; each step is held to the
same bounds as the harnesses. A seeded test mixes small copied spans,
large retained spans, overlaps, gaps and partial reads, checking every
byte and the final release. Protected-peer tests exhaust the budget during
CRYPTO and STREAM input, check that a refused packet is neither
acknowledged nor reported as delivered, and complete a send after a
descriptor refusal once the budget is released.

## BBR

The bandwidth sampler feeds lower samples that are not application
limited to its windowed filter, so an old high estimate can expire;
application-limited samples may raise the estimate but not lower it.
Startup compares the congestion window, in bytes, with the target window.
Rates are computed in 128-bit arithmetic and saturate. BBR seeds its
pacing generator from the connection's entropy, not the host's. These
follow the [reference BBR sender](https://github.com/google/quiche/blob/main/quiche/quic/core/congestion_control/bbr_sender.cc).

`quic-verify transport` runs:

| Harness (file) | Proves |
| --- | --- |
| `bbr_bandwidth_samples_expire_without_allocating` (`bandwidth.rs`) | over any two 64-bit samples and either application-limited flag, the estimate is the newer sample unless that is application limited and no higher; nothing is allocated |
| `bbr_bandwidth_conversion_saturates_unrepresentable_rates` | every byte count over one nanosecond converts to the count times a billion, saturated, and an empty interval has no rate |
| `bbr_startup_respects_its_target_window` (`congestion.rs`) | over any window at or above the initial one and any acknowledged bytes, once the initial window is acknowledged and with no estimate yet, startup keeps the window |

Converting over longer intervals divides the 128-bit product by a
constant; for an arbitrary count the solver did not finish, so the
engine's tests check large counts over one second and the longest
duration instead. That BBR seeds its generator only from the supplied
source is the engine test `pacing_cycles_follow_the_supplied_entropy`: a
harness comparing the generator's state over an arbitrary seed ran past
half an hour in the solver whichever way it built the expected state, and
was deleted.

## Connection budgets and the listener

The shared `Listener` pays for each connection from a budget of the
connection's own, reserves the endpoint's routing storage before it grows,
offers Retry, and serves the sites `httpd::Server::served_by` installs on
UDP port 443.

- **Routing tables.** `Endpoint::reserve(connections, budget)` charges
  `Endpoint::reserved_bytes(connections)`, then makes the connection slab,
  the indexes by connection ID, initial ID, address and reset token, and
  each connection's table of its own IDs at that size. Each table is made
  for twice the entries it may hold, so hashbrown rehashes in place
  instead of growing. The endpoint then keeps to those bounds: `accept`
  refuses a connection past the reservation with `CONNECTION_REFUSED`, a
  connection holds at most seventeen local IDs (eight issued, eight more
  while a rotation waits for the peer to retire the old ones, and the
  preferred address's), one `Incoming` waits at a time, and no datagram is
  buffered for it.
- **Each connection's storage.** `accept` takes the connection's budget,
  which pays for its Initial keys and everything `set_budget` would
  otherwise pay for. A datagram whose destination connection ID names
  that connection moves its wire reservation there before it is decoded
  (`PacketBuffer::transfer`); refused, the datagram is dropped, as lost
  input would be. The listener runs each connection's engine calls in that
  budget (`Env::scoped_in`), and the child opens with
  `Accepted { info, budget }`, which `Children::budgets` hands to the
  application above.
- **Shares.** The listener's budget pays `connection_budget` when it admits
  a connection, and gets it back once nothing is charged to the
  connection's budget, which may be after the connection retires. Until
  then the share counts against `connections`. A connection past either
  limit is refused with `CONNECTION_REFUSED` before any per-connection
  state is made; existing connections go on.
- **Retry.** With `AddressValidation::Retry` an unvalidated first Initial
  gets a Retry in the listener's send buffer and nothing else.

HTTP/1 and HTTP/2 responses over TLS from a site that serves HTTP/3 carry
`Alt-Svc: h3=":443"; ma=86400`, written by the server as it writes `Date`,
so the field costs no allocation.

### Replays and tests

| Check | Holds |
| --- | --- |
| `reserving_routing_storage_stays_within_its_charge` | for 1, 3, 64 and 1,000 connections, every table `reserve` makes fits in what it charged at every moment, and it asks for no more; this is also the check on `table_bytes`, which models hashbrown's layout |
| `a_refused_reservation_allocates_nothing` | a refused reservation allocates nothing |
| `a_transfer_moves_the_whole_reservation_or_nothing` | a refused transfer leaves both budgets as they were, a transfer allocates nothing, and views that share a backing refuse |
| `a_reserved_endpoint_keeps_its_tables_through_connection_id_rotation` | two connections whose IDs expire every two seconds keep every table's capacity and the budget's charge through five lifetimes |
| `a_full_reserved_endpoint_refuses_a_connection_and_admits_one_after_a_drain` | the reservation's bound, and its release |
| `a_connection_pays_from_its_own_share_and_returns_it_once_freed` | a retired connection's share counts until its storage is freed |
| `a_retry_listener_admits_only_a_client_that_returns_its_token` | a Retry takes no share |
| `full_listener_refuses_new_initials_and_keeps_the_existing_connection` | a newcomer past the limit gets `CONNECTION_REFUSED` |
| `https_responses_advertise_http3_when_the_site_serves_it` | the `Alt-Svc` field over HTTP/1.1 and HTTP/2, its absence where the site serves no HTTP/3, and that a handler's own field is the only one sent |

The independent peers' listener runs are under
[Interoperability](#interoperability).

## Other proofs

These cover the engine and its SDK layers. `quic-verify` does not run
them; run them as in [Running](#running). Harnesses marked *no verdict*
have never finished within the memory cap; their assertions stay in place.

| Area | Kani (`kani/`) | Rust exploration or retained TLA+ |
| --- | --- | --- |
| Amplification limit (RFC 9000 section 8.1): a segment is bounded before it is built, and the whole batch is checked | `amplification.rs`: admission within received credit, and none once it is exhausted, over arbitrary 64-bit counters | `quic-amplification` explores the production path credit and transmit batch reservations; the former amplification models and configs are deleted |
| Stream final sizes (RFC 9000 sections 4.5 and 20.1): a FIN cannot end before received data or change a known size | `final_size.rs`: the guard over arbitrary ends and sizes; `a_short_final_frame_leaves_receive_state_unchanged`, the full receive path, has no verdict (Kani's compiler fails on it) | Replaced by `cargo xtask explore quic-final-size`, checking the actual receiver, RFC transition acceptance, immutable declarations, accounting and rejection stuttering. |
| Connection IDs come from the endpoint's entropy | `connection_ids.rs`: random IDs use the supplied bytes; keyed IDs validate with their key and reject other lengths | |
| Datagrams: wire admission against the advertised limit, charged sends in one inline slot, a charged receive ring, and completion after the lower carrier retires a send | `datagrams.rs`: wire limits independent of storage, and the receive ring's reservation, growth and refusal; `a_paid_datagram_moves_into_its_slot_without_allocating` and `received_datagrams_allocate_only_the_reserved_ring` have no verdict | `quic-receive` replaces the receive model; `quic-completions` checks completion. `DatagramSend.tla` and `DatagramStorage.tla` retain the allocation and engine-retirement claims |
| Wire backings: `PacketBuffer` charges its payload, shared metadata and owner before copying, and keeps the charge through splits and frozen slices | `packet_storage.rs`: refusal, copy, prefix and suffix splits with freezing, and refused splits | `PacketStorage.tla` |
| Send backings: `SendStream::write_chunk` keeps a paid backing, repays others, and refuses without taking bytes | `send_source.rs`: all five harnesses have no verdict | `SendBacking.tla` |
| Address tokens bound to the wire version, in Retry and NEW_TOKEN protection and the client's cache | `token_cache.rs`: `token_queue_removes_only_the_first_matching_version`; the other two have no verdict | Replaced by `cargo xtask explore quic-tokens`, with the three wrong-interface controls and the validation witness described above. |
| Version Information decoding | | `VersionInformation.tla` |
| The layer's completion gate and application datagram completion (`QuicLayer`, package `fictionet`) | `layer.rs` | `quic-flight` replaces the handoff and completion model |
| The listener's send ownership, admission and routing (`Listener`) | `listener.rs` | `Listener.tla` |
| HTTP/3 critical streams and write completion | `http3.rs`: critical-type uniqueness and completion; `http3_refuses_connection_storage_before_allocating` has no verdict | `Http3Critical.tla` |

Each model's header names the code it follows, and each config's first
line says whether it must pass or which property it must violate.
The Rust completion and handoff explorations check progress on their graphs;
their receive-blocked controls must deadlock.

## Interoperability

### quiche (`tests/quic-interop`)

The SDK's `QuicLayer` and `Listener` run against quiche 0.30 in both
roles, with certificate verification on: stream exchange, application
datagrams, HTTP/3 through the SDK's handlers with streamed responses and
trailers, several connections routed by connection ID on one socket,
a world UDP host serving several HTTP/3 connections, and HTTP/3 transfers
recovering from loss on a world network. Against the listener:
`an_exhausted_listener_budget_refuses_new_connections_and_keeps_the_others`
(two uploads mid-transfer finish while a third is refused, and a fourth
is admitted once one drains) and
`a_retry_listener_keeps_no_state_until_a_client_proves_its_address`. On
the real clock, which quiche's timers read,
`a_site_serves_http3_to_many_clients_at_once_on_udp_443` (32 clients on
one socket) and
`sites_at_one_address_share_udp_443_each_with_its_own_certificate` (two
hosts at one address, each client trusting only its site's CA, and an
unknown name refused in the handshake). quiche speaks only version 1, so
two tests check that an SDK client offering version 2 and an SDK server
preferring it still complete in version 1. quiche brings its own entropy
and clock, so these runs are not replayable.

### ngtcp2 (`tests/quic-ngtcp2`)

The [QUIC Interop Runner](https://github.com/quic-interop/quic-interop-runner)'s
cases run between the SDK's `QuicLayer` and ngtcp2 1.25 (with nghttp3 and
the system OpenSSL), which implements RFC 9369 and RFC 9368 independently.
`peer.c` wraps ngtcp2 with no sockets and no clock, so both endpoints share
one virtual clock on one simulated link. The link follows the runner's
simulator: 15 ms one-way delay, a 10 Mbps bottleneck with a 25-packet
queue, and drop and corruption models that impair each packet with the
given probability but never more than three in a row. Every random choice
comes from the case's seed. Long header types are read by their version's
type bits, as the runner's traces are. The crate needs `libngtcp2`,
`libngtcp2_crypto_ossl`, `libnghttp3` and OpenSSL 3.5 or later through
`pkg-config`; without them its build script warns and it has no tests.

Each case uses the runner's files and checks. `handshake` runs in version
1, as the runner defines it. In the others, the client's first flight is
in version 1 and offers 2 then 1, and the server prefers 2, so the
connection reaches version 2 by compatible negotiation, and the case
requires version 2 where the runner requires 1, with every Handshake
packet in version 2.

| Case | Files | SDK client | SDK server |
| --- | --- | --- | --- |
| `v2`: client Initial in 1, server Initial in 2, Handshake only in 2 | 1 KB | passes | passes |
| `handshake`, every long header in version 1 | 1 KB | passes | passes |
| `handshake` with a version 2 first flight | 1 KB | passes | passes |
| `transfer` | 2, 3 and 5 MB | passes | passes |
| `retry`: a Retry in version 1 carrying a token, then the upgrade | 10 KB | passes | typed known failure before ngtcp2 1.26; success required from 1.26 |
| `retry` with a version 2 first flight | 10 KB | passes | passes |
| `http3` | 5 KB, 10 KB and 500 KB | no SDK HTTP/3 client | passes |
| `handshakeloss`, 30% | 50 connections of 1 KB | passes | passes |
| `transferloss`, 2% | 2 MB | passes | passes |
| `handshakecorruption`, 30% | 50 connections of 1 KB | passes | passes |
| `transfercorruption`, 2% | 2 MB | passes | passes |
| `versionnegotiation` into version 2 | 1 KB | passes | `peer.c`'s client does not restart |

The `http3` case runs against the `Listener`.
`http3_clients_at_once_share_one_listener` runs eight clients at once on
the runner's link, and `http3_multiconnect_through_one_listener` runs the
runner's multiconnect workload (fifty connections in turn, 30% loss each
way) over HTTP/3 to one listener, which holds the earlier connections
while they drain. Every connection settles version 2.

`v2`, `handshake` and `transfer` also require the server to receive the
client's close with error code 0. The loss and corruption cases require
that the link impaired at least one packet. A control,
`the_version_2_checks_reject_a_connection_that_stays_in_version_1`, runs a
server preferring version 1 in both roles and checks that the version 2
checks reject the run.

`retry` with the SDK as server exposes a key derivation bug in ngtcp2
1.25.0. The server acknowledges incomplete ClientHello data in version 1,
then chooses version 2 only once TLS has read the complete ClientHello.
RFC 9368 section 2.3 and RFC 9369 section 4.1 permit this sequence. The
first server Initial changes the client's current destination connection
ID, but RFC 9001 section 5.2 keeps Initial secrets tied to the Retry's
source connection ID. ngtcp2 1.25.0 instead derives the version 2 keys from
the changed destination ID and discards the version 2 Initial.

Upstream fixed this in
[Derive initial key before version is negotiated](https://github.com/ngtcp2/ngtcp2/commit/6e8ed36a5da3bdaebcfbc26640fc1e532a277a66),
included in [v1.26.0](https://github.com/ngtcp2/ngtcp2/releases/tag/v1.26.0).
No issue needs filing. The case reads `ngtcp2_version` from the linked
library at runtime. Before 1.26.0 it requires the typed
`RetrySwitchUsedAnotherConnectionId` outcome: the key installation callback
used a CID different from the accepted Retry's, and the receive call did
not negotiate the new version. The callbacks still delegate to ngtcp2's
crypto backend unchanged. Unexpected success or a different failure fails
the test. From 1.26.0 the same case requires successful file transfer and
version negotiation. No case is skipped, and no error prose is matched.
The SDK's version selection and early acknowledgments remain unchanged.

## Not covered

- **Whole-engine resources.** Unordered-read range sets, stream records
  and maps, acknowledgment and loss records, CRYPTO send queues, TLS
  buffers and sessions are not charged, to a connection's own budget or
  any other; endpoint routing is charged only on an endpoint that was
  reserved. The legacy byte APIs, `Endpoint::handle` and
  `Datagrams::recv`, bypass the budget. There is no reserve for control
  packets when retained data exhausts the budget, so progress under
  sustained pressure is not established.
- **The listener.** A connection's first datagram stays charged to the
  listener's budget: it arrives before the connection has a budget.
  Admission is not per sandbox: one sandbox can hold all of a socket's
  connections. A site whose certificate `tls_when` picks serves no HTTP/3,
  since rustls picks a QUIC certificate inside the handshake.
  `Listener.tla` models one unit of stream-slot storage per connection,
  not shares, and no harness covers `PacketBuffer::transfer`.
- **TLS sessions in the opening charge.** A restart after Version
  Negotiation starts a new TLS session beside the old one; rustls exports
  no bound for a QUIC session. That a derivation allocates only the keys
  comes from reading rustls' `Keys::initial`; the replay confirms it for
  ring.
- **The models are not refinements of the code.** Each remaining TLA+ model
  is hand-written to the code's shape and abstracts cryptography, parsing
  and byte sizes. None replays production traces.
- **Kani is bounded.** Lists of two or three versions, four-byte inputs,
  one growth from four descriptors to eight. The harnesses prove the
  functions they call, not the connection around them.
- **Version two.** Tickets keep versions 1 and 2 apart but not drafts of
  one family. A ticket from an upgraded connection belongs to the
  negotiated version, so a client starting in version 1 does not resume
  it. The model leaves out Retry, 0-RTT, tickets, a ClientHello split
  across packets, and servers whose Available Versions differ from the
  ones they accept. Drafts' Initial salts are checked only by the fork's
  own table.
- **Interoperability.** The ngtcp2 runs share virtual time and say nothing
  about real-time behavior; its server holds one connection; HTTP/3 runs
  only with the SDK as server; resumption, 0-RTT, key update and
  migration over version 2 are not among the cases. quiche speaks only
  version 1. ECN and local addresses are not carried by the datagram
  carrier, and path MTU discovery is off.
- **BBR.** The proofs cover the sampler, rate conversion and startup
  window, not seeding, the whole controller, recovery or pacing.

## Key audit baseline

These baselines ran on 2026-11-14 under the 6 GiB cap, after the Layer
contract and runner changes. The commit column names the merged source
with this audit series applied. Other bounds retain their earlier strength.

| Baseline | States | Transitions | Merges | Time | Verdict | Commit |
| --- | ---: | ---: | ---: | --- | --- | --- |
| QUIC UDP completions | 616 | 1,317 | 702 | 12.12ms | Holds, key audited | 9fd7baa1f with these changes |
| HTTP/3 guards | 68 | 308 | 241 | 368.27µs | Holds, key audited | 9fd7baa1f with these changes |
| QUIC version decisions | 8,449 | 8,448 | 0 | 11.36s | Holds, key audited, no merges | 9fd7baa1f with these changes |
| QUIC version decisions with independent list construction | 42,241 | 50,688 | 8,448 | 23.84s | Holds, key audited | 9fd7baa1f with these changes |
| QUIC final sizes | 115 | 1,280 | 1,166 | 32.84ms | Holds, key audited | 9fd7baa1f with these changes |
| QUIC address tokens | 605 | 1,512 | 908 | 33.27ms | Holds, key audited | 9fd7baa1f with these changes |
| QUIC version information | 2,017 | 2,016 | 0 | 302.53ms | Holds, key audited, no merges | 9fd7baa1f with these changes |
| QUIC version information across transport fragments | 30,961 | 55,872 | 24,912 | 691.34ms | Holds, key audited | 9fd7baa1f with these changes |
| QUIC datagram receive | 893 | 6,443 | 5,551 | 118.25ms | Holds, key audited | 9fd7baa1f with these changes |
| QUIC send storage with 0 descriptor units | 36 | 84 | 49 | 302.65µs | Holds, key audited | 9fd7baa1f with these changes |
| QUIC layer flight | 29 | 40 | 12 | 80.73µs | Holds, key audited | 9fd7baa1f with these changes |
| QUIC amplification reservations | 2,185 | 34,851 | 32,667 | 1.12s | Holds, key audited | 9fd7baa1f with these changes |

The original version graphs have no merges, so their audits compare no
merged states. The additional baselines merge independent list preparation
and transport fragment accumulation before production calls. They cover
caller preparation, not intermediate parser or packet protocol steps.
