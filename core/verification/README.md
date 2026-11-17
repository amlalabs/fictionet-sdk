Regenerate the whole source translations from the repository root:

```bash
cargo xtask aeneas
```

Use `cargo xtask aeneas --check` to regenerate in a temporary directory and
reject differences. `cargo xtask aeneas --help` documents the tool paths and
environment variables. Every translator takes the shared translation lock.

This library uses `core/verification/FictionetCore.lean`.
Run `lake build` in this directory after regeneration. Before a merge, run
`cargo xtask verify core`: it checks the translation, then builds this package
and every Lean package that requires it.

- `Machine.lean`: what a two-way machine's spec is (`Spec`, its `Laws`) and
  the spec of a lower and an upper machine as one machine (`Spec.stack`),
  which is again a two-way machine's spec. `Spec.stack_laws`: the pair's spec
  keeps the laws when what each machine guarantees its neighbor is, through
  the adapter, what the neighbor assumes. A pair's steps end because of a
  rank on the two machines together (`Joint`), which each adjacent pair owes.
  `Calm` is a law on one machine that gives every pair of calm machines its
  rank (`Calm.joint`) and makes their pair calm (`Calm.stack`). Reads no
  translation.
- `Stack.lean`: what it means for a translated machine to refine its spec
  (`Refines`), one theorem per translated function of `core/src/stack.rs`,
  and `stack_refines`: a `Stack` of two machines that refine their specs
  refines the pair's spec. `Refines.reach`: every state a world can bring a
  refining machine to is one its spec reaches.
- `ExampleSpec.lean`, `Example.lean`: `stack_refines` applied twice, to a
  stack of three layers of small machines translated from
  `core/src/stack/example.rs`, and `three_layers_hold_evens` about that
  translated stack.
- `network/`: the network's proofs, a package of its own. `NetHeader.lean`:
  the network's `destination` over `core/src/net/header.rs`
  reads, for every byte slice, the destination `NetworkSpec.destination`
  reads (`destination_spec`). `NetSorted.lean`: the halving search and the
  insertion of `core/src/sorted.rs` (`place_of_spec`, `insert_spec`).
  `NetLookup.lean`: the route lookup of `core/src/net/lookup.rs` returns the
  port of the deepest node with one on the destination's path (`find_spec`,
  `port_for_spec`); building the trees (`grow`, `add`) is not proved yet.
  `NetRouteFacts.lean` (spec only): the spec's `route` picks the first
  longest covering route (`route_first_longest`). The
  spec is `network-spec/NetworkSpec.lean`.
  `NetContainment.lean` (spec only): containment for every run of the spec,
  for any bytes the ports send. No packet is invented (`run_provenance`),
  packets leave only where the configured routes send them
  (`run_contained`), no packet changes a route (`run_routes_fixed`), and
  taken = delivered + dropped + held (`run_counted`). So with no route to a
  gateway port, nothing is pulled at a gateway (`run_no_gateway`,
  `no_route_to_gateway`); a world with no gateway port is the case where
  that premise holds trivially. `trace_lift_of_refinement` and the
  `*_of_trace_lift` theorems carry these to any implementation whose
  created machines stand for the initial state and whose `step_refines` and
  `next_refines` hold.
  `NetImpl.lean`: the translated network as the spec's `Implementation`
  (`translated`). The adapter builds the configuration with the translated
  setup calls, picks ports with `at`, and calls the translated `step` and
  `Source::next`; `view` reads the machine's own fields. Proved:
  `bytes_cover` (every byte string is a packet), `created_represents` (a
  created machine stands for the initial state, the trace lift's first
  premise) and `initialization_in_room` (every valid configuration whose
  lists fit the platform's `Vec`s is created). `NetRanked.lean`: `Ranked::new`.
  `NetRankedOps.lean`: every other `Ranked` function (`earlier`, `exchange`,
  `up`, `down`, `least`, `set`, `clear`): `least` gives an id whose key no
  other key comes before, and `set` and `clear` change exactly one id's key.
  Not proved yet: `step_refines` and `next_refines` for `translated`, so
  containment over the translation is not proved yet.

  **The trusted part.** The edge code that moves bytes between a gateway
  port and real sockets (or a guest's card) is not translated and is outside
  every claim above. It must be one function that attaches only to ports the
  configuration marks as gateways (`Config.gateways`) and to no other port,
  sends only the bytes `next` pulls at that gateway port, and hands real
  replies to `step` at that port. In a world whose configuration marks no
  gateway port, the edge attaches nowhere: that case rests entirely on this
  rule, since no theorem about the network can say more than that nothing
  is pulled at a port the edge does not read. No such edge is in the
  repository yet.
- `DomainNameProofs.lean`: the shared domain specification's label and wire
  lengths, label boundaries, octet folding and comparison obligations over
  `core/src/domain_names.rs`.
- `DomainNameSyntax.lean`: preferred labels and names, host labels and names,
  optional root dots and SNI hostname syntax over the same translation.
  `DomainNameSyntaxFacts.lean` derives the text and wire length relationship
  and label splitting facts from the spec without importing the translation.
  Certificate matching and HTTP host obligations remain
  before the complete `DomainNames.Conforms` can be established.
- `DomainNameEncoding.lean`: direct DNS encoding into a fixed buffer,
  including the final root octet and the returned span's length bound.
  `DomainNameEncodingFacts.lean` relates the spec's byte encoding and wire length.
- `DomainNameSni.lean`: SNI lists with a fixed type bitmap, exact wire size limits
  and the proved hostname validator. `DomainNameSniFacts.lean` relates bitmap
  traversal to the spec's duplicate and payload conditions.
- `DomainNameUri.lean`: registered-name syntax, complete percent triplets and
  case-only registered-name comparison. `DomainNameUriFacts.lean` states the
  specification's scanner recurrence without importing translated code.
- `DomainNameMatch.lean`: certificate DNS-ID matching under the whole-leftmost
  wildcard policy and Common Name fallback gated by identifier presence.
  `DomainNameMatchFacts.lean` proves the label-by-label matcher equals the
  spec's `dnsIdMatch` without importing translated code.
- `Timers.lean`: one theorem per translated function of `core/src/timers.rs`
  and `timers_refines`: for every row count `N` and capacity `C` a `usize`
  holds, the translated `TimerTable<N, C>` meets
  `TimersSpec.RequiredRowRefinement N C` (the spec package in `timers-spec`)
  over every `usize` row, rows past `N` included, and every `u64` time.
  `TimersFacts.lean`: facts about the spec's table that read no translation.
- `Entropy.lean`: one theorem per translated function of
  `core/src/entropy.rs`. For the stream, every generator value whose
  instance computes a spec generator (`Computes`) is all the proofs assume
  about it, and `stream_obligations` says the translated stream meets every
  field of `EntropySpec.StreamObligations` (the spec package
  `entropy-spec`). The ChaCha20 block function is proved equal to
  `Generator.chacha20`, which the spec defines from `CryptoSpec.chachaBlock`
  (`chacha20_block_spec`), so `chacha20_stream_obligations`, the theorem for
  `Stream::new`, has no hypothesis. `EntropyFacts.lean` holds the spec-only
  lemmas it uses and reads no translation.
- `Crypto.lean`, `CryptoTls13.lean`: one theorem per translated function of
  `core/src/crypto.rs` (HMAC, HKDF, HKDF-Expand-Label, the nonce, the SSH
  key derivation) and `core/src/crypto/tls13.rs` (the TLS 1.3 key
  schedule), each equal to its `CryptoSpec` definition (the spec package
  `crypto-spec`). The functions are generic over their hash; the proofs
  assume only that the trait instance is a Lean incremental hash that
  computes a valid hash with a block of at most 128 octets (`HashHyp`).
  `CryptoObligations.lean`: `translated_obligations`, every field of
  `CryptoSpec.Constructions.Obligations` for the translated functions.
  `CryptoVectors.lean`: the RFC 4231, RFC 5869, RFC 8448 and RFC 9001
  examples, stated about the translated functions and checked by the
  kernel.
- `CryptoSha1.lean`: one theorem per translated function of
  `core/src/crypto/sha1.rs`. `compress_spec`: the compression function is
  RFC 6234 6.1's. A state stands for the message it has absorbed
  (`Absorbs`); `update_spec` and `finish_spec` keep and read that, so
  `sha1_computes` proves the translation, as a Lean incremental hash
  (`sha1Hash`), meets the `sha1_computes` field of
  `CryptoSpec.CryptoImpl.Obligations`, with no hypothesis.
