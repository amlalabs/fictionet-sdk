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

- `Machine.lean`: what a two-way machine's spec is (`Spec`, its `Laws`, and
  its room, wake and `Progress` laws; the room question carries the item,
  `roomBelow a x`, and an outlet fits a taker, `Outlet.fits`, when it holds
  an item and the taker has room for whichever item it gives next) and the
  spec of a lower and an upper
  machine as one machine (`Spec.stack`), which is again a two-way machine's
  spec. A step of the pair is one `Talk.settle`: the first machine takes the
  inputs, then each machine steps only for a reason (its work is waiting, or
  its neighbor holds an item it has room for) until both are at rest.
  `Spec.stack_laws`: the pair's spec keeps the laws when what each machine
  guarantees its neighbor is, through the adapter, what the neighbor assumes.
  `Spec.stack_progress`: it keeps the progress laws when the two machines
  never wait on each other (`Spec.Free`). A pair's steps end because of a
  rank on the two machines together (`Joint`), which each adjacent pair owes.
  `Calm` is a law on one machine that gives every pair of calm machines its
  rank (`Calm.joint`) and makes their pair calm (`Calm.stack`). `Starts` is
  what a constructor owes. `Spec.over` and `Spec.ofTransitions` build a spec
  from another spec or from a protocol's transitions. Reads no translation.
- `Stack.lean`: what it means for a translated machine to refine its spec
  (`Layer`, `Refines`), one theorem per translated function of
  `core/src/stack.rs`, and `stack_refines`: a `Stack` of two machines that
  refine their specs refines the pair's spec. The Rust stack asks the taker
  about the item the giver shows (`Room::room_for`), so the theorem takes
  `Spec.Even`: the taker answers alike for every item the giver may give
  next, which every pair of givers that give one item at a time has
  (`Spec.Even.of_determined`), and every pair of rooms that do not look at
  the item (`Spec.Even.of_rooms`). `stack_starts`: two machines
  that start in their specs start, stacked, in the pair's. `Refines.reach`:
  every state a world can bring a refining machine to is one its spec
  reaches.
- `Fork.lean`: one lower machine with two faces and an upper machine on
  each, over the translation of `core/src/stack/fork.rs`. A machine has two
  faces when two specs over one state describe it and share its lower sides
  (`Faces`). A stack on one face of such a machine has two faces again
  (`Spec.aside`, `Spec.aside_laws`, `Spec.aside_progress`,
  `Spec.aside_faces`, `aside_refines`), and so has a stack under an upper
  machine with two faces (`Spec.stack_faces`), which can then be a fork's
  lower machine. The fork is the first step taken twice,
  so `fork_refines` is `stack_refines` and `aside_refines`, each used
  twice: the fork refines its spec on both faces, over one relation, for
  any joint rank of the lower machine with the first upper and of that pair
  with the second. `Spec.fork_faces`: the fork has two faces like its lower
  machine. `fork_starts`: three machines that start in their specs start,
  joined, in the fork's. `Faces.reach`: moves on both faces in any order
  keep the relation. `Calm.aside` gives the second joint rank for calm
  machines (`fork_refines_calm`). `fork_step_first` and the theorems after
  it: the functions of the Rust `Fork` are the two layers' functions. No
  machine in the tree has two faces yet, so `Faces` has no instance here.
  A third upper machine on the lower machine's third face
  (`Stack::new(Fork::new(..), third)` in Rust): the fork seen from that
  face is `Spec.aside` taken twice (`Spec.forkBase`, `fork_base_refines`),
  and two asides of one pair are two faces (`Spec.aside_faces_aside`).
  `three_refines` is `fork_refines`, then `stack_refines` once and
  `aside_refines` twice; `three_refines_calm`, `three_progress` and
  `three_progress_room` are its calm and no deadlock forms.
  `three_step_first` and the theorems after it: the stack's `step_first`,
  `step_second`, `next_first` and `next_second` are the layers' functions.
- `Demux.lean`: the demux of `core/src/stack/demux.rs`, several upper
  machines on one lower machine, chosen by the number each item carries.
  Its spec: an item numbered `N` goes to the machine registered under `N`
  and to no other. `Lawful` states what a set of routes does with an
  offer; `lawful_on`, `lawful_pair` and `lawful_triple` give it for every
  form of routes, so for every nesting. `step_spec`: the whole step from
  below; the first route registered under the item's number, with room for
  it, is stepped on a source holding that item alone (`endpoints::One`, a
  lawful source, `one_refines`), no other route is given it (`gift_once`),
  and an item no route claims is dropped with its number held as a notice.
  `room_for_spec`: the room question is answered by the claiming route
  alone. The rule the standard stack relies on, decided by the owner: a
  transport never refuses a datagram from IP. TCP, UDP and ICMP always have
  room for the item they claim, and each drops by its own RFC's rule what it
  cannot keep, so no transport route is full from the demux's side and one
  busy transport never holds back another.
- `ExampleSpec.lean`, `Example.lean`: `stack_refines` applied twice, to a
  stack of three layers of small machines translated from
  `core/src/stack/example.rs`. `three_layers_hold_evens` and
  `three_idle_step_rests` are about that translated stack.
- `Pool.lean`: the pools of `core/src/pool.rs` and the example engine of
  `core/src/pool/example.rs`. `Laws`: the laws of a pool over what it holds.
  `laws`: the free-list pool keeps them, over any lawful slots (`arrayLawful`:
  arrays are). `kept_handle`: a handle kept after `give` names nothing, even
  after its slot is given out again. `open_close`: over any pool with the
  laws, a connection opened on two buffers and closed hands back exactly
  those buffers.
- `RfcRefines.lean`: the form of the second proof of every part, that its
  engine spec refines its RFC spec. `Rfc` is an RFC spec read as a set of
  logs, with what each event takes and gives at the part's four sides and
  when it happened; `Rfc.ofRule` and `Rfc.ofSteps` read a rule per event and
  a relation per event over the RFC's own state. `Spec.RefinesRfc` has two
  halves. `Spec.AllowedBy`: each step is RFC events, timed at the step, that
  took exactly what it took, the log is always allowed, and every output
  given is one an event made. `Spec.RequiredBy`: made outputs are offered,
  a side refuses input only while an output is held, with room any offered
  input can be taken, with nothing held and no wake nothing is owed, and
  deadlines are met. `Spec.RefinesRfc.answers`: such an engine spec answers
  the first input it is offered with an RFC event. `Spec.nothing_fails`:
  the engine spec that does nothing refines no RFC spec, whatever its room,
  wake and spent say; `Spec.nothing_allowed`: it meets the allowed half.
  `Layer.MeetsRfc` says the same of the translated machine's own calls,
  with no engine spec in it; `Refines.meetsRfc` and `rfc_refines` join the
  two proofs, so each part's top theorem is `Layer.RefinesRfc`: the Rust
  refines the RFC spec. `Layer.RefinesRfc.reach`: every state a world brings
  it to has an RFC log the RFC allows, and what it handed over is what that
  log made.
- `rfc-form/`: `rfc/link`, `rfc/udp`, `rfc/ip` and `rfc/tcp` read as `Rfc`,
  each as it is, a package of its own (`RfcFormLink.lean` and the others).
  `Link.handsUp_refines`: a worked engine spec, the link's receive path,
  refines `Eth.HandsUp`; `Link.nothing_not_receive`: the engine spec that
  does nothing does not.
- `network-spec/`: the network's spec, a package of its own and spec only.
  `NetworkSpec.lean` is the spec; its last structure, `RequiredRefinement`,
  lists what an implementation must satisfy. `NetworkRuns.lean`: what every
  run of the model keeps, for any bytes the ports send. No packet is
  invented (`run_provenance`), packets leave only where the configured
  routes send them (`run_contained`), no packet changes a route
  (`run_routes_fixed`), taken = delivered + dropped + held (`run_counted`),
  no link holds more than its room (`run_bounded`), and every packet taken
  is held, dropped or delivered exactly once (`run_single`). So with no
  route to a gateway port, nothing is pulled at a gateway (`run_no_gateway`,
  `no_route_to_gateway`). `NetworkProgress.lean`: with fair polling and
  release, every held packet is eventually disposed (`eventually_disposed`).
  Fairness requires reaching pending deadlines and release
  times; an idle clock may stay fixed. `NetworkRefinement.gateway_fair`
  supplies a run with a packet and a clock bounded by its deadline, five.
  `NetworkRefinement.lean`: an implementation that follows the model call by
  call (`Simulation`) meets all of `RequiredRefinement`
  (`RequiredRefinement.of_simulation`). The model itself does
  (`reference_refines`), so the obligations can be met together; an
  implementation that refuses every configuration does not
  (`refusing_fails`), and one that meets them makes every run of the model
  on a small configuration (`realizes`), so no obligation holds only because
  nothing runs. `trusted_fixed` and `untrusted_cannot_move_trusted`:
  for any implementation that meets the obligations, the configuration and
  the clock are fixed by creation and the step times, whatever packets the
  hosts send.
- `network/`: the network's proofs over the translation of
  `core/src/net.rs`, `core/src/net/` and `core/src/heap.rs`, a package of its
  own, one theorem per translated function.
  The result is `NetRefines.translated_refines`: the translated network
  meets every obligation of `NetworkSpec.RequiredRefinement`, with no
  hypothesis. The same file states what follows for every execution of the
  translated network: `provenance`, `contained`, `routes_fixed`, `counted`,
  `no_gateway`, `no_gateway_routes`, `config_fixed` (the configuration the
  machine routes with, lookup trees and timelines included, is the value the
  setup calls built), `memory_bound` (every store that grows stays within
  what the configuration fixes), `held_counted` (the public `held()` is the
  number of packets in links, and taken = delivered + dropped + held),
  `trusted_fixed`, `untrusted_cannot_move_trusted` (two executions of one
  configuration hold the same configuration value whatever the hosts send,
  and the same clock when stepped at the same times) and `realizes` (the
  translated network makes every run of the model on a small configuration).
  `fair_gateway_execution` constructs an infinite actual execution that
  delivers to a configured gateway, keeps polling, and has a fair model
  while its clock stays at the deadline after the initial steps.
  The pieces: `NetHeader.lean` (`destination` reads the destination the spec
  reads), `NetSorted.lean` (the halving search and insertion),
  `NetLookup.lean` and `NetLookupBuild.lean` (the route trees answer the
  spec's `route`), `NetTimeline.lean` and `NetTimelineBuild.lean` (a pair's
  phase is the spec's condition and its next window boundary),
  `NetSetup.lean` (the setup calls build the spec's configuration, `CInv`),
  `NetHeap.lean`, `NetRanked.lean` and `NetRankedOps.lean` (the heaps).
  `NetModel.lean` defines `Inv`, what ties a machine to a model state
  between calls; every function theorem below is stated with it.
  `NetBasics.lean` (`later`, `sooner`, `count`, the heap orders,
  `schedule`), `NetFate.lean` and `NetTake.lean` (`room`, `fate`, `arrive`,
  `take`), `NetRelease.lean`, `NetMid.lean`, `NetSettle.lean` and
  `NetAdvance.lean` (`release`, `reconsider`, `settle`, `drop_marked`,
  `advance`), `NetDeliver.lean` (`deliver`, `Source::next`), `NetWake.lean`
  (`wake`), `NetCreate.lean` (`Network::new` and creation), `NetView.lean`
  (what a machine shows is the model state, `view_represents`), and
  `NetRefines.lean` (`step`, the adapter and the results).
  Spec-only files here: `NetRouteFacts.lean`, `NetTimeFacts.lean`,
  `NetReach.lean` (what every reachable model state keeps) and
  `NetAdvanceModel.lean` (the model's `advance`, pair by pair).

  **Loading a configuration.** The spec's configuration is a list of any
  length; `NetCreate.create` loads one with the translated setup calls
  (links, then routes, gateways and windows) and hands it to `Network::new`.
  It accepts configurations satisfying sufficient size bounds
  (`NetCreate.Room`: estimates for links, route trees and windows fit a
  `Vec`, and each link's room fits a `usize`). These estimates are
  conservative: a configuration outside them may still fit. The spec
  requires creation for its portable floor (`Config.Small`,
  `NetCreate.small_room`) and permits refusal beyond it. The Rust setup calls themselves
  do not refuse for room: a configuration value that exists in Rust was
  loaded. `NetCreate.new_inv` covers `Network::new` on every configuration
  the setup calls build, in any order, and every function theorem holds from
  there; the results in `NetRefines.lean` are stated for the loader's order.

  **What the proofs do not cover.**
  - The edge. The code that moves bytes between a gateway port and real
    sockets (or a guest's card) is not translated and is outside every claim
    above. It must be one function that attaches only to ports the
    configuration marks as gateways (`Config.gateways`) and to no other
    port, sends only the bytes `next` pulls at that gateway port, and hands
    real replies to `step` at that port. In a world whose configuration
    marks no gateway port, the edge attaches nowhere: that case rests
    entirely on this rule, since no theorem about the network can say more
    than that nothing is pulled at a port the edge does not read. No such
    edge is in the repository yet.
  - Memory. In Aeneas's model a `Vec` grows until it has `usize::MAX` rows;
    a real allocation can fail sooner. The memory bound says how many rows
    each store can reach, not that the machine has that much memory.
  - Other packet types. The theorems are for `Network<Vec<u8>>`, stepped
    with a list of packets and a collector of drop notes. `Network<P>` with
    another packet type, source or note sink has the same code and no
    theorem of its own. `NetRefines.bytes_cover_indexable` covers every
    byte string this platform can index, including strings above the
    spec's portable packet floor on a wider platform.
- `DomainNameProofs.lean`: the shared domain specification's label and wire
  lengths, label boundaries, octet folding and comparison obligations over
  `core/src/domain_names.rs`.
- `DomainNameSyntax.lean`: preferred labels and names, host labels and names,
  optional root dots and SNI hostname syntax over the same translation.
  `DomainNameSyntaxFacts.lean` derives the text and wire length relationship
  and label splitting facts from the spec without importing the translation.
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
- `DomainNameHost.lean`: URI hosts (registered names, bracketed IPv6 and
  IPvFuture literals), HTTP Host field values with a decimal port, and http URI
  hosts. `DomainNameHostFacts.lean` relates colon groups, the first double
  colon and the Host value's end to the spec's list definitions.
- `DomainNameConforms.lean`: certificate DNS name syntax and `conforms`, the
  translated `core::domain_names` meeting every field of
  `DomainNames.Conforms` on every input. The inputs are the translated slices,
  viewed by projecting their octets; the choices are the whole-leftmost wildcard,
  RFC 5280 preferred name syntax for certificate names, either Common Name
  fallback setting and case-only reg-name comparison.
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
