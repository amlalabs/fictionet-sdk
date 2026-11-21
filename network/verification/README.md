Regenerate this crate's translation from the repository root with
`cargo xtask aeneas network`, then run `lake build` in this directory.
The translation is `network/verification/FictionetNetwork.lean`; it imports `FictionetCore`
for the core items it names.

- `spec/`: the network's spec, a package of its own and spec only.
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
- This package: the network's proofs over the translation of
  `network/src/lib.rs`, `network/src/` and `network/src/heap.rs`, a package of its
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
