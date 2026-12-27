Regenerate this crate's translation from the repository root with
`cargo xtask aeneas network`, then run `lake build` in this directory.
The translation is `crates/wire/verification/generated/FictionetNetwork.lean`; it imports `FictionetCore`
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
  `no_route_to_gateway`). `NetworkProgress.lean`: with fair polling, every
  held packet is eventually disposed (`eventually_disposed`). Fairness
  requires reaching pending deadlines; an idle clock may stay fixed. `NetworkRefinement.gateway_fair`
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
  `crates/wire/src/`, a package of its own, one theorem per translated function.

  **What the network is.** A `Network` holds no allocation of its own. The
  caller hands it all its memory through the `Memory` trait: the
  configuration's rows (`Setup`: a link and a gateway flag per port, a row
  per route, the lookup nodes of each family) and the network's own rows
  (`Tables`: a lane per link, each with its own rows for the packets that
  link holds, and a row per link in each part of `firsts`, the heap of each
  link's first due time). `Size::of` is a `const fn` that names the
  configuration rows a world of so many ports and IPv4 and IPv6 routes
  needs: a row per port, a row per route, `1 + 32 × v4` IPv4 nodes and
  `1 + 128 × v6` IPv6 nodes. A packet is held in the lane of the port it
  goes to until it is due, and the lane's heap gives the earliest first.

  The result is `NetRefines.translated_refines`: the translated network
  meets every obligation of `NetworkSpec.RequiredRefinement`, with no
  hypothesis. The same file states what follows for every execution of the
  translated network: `provenance`, `delivery_origin`, `contained`,
  `routes_fixed`, `counted`, `no_gateway`, `no_gateway_routes`,
  `config_fixed` (the configuration the machine routes with, lookup trees
  included, is the value the setup calls built), `memory_bound` (the
  machine's memory is exactly what `Size::of` and the configuration's links
  name, after any execution), `held_counted` (the public `held()` is the
  number of packets in links, and taken = delivered + dropped + held),
  `held_bytes_bound`, `trusted_fixed`, `untrusted_cannot_move_trusted` (two
  executions of one configuration hold the same configuration value
  whatever the hosts send, and the same clock when stepped at the same
  times) and `realizes` (the translated network makes every run of the
  model on a small configuration). `gateway_reachable` and
  `fair_gateway_execution` construct actual executions that deliver to a
  configured gateway; the second is infinite, keeps polling, and has a fair
  model while its clock stays at the deadline after the initial steps.

  The pieces: `NetHeader.lean` (`destination` reads the destination the spec
  reads), `NetLookup.lean` and `NetLookupBuild.lean` (the route trees answer
  the spec's `route`), `NetSetup.lean` (the setup calls build the spec's
  configuration, `CInv`), `NetHeap.lean`, `NetRanked.lean` and
  `NetRankedOps.lean` (the heaps). `NetModel.lean` defines `Inv`, what ties
  a machine to a model state between calls; every function theorem below
  is stated with it. `NetBasics.lean` (`later`, `at`, `count`, the heap
  order, `first_due`, `schedule`), `NetFate.lean` and `NetTake.lean`
  (`fate`, `arrive`, `take`), `NetDeliver.lean` (`deliver`,
  `Source::next`), `NetWake.lean` (`wake`), `NetCreate.lean` (`Network::new`,
  `Size::of` and creation), `NetView.lean` (what a machine shows is the
  model state, `view_represents`), and `NetRefines.lean` (`step`, the
  adapter and the results). Spec-only files here: `NetRouteFacts.lean` and
  `NetReach.lean` (what every reachable model state keeps).

  **Loading a configuration.** `NetCreate.create` loads the spec's
  configuration the way a world does: it asks the translated `Size::of` for
  the memory the configuration needs, builds the configuration over it with
  the translated setup calls (links, then routes and gateways) and hands
  it, with the network's own memory, to `Network::new`. Over any memory at
  least as large as the configuration needs, the setup calls and
  `Network::new` never refuse (`NetCreate.buildOver_spec`,
  `NetCreate.new_spec`). Over exactly that memory the machine stands for
  the spec's initial state (`NetCreate.new_inv`, `NetCreate.created`). The
  loader needs the configuration's sizes to fit a machine word
  (`NetCreate.Room`); the spec's portable floor (`Config.Small`: fewer than
  2^16 links and 2^16 routes, each link holding fewer than 2^32 packets)
  does (`NetCreate.small_room`), and every valid configuration within it is
  created (`NetCreate.creates`). `NetRefines.new_represents` covers
  `Network::new` on every configuration the setup calls build, in any
  order; the results in `NetRefines.lean` are stated for the loader's
  order.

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
  - Other memory and packet types. The theorems are for the network over
    memory given as slices (`NetSetup.mem`), with packets as byte slices,
    stepped with a list of packets and a collector of drop notes. A
    `Network` over another `Memory`, source or note sink has the same code
    and no theorem of its own. `NetRefines.bytes_cover_indexable` covers
    every byte string this platform can index, including strings above the
    spec's portable packet floor on a wider platform.
