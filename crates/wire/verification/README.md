# The simulated network's proofs

`NetRefines.translated_refines` says that the network does what its rules in
`spec/NetworkSpec.lean` ask, with nothing assumed. From that follow, for every run
and whatever the hosts send:

- no packet is invented, and each one taken is delivered, dropped or held, once;
- packets leave only where the routes send them, and no packet changes a route;
- with no route to a gateway port, nothing comes out at one;
- no link holds more than its room, and looking up the routes takes the nodes
  that `Size::of` says;
- what a network was made with stays: its links' delays, rooms and gateway
  marks, and its routes.

`NetworkProgress.lean` adds that every packet leaves in the end, if the network
is polled at its deadlines.

**Not covered.** Code that joins a gateway port to a real network, which is the
program's. And memory or packets of other types than slices of bytes: the code
is the same, but the theorems are not stated for them.

`lake build wire wireSpec`, from the root of the repository, checks them.
