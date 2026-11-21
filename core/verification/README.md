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
- `Pool.lean`: the pools of `core/src/pool.rs`. `Laws`: the laws of a pool over what it holds.
  `laws`: the free-list pool keeps them, over any lawful slots (`arrayLawful`:
  arrays are). `kept_handle`: a handle kept after `give` names nothing, even
  after its slot is given out again.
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