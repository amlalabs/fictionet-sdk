Regenerate the whole source translations from the repository root:

```bash
cargo xtask aeneas
```

Use `cargo xtask aeneas --check` to regenerate in a temporary directory and
reject differences. `cargo xtask aeneas --help` documents the tool paths and
environment variables. Every translator takes the shared translation lock.

This library uses `base/core/verification/generated/FictionetCore.lean`.
Run `lake build core` at the root after regeneration. Before a merge, run
`CARGO_TARGET_DIR=<dir> cargo xtask verify` at the root: every check of the
workspace, this library's included.

- `Machine.lean`: what a two-way machine's spec is (`Spec`, its `Laws`, and
  its room, wake and `Progress` laws; the room question carries the item,
  `roomBelow a x`, and an outlet fits a taker, `Outlet.fits`, when it holds
  an item and the taker has room for whichever item it gives next). `Starts`
  is what a constructor owes. `Spec.over` and `Spec.ofTransitions` build a
  spec from another spec or from a protocol's transitions. Reads no
  translation.
- `Wakes.lean`: `Time::due` and `Time::earliest` are `Machine.lean`'s `Due`
  and `earliest` (`due_spec`, `earliest_spec`).
- `Kept.lean`: `Spec.kept`, a spec whose steps carry its invariant; it
  keeps `Laws` and `Progress` and has the spec's runs. `Spec.Takes.le` and
  `Spec.Takes.le_of_inv`: a measure no input and no timer work raises is not
  raised by a step of a spec built from transitions.
- `Pool.lean`: the pools of `base/core/src/pool.rs`. `Laws`: the laws of a pool over what it holds.
  `laws`: the free-list pool keeps them, over any lawful slots (`arrayLawful`:
  arrays are). `kept_handle`: a handle kept after `give` names nothing, even
  after its slot is given out again.
- `StorageLaws.lean`: the laws a top theorem may assume of the storage a
  user supplies, and the only hypotheses on it `#stack_shape` accepts
  besides `PoolProofs.Lawful`: `Machines.Storage.SliceLawful` (`AsRef` and
  `AsMut` show the same slice, and a write back is read back) and
  `Machines.Storage.RowsLawful` (a row written back is read back, the
  others unchanged).
- `RfcRefines.lean`: what it is for an engine spec to refine its RFC spec.
  `Rfc` is an RFC spec read as a set of logs, with what each event takes
  and gives at the part's four sides and when it happened; `Rfc.ofRule` and
  `Rfc.ofSteps` read a rule per event and a relation per event over the
  RFC's own state. `Spec.RefinesRfc` has two halves. `Spec.AllowedBy`: each
  step is RFC events, timed at the step, that took exactly what it took,
  the log is always allowed, and every output given is one an event made.
  `Spec.RequiredBy`: made outputs are offered, a side refuses input only
  while an output is held, with room any offered input can be taken, with
  nothing held and no wake nothing is owed, and deadlines are met.
  `Spec.RefinesRfc.answers`: such an engine spec answers the first input it
  is offered with an RFC event. `Spec.nothing_fails`: the engine spec that
  does nothing refines no RFC spec, whatever its room, wake and spent say;
  `Spec.nothing_allowed`: it meets the allowed half.
- `LayerRfc.lean`: the same form for the layers of `base/core/src/layer.rs`,
  which hold nothing between two layers and are joined by calls
  (`Calls.MeetsRfc`, over the translated traits `layer.Takes` and its
  `layer.Layer`). A layer's items are what crossed its four sides in order
  (`Calls.Ev`): from below the record the lower layer handed it (its octets
  in it), taken or, with no room, offered and left; up a record it handed
  up or the answer to a call of its API (`Calls.Told`); from above a unit
  with its request, a refusal of the record it handed up, or a call of its
  API (`Calls.Asked`); down a unit with its request or its own refusal,
  which holds the record refused. `Calls.Kept`: the log is allowed, took
  exactly the inputs, read, and made exactly the outputs handed over, in
  order (nothing is held between layers). Each call returns and is timed at
  the call; `arrive` takes its record, or leaves it only while the layer
  owes an output (`Calls.Owes`, the step form's `roomBelow`); a unit the
  layer gathers from several arrivals and holds in its own memory
  (`Arrival::Held`) goes on as `Calls.HeldThen` says: handed up (`held`),
  refused (`held_refused`) and let go (`release`), each keeping the form; its refusals
  hold the record refused (`back`); `refused` right after an `Up`, of a
  refusal that holds the record handed up (`backUp`), takes it; a call of
  the layer's API (`Calls.Api`, a translated function over the shared
  interfaces' call and answer records; `Api.none` for a layer with none)
  is taken and its answer handed up; a record the layer owes up with no
  input (`pull`: the link's address reports and parameters, a neighbour
  found unreachable) is handed up one step a call (`layer.Pulled`: `Up`,
  `Taken` on the way, `Nothing`), and a refusal of it is taken like one of
  an arrival's record; `wrap` takes the unit and writes the
  header in front of it, its output being the buffer padded with zeros to
  the least length its header asks (`Header.least`, `Calls.pad`: the join
  writes the padding on the layer's behalf), `emit` writes exactly the
  length `prepare` answered; `header` answers `Later` only while the layer has work
  (`Calls.Busy`), and `Never` with the error its SEND returns (RFC 1122
  3.4) for a unit it can never send, the SEND taken and the error handed up
  (`Asked.request`, `Told.never`); the layer above then drops that unit
  (`unsent`), the SEND handed down and the error taken from below
  (`Item.request`, `Ev.unsent`, `Took.never`); with `prepare` none, no
  wake and `pull` answering `Nothing` the log is `Finished`;
  deadlines are met. `Calls.nothing_fails`: the layer that does nothing
  meets no RFC spec; `Calls.nothing_only_drops`: with any wake it meets only
  one that lets every input be dropped (it owes nothing, so it never has
  the room exception). `Calls.MeetsRfc.reach` and `Calls.RefinesRfc.reach`:
  every state the calls a stack makes bring it to (`Calls.Reach`, API calls
  included) keeps the form.
- `LayerJoin.lean`: the joins of `base/core/src/layer.rs`, with nothing about
  any protocol and no spec between two layers. `Calls.chain_lawful`: a
  `Chain` keeps each part's invariant with the parts `Linked` (the records
  the lower handed up are what was offered to the upper, what the lower took
  from above is what the upper handed down, refusals included); its API is
  the upper layer's (`chainApi`). `chain_pull`, `pair_pull`: one step of
  what a chain or pair owes up, a record the lower layer owes going to the
  upper layer as an arrival does; the caller (net's poll) asks until
  `Nothing`, so no join loops on a layer below it. `Calls.chain_answers`: a `Chain` takes a
  refusal of what it handed up as its upper layer does, so chains nest on
  either side. `Calls.pair_lawful`: a `Pair` keeps a `Merge` of its parts
  by number (`Merge.arrivals_first`, `Merge.arrivals_second`: each upper
  layer was offered exactly the records whose number is its own); its API
  is either layer's (`pairApi`). A unit the lower layer of a chain holds
  reaches the upper layer by `held_through` (`chain_held`); a record the
  upper layer hands up from it has no layer above to go to and is let go,
  which the chain's log shows (`Ev.lost`); a unit a chain's or pair's upper
  layer holds is the chain's or pair's (`chain_heldOn`,
  `pair_heldOn_first`, `pair_heldOn_second`). `Calls.pair_answers`: a
  refusal from above
  goes to the layer it names, which handed up the record it holds
  (`pairBackUp`). Adjacent layers read the refusals they exchange by one
  relation on the shared record (the upper's `back` is the lower's
  `backUp`; a pair's is `pairBack`). An upper layer of a chain asks no least
  length beyond its own header (`Calls.PadsNothing`, a fact of that layer
  alone; `chain_padsNothing`, `pair_padsNothing`), so a chain's output is
  its lower layer's, padded as the lower layer's header asks. `chain_reach_joined`,
  `chain_pair_reach_joined`, `stack_reach_joined`
  (`Chain l₁ (Chain l₂ (Pair u₁ u₂))`) and `iface_reach_joined`
  (`Chain (Chain l₁ l₂) (Pair u₁ u₂)`, the shape `net/src/iface.rs`
  builds): from the per-layer `Calls.MeetsRfc` alone, every state reached
  has each part's log allowed by its own RFC spec and adjacent parts
  joined, refusals and the transports' API calls included (`Joined`,
  `JoinedPair`). `Calls.Lawful.oneCall`: one call at a time the invariant
  admits keeps it (`Lawful.reach` is it, call by call, `Reach.oneCall`).
- `LayerOnTime.lean`: no deadline missed when polled. `Calls.OnTimeAt r l T`:
  every event of the log is at `T` or before and the log can still be
  finished from `T`. `MeetsRfc.wait`: it holds up to the wake.
  `MeetsRfc.lawfulWithin`, `MeetsRfc.answersWithin`: in every call at a time
  `T` (the time guard of `Lawful`), a layer that meets its RFC spec grows its
  log by events timed at its clock at `T` and keeps it finishable from it
  (`Stamped`, `Within`), so the joins carry the timing part by part.
  `chain_wait`, `pair_wait`: a fact that moves up to each part's wake moves
  up to a join's, whose wake is the least of its parts'. `DrivenReach`: the
  calls of a driven run, each no earlier than the one before and no later
  than the wake asked for.
- `StackForm.lean`: the stack form, `Calls.StackMeetsRfc`, for the four-layer
  stack nested right, `Chain l₁ (Chain l₂ (Pair u₁ u₂))`: each layer meets
  its own RFC spec, every related state has its parts related to their parts
  of the stack's log (`Part`) and joined (`StackRel`), and every call of the
  stack at a time `T` keeps the relation with each part's events timed at its
  clock at `T`. `stack_meets_rfc`: the four layers' `MeetsRfc` give it.
  `StackMeetsRfc.reach`, `.joined` (the stack's frames are the bottom layer's,
  what crossed its top side is the pair's), `.on_time` and `stack_on_time`:
  on a driven run, no part misses a deadline its RFC spec sets.
- `stack-consequences/`: the consequences D1 to D12 of the stack acceptance
  test, stated over what crosses the stack's two outer sides (frames, the
  user's calls and answers, clock readings) and read by the RFC specs'
  codecs, each a `Prop` over the predicate the headline theorem will
  conclude (`D1 Meets` and the others). `NonTrivial.lean`: the stack that
  gives nothing meets the safety half of every joined spec that takes its
  inputs (`silent_allowed`) and fails each consequence, so none follows
  from the safety half (`D1_needs_required` and the others). `Frames.lean`:
  the codecs read each frame the peer sends as the scenario says.
- `rfc-form/`: `rfc/link`, `rfc/udp`, `rfc/ip` and `rfc/tcp` read as `Rfc`,
  each as it is, a package of its own (`RfcFormLink.lean` and the others).
  `RfcFormTcpHost.lean` reads `rfc/tcp` for a whole host
  (`TcpProtoSpec.HostForm.form`): every connection record's logs by the
  endpoint rules, each for its socket pair, and `rfc/tcp`'s host rules
  between them (`Lookup.Dispatch`, `ClosedOk`, `ListenOk`, `IncHostOpenOk`).
  `HostForm.record_iff_form` and `HostForm.allowed_one_record_iff`: a
  record, and a host of one record, whose events name one pair are read as
  `TcpProtoSpec.form` reads them over that pair's IP layer.
  `Link.handsUp_refines`: a worked engine spec, the link's receive path,
  refines `Eth.HandsUp`; `Link.nothing_not_receive`: the engine spec that
  does nothing does not.
- `tools/lean/acceptance/`: the RFC acceptance test (`RfcAcceptance.lean`:
  `#rfc_acceptance`, `#rfc_coverage` and `#stack_shape`), which reads only
  Lean. `CoreAcceptance.lean` here holds its examples on the translated
  `serial.modulus` against `serial-spec`. See "The RFC acceptance test"
  below.
- `Timers.lean`: one theorem per translated function of `base/core/src/timers.rs`
  and `timers_refines`: for every row count `N` and capacity `C` a `usize`
  holds, the translated `TimerTable<N, C>` meets
  `TimersSpec.RequiredRowRefinement N C` (the spec package in `timers-spec`)
  over every `usize` row, rows past `N` included, and every `u64` time.
  `TimersFacts.lean`: facts about the spec's table that read no translation.
- `Entropy.lean`: one theorem per translated function of
  `base/core/src/entropy.rs`. For the stream, every generator value whose
  instance computes a spec generator (`Computes`) is all the proofs assume
  about it, and `stream_obligations` says the translated stream meets every
  field of `EntropySpec.StreamObligations` (the spec package
  `entropy-spec`). The ChaCha20 block function is proved equal to
  `Generator.chacha20`, which the spec defines from `CryptoSpec.chachaBlock`
  (`chacha20_block_spec`), so `chacha20_stream_obligations`, the theorem for
  `Stream::new`, has no hypothesis. `EntropyFacts.lean` holds the spec-only
  lemmas it uses and reads no translation.
- `CoreProofs/Effect/`: the effect lemmas of core's functions other
  packages call (`Piece`, `Octets`, `Short::clone`, `Queue`'s `len`,
  `is_empty`, `new` and the empty `pop`, `Address`, `Prefix`), one file per
  function, each the only proof that unfolds it (`docs/proofs.md`,
  section 3). Every package reads these functions through them.
- `CoreProofs/Lemmas/Loop/`: the loop lemmas every package reads its loops
  through: `loopSearch_iff` and `loopFold_iff` (`For.lean`), the same with
  step counts (`Steps.lean`), `loopWhile_iff` (`While.lean`),
  `loopChunks_iff` for loops over `chunks_exact` (`Chunks.lean`), and the
  one admissibility proof fixpoint induction needs (`Admissible.lean`).

## The RFC acceptance test

A crate's top theorems pass the RFC acceptance test only if they state
that the translated Rust meets the RFC spec. Each crate that claims this
keeps an acceptance file in its `verification` folder, named after the
folder's library: `<Lib>Acceptance.lean` (`ProtoUdpAcceptance.lean` for
`protoUdp`). It is the one module of the library `<lib>Acceptance` in the
root `lakefile.lean`, which has the same source folder, so `lake build`
checks it with everything else, in parallel and with warnings as errors:
a refused theorem, pin or coverage fails the build like any error. An
acceptance file whose imports and source did not change comes from Lake's
cache. To check one by hand: `lake build <lib>Acceptance`.

### Writing one

1. Add the library to the root `lakefile.lean`, after the folder's proof
   library:

   ```lean
   input_file protoUdpAcceptancePins where
     path := "protocols/udp/verification/ProtoUdpAcceptance.pins"
     text := true

   @[default_target] lean_lib protoUdpAcceptance where
     srcDir := "protocols/udp/verification"
     roots := #[`ProtoUdpAcceptance]
     needs := #[libraries, protoUdpAcceptancePins]
   ```

   `libraries` writes `.lake/build/libraries.json`, which the checker reads
   to place each module in its library, before the file is checked.
   `ProtoUdpAcceptance.pins` is the file's pin manifest (item 6 below);
   start it as an empty file. Needing it as an input file checks the
   acceptance file again whenever it changes.
2. Write `<Lib>Acceptance.lean`: `import RfcAcceptance`, the modules
   holding the top theorems, then one `#rfc_acceptance` per top theorem and
   one `#rfc_coverage`:

   ```lean
   import RfcAcceptance
   import UdpHeader

   open Aeneas Aeneas.Std Result fictionet_proto_udp

   #rfc_acceptance header_rfc
     (witness := trivial)
     (mutant udp.Header.parse := fun _ => ok (.Err .Short))
     (refutes := fun claim => by ...)
     (pin := 0)

   #rfc_coverage (spec := UdpProtoSpec)
     Udp.decodeHeader => header_rfc
     Udp.headerBytes => header_rfc
     Udp.AcceptAllowed => not covered
   ```

`#rfc_acceptance t (witness := w) (mutant f := m) (refutes := r) (pin := n)` refuses
`t`, with the number and the reason of the check it fails, unless:

1. **It is about the real code.** The statement mentions a function (not a
   structure projection) of the package's own Aeneas translation:
   `<Module>` or `<Module>.Groups.*` in the package's folder, where
   `<Module>` is the name `cargo xtask aeneas` gives the crate
   (`fictionet-proto-udp` is `FictionetProtoUdp`).
2. **It is against the RFC spec and nothing else.** Every constant of the
   statement, hypotheses included, is from an RFC spec (a package under
   `rfc/`, or one an `rfc/` package requires, such as
   `rfc/prelude` or `rfc/serial`), a
   generated translation (any crate's `<Module>`, `<Module>.Groups.*` or
   `<Module>Pz`), Aeneas's library and the packages it ships, or Lean's
   core. Definitions of `base/core/verification` and of every package under it
   (the `Refines`, `RfcRefines` and `LayerRfc` forms an engine or layer
   theorem uses, and `rfc-form`'s readings of the RFC specs as `Rfc`) are
   unfolded, checked the same way, and named in the report; so are its
   inductive types and structures (`Rfc`, `Reading`, `Calls.MeetsRfc`), by
   their type and their constructors' types. Anything else is refused: a definition in
   the package's own folder, however it is named, is a restated copy of the
   rules. Write the map between translated values and the RFC spec's values
   inside the statement (a `fun`, a structure literal, a `match`), or as a
   `local notation`, which leaves no constant behind. The statement must
   mention at least one constant of an RFC spec.
3. **It is not vacuous.** `w` proves that some values meet every
   hypothesis: for `∀ (x : α) (h : P x), Q x` it proves
   `∃ (x : α), ∃ (_ : P x), True`, so `⟨x₀, proof of P x₀, trivial⟩`. Take
   `x₀` from the RFC's own examples where it has them. A statement with no
   binders takes `trivial`.
4. **It can fail.** `f` is a function of check 1 named in the statement,
   `m` a mutant of it of the same type (a decoder that always errors, or
   flips one bit of one field), and `r` proves the statement false with `m`
   in place of `f`. The goal is `¬ statement[m/f]`; `r` usually applies the
   claim to one RFC example on which `m` is wrong.
   A function with universe parameters (a generic `K : Type _` of the
   Rust) is taken at the universes the statement uses it at; the statement
   must use it at one instantiation, and `m` has its type there.
5. **It is proved honestly.** `t`, `w` and `r` rest only on `propext`,
   `Classical.choice` and `Quot.sound` (no `sorry`, `admit`, `axiom`,
   `native_decide` or `bv_decide`). That no hand-written file raises
   `maxHeartbeats` or `synthInstance.maxHeartbeats` is checked once for the
   whole tree by `cargo xtask verify`, every run, not here.

`#rfc_coverage (spec := M₁, M₂) rule => t ...` lists, for each rule of the
package's RFC spec that the codec is responsible for (decode, encode, the
round trip, rejection of what the RFC forbids), the theorem that covers it,
or `rule => not covered`. It fails unless each rule is a constant of an RFC
spec, each theorem passed `#rfc_acceptance` earlier in the file, and each
theorem's statement mentions its rule (directly or through RFC spec
definitions). Its report gives every entry and lists, as "not listed", the
proposition-valued definitions of `M₁, M₂` the listing leaves out, so a gap
is never hidden. A `not covered` rule is reported, not refused.

6. **The pin.** `n` is the hash of the theorem's section in the file's pin
   manifest, `<Lib>Acceptance.pins` beside it, and the section must be the
   current one: the statement, and every constant it depends on outside
   the generated translation, Aeneas's library and Lean's core (the RFC
   specs and core's forms), each with the module that declares it and the
   hash of its meaning. A definition counts by its type and value, an
   inductive type by its type and its constructors' types, a theorem by its
   statement only (a proof changes no meaning). If an RFC spec, a core form
   or the statement changes under an accepted theorem, the test fails and
   names each constant that changed (`changed spec Udp.decodeHeader
   (UdpProtoSpec)`), until the pin is set again with

   ```sh
   cargo xtask update-pin <theorem|library>... --reason <ruling:#N|refactor|native>
   ```

   It builds, checks that the reason fits each change since the recorded
   section (`ruling:#N`, an owner ruling in issue N, fits any change;
   `native`, a fix of the Rust, refuses a change to an RFC spec constant;
   `refactor` refuses that and a change to the statement; a pin with no
   section to compare with needs a ruling), then writes the pins and the
   manifest and commits them with what changed in the message. A section
   whose theorem the file no longer checks fails the file; `update-pin
   <library>` drops it. Write
   `(pin := 0)` the first time; any reason then sets the new pin.

On success each command prints an info message; put it under
`#guard_msgs` only where the file wants to pin it. While writing `w` and
`r`, the elaborator's message in the refusal shows the goal.

`CoreAcceptance.lean` in this folder shows one theorem that passes and one
refused for each of checks 1 to 5, one refused by a stale pin with the
constant that changed, and both outcomes of `#rfc_coverage`.

## The shape of a top theorem

`#rfc_acceptance` checks what a top theorem is made of. `#stack_shape`, in
the same file (`tools/lean/acceptance/RfcAcceptance.lean`), checks its form
(its checks B and C). A top
theorem passes both. Write it in the package's acceptance file, after the
`#rfc_acceptance` of the same theorem:

```lean
#stack_shape x_meets_rfc (starts := x_starts_default x_starts_bench)
```

It refuses the theorem, listing every check it fails, unless the statement
has this shape:

```lean
theorem x_meets_rfc {M …} (storage instances …) (cfg …) (s₀ : X …)
    (start : X.new cfg = ok (some s₀))           -- the constructor's answer
    (hM : Machines.Storage.SliceLawful refM mutM) -- storage laws, if any
    : ∃ Rel, Rel s₀ [] [] ∧
        Machines.Calls.MeetsRfc layer api spec reading bound back backUp Rel
```

Before checking, it unfolds every definition the statement uses that is
written outside an RFC spec, a translation, Aeneas's library, Lean's core
and `base/core/verification`, and substitutes every `let`. A notation is gone by
then. So a hypothesis written in a notation, a local `def` or an `abbrev`
is checked as written out, and a statement written as a definition is
checked as its body.

- **B1, the hypotheses.** The only propositions among the binders, and the
  only data whose type carries a proof about its arguments (`{s // P s}`,
  `Fin n`, a structure with such a proof field), are: one constructor
  answer, `new a₁ … aₙ = ok (some s₀)` or `= ok s₀`, with `new` a function
  of an Aeneas translation and `s₀` a binder; storage laws, an application
  of `Machines.Storage.SliceLawful`, `Machines.Storage.RowsLawful` or
  `PoolProofs.Lawful` to storage the constructor or the form's layers take;
  and liveness, an application of `Machines.Calls.Driven` (the proposal's
  form, not in core yet) that does not name `s₀`. Nothing on the start
  state, an input, a call, the configuration or any other parameter: the
  constructor refuses a configuration the theorem does not cover.
  A data type of Aeneas's library (`UScalar`, `IScalar`, `Array`, `Slice`,
  `Vec`) is a Rust type, not an assumption: its only proof is its own
  representation invariant, and the proof in a value written in a type
  (`6#usize` in `Std.Array U8 6#usize`) is that invariant. So a binder of
  such a type, or of a translated structure or enum applied to them, is
  data. A subtype, an array of a subtype, or a structure with a proof
  field of its own is still refused.
- **B2, a configuration the constructor accepts.** `(starts := …)` names
  theorems `∃ s, new c = ok (some s)` for the same `new` and a closed
  configuration `c`: the default configuration and the bench's. Each rests
  on the foundations alone.
- **B3, every configuration.** A literal given as a value to the form, to a
  translated function (the constructor included) or to an RFC spec, or
  inside the value built there, fixes the configuration and is refused. A
  literal stands only as a bound: an operand of `≤`, `<`, `≥` or `>` (or a
  sum, maximum or minimum in one), or a parameter the form uses only as one
  (`MeetsRfc`'s `bound`; the stack form's `b₁ … b₄`). Each of the
  constructor's arguments is a binder or a trait-impl dictionary: a closed
  term of a trait's type (a structure Aeneas wrote with the trait's `Self`
  as a parameter and only methods, associated constants and other
  dictionaries as fields), built from impl constants Aeneas wrote applied
  to types and such dictionaries only (`Link.new` given the dictionary of
  `impl Memory for Arrays`). Rust's monomorphisation fixes a dictionary, as
  it fixes a type argument. A configuration constant or structure, a
  number, a dictionary written in place, or an impl constant given a value
  (a size) fixes the configuration and is refused.
- **C1, the form.** The conclusion is `∃ Rel, Rel s₀ [] [] ∧ F …` with `F`
  one of the forms of `base/core/verification` listed in `StackShape.forms`
  (today `Machines.Calls.MeetsRfc` for a layer and
  `Machines.Calls.StackMeetsRfc` for the four-layer stack) and `Rel` its
  relation: no clauses written by hand, so no antecedent carries a
  hypothesis into the conclusion. Each layer is an instance of an Aeneas
  translation, the API's
  call runs a translated function, and only `Rel` names `s₀`: the RFC spec
  is a function of the configuration, never read off the code's state.
- **C2, the API.** Every `Api` of the form admits every call: `admits`
  reduces to `True`. A call the code cannot serve is answered with the
  RFC's error, which the spec allows.
- **C3, the reading.** Every `Reading` of the form is a constant of an RFC
  spec or of `base/core/verification` (`rfc-form`, `Reading.id`), never one
  written at the theorem.
- **C4, nothing ruled out.** No relation of the form (`back`, `backUp`)
  and no `up` or `down` of a reading reduces to `False`, and the API's
  calls have a type with a value (not `Api.none`'s `Empty`).

On success it prints the constructor, the storage and liveness hypotheses,
the form and the start theorems.

`base/core-examples/verification/CoreExamples/Top/DiscardExample.lean` has a theorem in this
shape: RFC 863's Discard service, translated from
`base/core-examples/src/discard.rs`, meets its spec from the state its
constructor builds on any port it accepts.
`base/core-examples/verification/CoreExamplesAcceptance.lean` shows it
passing, and one variant refused for each way to break the shape. The
refusals of today's layer theorems are in `LayerUdpAcceptance.lean` and
`LayerIpAcceptance.lean` (`layers/udp/verification`,
`layers/ip/verification`), under `#guard_msgs`.
