# Core's proofs

What every other proof in the repository builds on.

- `Machine.lean`, `LayerRfc/`, `StackForm/`: what it means that a state
  machine, a layer, or a stack of layers follows an RFC.
- `StorageLaws.lean`: what a theorem may assume of the memory it is given.
- `CoreProofs/`: proofs about core's own functions.
- `entropy-spec/`, `admission-spec/`, `rtt-spec/`: the rules those are proved
  against.
- `generated/`: the Rust as Lean. Do not edit it; run
  `cargo xtask aeneas core`.

Each file starts with what it states. `lake build core`, from the root of the
repository, checks them.

## The RFC acceptance test

A crate's top theorems pass the RFC acceptance test only if they state
that the translated Rust meets the RFC spec. Each crate that claims this
keeps an acceptance file in the `acceptance` folder of its `verification`
folder, named after the crate's proof library: `<Lib>Acceptance.lean`
(`ProtoUdpAcceptance.lean` for `protoUdp`). It is the one module of the
library `<lib>Acceptance` in the root `lakefile.lean`, whose source folder
that is, so `lake build`
checks it with everything else, in parallel and with warnings as errors:
a refused theorem, pin or coverage fails the build like any error. An
acceptance file whose imports and source did not change comes from Lake's
cache. To check one by hand: `lake build <lib>Acceptance`.

### Writing one

1. Add the library to the root `lakefile.lean`, after the folder's proof
   library:

   ```lean
   input_file protoUdpAcceptancePins where
     path := "crates/protocols/udp/verification/acceptance/ProtoUdpAcceptance.pins"
     text := true

   @[default_target] lean_lib protoUdpAcceptance where
     srcDir := "crates/protocols/udp/verification"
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
   core. Definitions of `crates/base/core/verification` and of every package under it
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
5. **Its proof is whole.** `t`, `w` and `r` rest only on `propext`,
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
   section (`ruling:#N`, a decision recorded in issue N, fits any change;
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
and `crates/base/core/verification`, and substitutes every `let`. A notation is gone by
then. So a hypothesis written in a notation, a local `def` or an `abbrev`
is checked as written out, and a statement written as a definition is
checked as its body.

- **B1, the hypotheses.** The only propositions among the binders, and the
  only data whose type carries a proof about its arguments (`{s // P s}`,
  `Fin n`, a structure with such a proof field), are: one constructor
  answer, `new a₁ … aₙ = ok (some s₀)` or `= ok s₀`, with `new` a function
  of an Aeneas translation and `s₀` a binder; storage laws, an application
  of `Machines.Storage.SliceLawful`, `Machines.Storage.RowsLawful`,
  `Machines.Storage.GrowsLawful` or `PoolProofs.Lawful`, each argument a
  binder that the constructor or the form's layers take or a field of one,
  and `GrowsLawful` on `StackShape.growingFields` only;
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
  one of the forms of `crates/base/core/verification` listed in `StackShape.forms`
  (today `Machines.Calls.MeetsRfc` for a layer and
  `Machines.Calls.StackMeetsRfc` for the four-layer stack) and `Rel` its
  relation: no clauses written by hand, so no antecedent carries a
  hypothesis into the conclusion. Before `F` may stand one of
  `StackShape.clauseForms`, `C m s₀ Rel`, on storage `m` that a layer takes,
  the same `s₀` and the same `Rel`; it says more of the form's relation. Each
  layer is an instance of an Aeneas translation, the API's call runs a
  translated function, and of the form's arguments only `Rel` names `s₀`: the
  RFC spec is a function of the configuration, never read off the code's
  state.
- **C2, the API.** Every `Api` of the form admits every call: `admits`
  reduces to `True`. A call the code cannot serve is answered with the
  RFC's error, which the spec allows.
- **C3, the reading.** Every `Reading` of the form is a constant of an RFC
  spec or of `crates/base/core/verification` (`rfc-form`, `Reading.id`), never one
  written at the theorem.
- **C4, nothing ruled out.** No relation of the form (`back`, `backUp`)
  and no `up` or `down` of a reading reduces to `False`, and the API's
  calls have a type with a value (not `Api.none`'s `Empty`).

On success it prints the constructor, the storage and liveness hypotheses,
the form and the start theorems.

`crates/base/core-examples/verification/proofs/CoreExamples/Top/DiscardExample.lean` has a theorem in this
shape: RFC 863's Discard service, translated from
`crates/base/core-examples/src/discard.rs`, meets its spec from the state its
constructor builds on any port it accepts.
`crates/base/core-examples/verification/acceptance/CoreExamplesAcceptance.lean` shows it
passing, and one variant refused for each way to break the shape. The
refusals of the layer theorems are in `LayerUdpAcceptance.lean` and
`LayerIpAcceptance.lean` (`crates/layers/udp/verification`,
`crates/layers/ip/verification`), under `#guard_msgs`.
