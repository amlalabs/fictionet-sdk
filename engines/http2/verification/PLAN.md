# HTTP framing specification additions

- Done: rename the HTTP framing, header compression, Huffman, prefix integer and endpoint spec libraries and update their importers.
- Done: map in-scope RFC requirements and delegated duties; add RFC examples, rejected inputs and relational traces without changing predicates.
- Done: build all touched Lake packages and their dependents, run the verification merge bar and review twice.
- Complete: commit, synchronize with current main and rebuild for fast-forward integration.

The four translations match and all seventeen Rust tests pass. Formatting,
benchmark compilation and documentation pass. Strict Clippy reports two
preexisting manual map lints in the shared timer implementation, outside this
unit's edit scope. All five spec packages build together, including the
expanded relational compression checks, actual protocol runs and endpoint
examples. No specification obligations remain to implement in this unit.
The external unit report records the final fast-forward result and commits.

This is an additive unit. Existing behavior and predicates must remain unchanged.
