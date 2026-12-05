module

public import PrefixIntProofs.Lemmas.Reader
public import PrefixIntProofs.Lemmas.Writer
public import PrefixIntProofs.Lemmas.Qpack
public import PrefixIntProofs.Lemmas.Interface
public import PrefixIntProofs.Lemmas.Top
public import PrefixIntProofs.Lemmas.Numbered

/-! # The translated reader and writer meet RFC 7541 Section 5.1

The theorems here are about the Aeneas translation of
`protocols/prefix-int/src/prefix_int.rs` and the spec in `spec/PrefixIntProtoSpec.lean`,
used as written:

* `decode_refines`: the reader, fed any input one octet at a time from a
  fresh `Integer::with_limits`, reports what `DecoderMust` requires for
  that input under the reader's limits. `pull_refines` and `feed_any_cut`
  (proved in codec) carry this to `step` over any ordered source, however
  the input is cut: `step_refines`.
* `encode_refines`: what `PutInteger::new` followed by any sequence of
  `emit` calls writes is allowed by `EncoderMay`, and is the RFC's own
  minimal encoding. `Integer::new`'s limits meet `QpackLimits`.
* `end_spec`, `reset_spec` and `size_spec`: the rest of the interface.

Each translated function has one theorem; a caller's proof uses its
callees' theorems. Lemmas about the spec alone are in `SpecFacts.lean`,
which does not import the translation.

The proofs are Lean modules under `Refines/`, one per area: `Octets`,
`PrefixSize`, `Mask`, `Reader`, `Writer`, `Qpack` and `Interface`. A proof
is not part of its module's interface, so Lake re-checks a module only when
its own text changes or when a statement or exposed definition it imports
does. A changed proof re-checks only its own module.
-/

namespace PrefixIntRefines

#print axioms end_spec
#print axioms reset_spec
#print axioms size_spec
#print axioms decode_refines
#print axioms step_refines
#print axioms encode_refines
#print axioms emit_spec
#print axioms emit_whole
#print axioms new_qpack

end PrefixIntRefines
