# HTTP connection specification and proofs

The engine is `engines/src/http1.rs`. It implements `SM<Input<B>>` for
transport bytes and clean end, `SM<Command<B>>` for complete outgoing heads,
wire body pieces and clean end, `Source<Event<B, HEAD>>` for the handler, and
`Source<Wire<B>>` for the transport. Every byte owner is generic. Headers use
fixed storage; body and tunnel outputs retain their input buffers. A world
owns one engine per connection and determines when it steps.

Public Rust names are `http1`, `Http1`, `Input`, `Command`, `Event`, `Wire`,
`Error`, and the constructors `Http1::server` and `Http1::client`. Variants
and fields are documented in the Rust source. There are no new protocol or
core names, dependencies, scripts or compatibility paths.

The policy serializes exchanges, rejects ambiguous framing, validates an
outgoing head before exposing it, and does not take further input while its
corresponding output slot is occupied. Incoming trailers are validated and
discarded. CONNECT switches to a byte tunnel; other upgrades are refused.

## Specification

`Spec.lean` states the semantic message machine from
[RFC 9112](https://www.rfc-editor.org/rfc/rfc9112.html), sections 2, 5, 6, 7,
8 and 9, and the CONNECT handoff from
[RFC 9110 section 9.3.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.6).
The specification starts after octet syntax validation; transfer encoding
inputs describe the combined field value. A full byte refinement therefore
also requires the parser's syntax and field-normalization theorem.

States are start line, fields, fixed body with remaining count, chunk size,
chunk data with remaining count, chunk CR, chunk LF, trailers, close body,
message done, tunnel, closed and failed. Heads select framing; fixed bodies
consume their count; chunked bodies pass through size, data and CRLF states
until the zero chunk and trailers; close bodies require clean EOF. Ambiguous
heads have no accepted framing. The connection machine separately specifies
head to body, body to done, completed CONNECT to tunnel, and close. The
exchange relation retains the request across informational responses and
associates the final response with that request. The implementation's resets,
reuse and close policy still require a complete refinement proof.

## Proved

* Every translated lifecycle decision returns normally, including refusal.
* A translated lifecycle transition is accepted exactly when its connection
  specification permits it.
* The translated failure function closes both directions, releases held
  input and unsent output, and exposes the error and transport close.
* The message specification refuses a head containing both framing fields.
* The semantic message specification is deterministic. Two executions agree
  at every common semantic input prefix, including message boundaries.

The axiom audit prints only Lean's standard logical axioms for transition
refinement and semantic determinism. The failure theorem also mentions the
opaque imported types `Piece` and `Message`; it assumes no behavioral law
about either. There are no handwritten axioms or proof holes.

## Not proved

* The full engine byte driver refines the RFC message and exchange machines.
* Two engine instances agree on every boundary for all input bytes and all
  segmentations. The tests compare instances at every cut of the exercised
  length and chunked request streams. The private control demonstrates the
  competing boundaries from content length precedence and chunk precedence.
* Parser syntax, field normalization, buffer ownership, and byte preservation
  through the complete engine have not been connected to this specification.
* No external HTTP implementation was used; the plan row names none.
* No throughput or allocation counter benchmark has been established.

`FullRefinement` and `ByteBoundaryAgreement` retain the remaining statements.
They are predicates awaiting instantiation with a translated complete byte
driver and boundary observer; they are not proved engine theorems.

## Extraction and build

The complete extraction was attempted with Charon's `crate::http1` root.
Aeneas stopped in `llbc/RegionsHierarchy.ml` with `Unimplemented`, referring
to `core/src/piece.rs` at `Piece::is_empty`. The core dependency was not
modified. `HttpEngine.lean` is the successful smaller extraction rooted at
`crate::http1::transition` and `crate::http1::_::fail`. It translates those
Rust bodies, the engine record and their reachable types, rather than the
transport or command drivers.

The extraction used Charon at
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon`
and Aeneas at `/home/souvik/tools/aeneas/bin/aeneas`, with preset `aeneas`,
crate name `http_engine`, edition `2024`, and the engine library as input.
`core::option` was included and formatting and equality derives excluded.
Dependencies were built with `nightly-2026-09-17` and Charon's printed sysroot,
using the required systemd cargo scope and engine target directory.

Build the specification, translation and proofs with `lake build` here.
Run `cargo test -p fictionet-engines` from the workspace through the required
systemd scope and with the required target directory.
