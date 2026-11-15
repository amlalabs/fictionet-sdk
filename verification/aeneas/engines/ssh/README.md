# SSH server

The server uses RFC 4253 for transport ordering, RFC 4252 for user
authentication, and RFC 4254 for channels. Its supported suite uses the
Curve25519 exchange from RFC 8731, Ed25519 signatures from RFC 8709, and
AES-128-GCM packet protection with the OpenSSH algorithm name. The GCM
packet construction follows RFC 5647. Compression is `none`; the server
advertises password authentication and accepts only session channels.
The application decides whether to accept credentials and session requests.

The server implements `SM<Piece<B>>`, `SM<Command<B>>`, `Source<u8>` and
`Source<Result<Event, Error>>`. It owns a bounded channel table and fixed
receive and transmit arrays. It retains input in `Piece<B>`. An application
must answer an event before its payload storage can be reused. Outbound
data must fit `send_capacity`; invalid commands close the transport with an
error. There is no allocation, I/O or scheduling inside the engine. There
are no engine deadlines; transport lifetime policy belongs to the world.

Public engine names are `Server`, `State`, `Error`, `Event` and `Command`.
The public server methods are `new`, `state`, `send_capacity` and `bytes`.
The parser additions are `ssh::authentication::{Request, Password, Failure,
Message}` and `ssh::exchange::{Init, Reply, Message}`, with their `Layout`
associated parser and emitter types. No dependency was added.

## Specification

`Spec.lean` defines version, algorithms, exchange, new keys, service,
authentication, connection and closed phases. Version precedes algorithm
negotiation, which precedes the exchange and new keys. Only then may the
user-authentication service start. A positive application decision on a
pending password request establishes the connection phase. Rekeying saves
and resumes the service, authentication or connection phase. Ignore and
disconnect messages have the transport-wide behavior in RFC 4253.

The connection specification includes channel creation, window increases,
ordinary and extended data, consumption credit, outgoing data, EOF in each
direction, close, and the restriction to one successful shell, exec or
subsystem request per channel. Windows are natural numbers bounded by the
largest uint32. Sending and receiving require both window credit and the
corresponding packet limit. A close removes the channel from the table.

`FullRefinement` states the remaining simulation obligation: every
implementation transition must have a specification transition that
preserves the representation relation. It has not been instantiated with
the full server translation. The specification abstracts wire bytes and
cryptographic operations; their validation and output correspondence are
also remaining obligations.

## Proved theorems

`SshEngine.lean` is the unchanged Aeneas output for
`engines/src/ssh/state.rs`. The following theorems in `Proofs.lean` have
completed proofs, without additional axioms or admitted proofs:

- Every accepted transition of the translated phase function is permitted
  by the RFC phase specification.
- The translated phase function returns a result for every state and input.
- The closed phase has no accepted transition.
- A connection message is accepted only in the connection phase.
- A successful authentication decision is accepted only in authentication.
- Both translated window functions return a result for every uint32 input.
- Every accepted increase is the mathematical sum, without wrapping.
- Every increase above the uint32 bound is rejected.
- Every accepted decrease conserves credit and respects the packet limit.
- Every channel transition in the specification preserves bounded windows.
- Wrapping at the uint32 boundary violates mathematical credit conservation.

The channel preservation theorem is about the specification. The full
server's channel-table operations have not been proved to refine it.

## Translation

From the repository root, with `CARGO_TARGET_DIR` set to the target directory
requested for this work, the successful extraction commands are:

```sh
/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon rustc \
  --preset=aeneas --error-on-warnings \
  --start-from crate::transition --start-from crate::increase --start-from crate::decrease \
  --dest-file verification/aeneas/engines/ssh/.lake/ssh_engine.llbc -- \
  --crate-name ssh_engine --crate-type lib --edition=2024 engines/src/ssh/state.rs
/home/souvik/tools/aeneas/bin/aeneas -backend lean -impl-namespace \
  -no-progress-bar -warnings-as-errors -abort-on-error \
  -dest verification/aeneas/engines/ssh verification/aeneas/engines/ssh/.lake/ssh_engine.llbc
```

Run `lake build` in this directory to check the specification and proofs.

Charon also extracted the full engine, using dependencies built with its
nightly toolchain and full MIR. Aeneas rejected that extraction while
translating function signatures:

```text
Unimplemented
Source: '/rustc/library/core/src/convert/mod.rs', lines 455:4-455:23
Compiler source: symbolic/SymbolicToPureTypes.ml, line 421
```

No replacement for this unsupported dependency signature was introduced.
Full server refinement, wire emission and parsing correspondence,
cryptographic transcript and key correctness, buffer and channel-table
invariants, rekey correctness, and whole-server panic freedom remain
unproved. The engine tests exercise negotiation, input cuts, encrypted
authentication and channel data, tag rejection, unknown messages, credit
conservation and the wrapping control. They do not establish those remaining
theorems or interoperability with a complete external SSH server or client.
