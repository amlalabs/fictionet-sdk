# SSH server

The server retains its Curve25519, SHA-256, Ed25519 and AES-128-GCM suite,
transport phases, rekeying, password authentication and session channels.
It accepts commands without callbacks, allocation or scheduling.

The transport pulls and produces bytes. Its implementations are:

```rust
impl<K, S, H, A, R, const N: usize> SM<u8> for Server<K, S, H, A, R, N>
impl<B, K, S, H, A, R, const N: usize> SM<Command<B>> for Server<K, S, H, A, R, N>
impl<K, S, H, A, R, const N: usize> Source<u8> for Server<K, S, H, A, R, N>
impl<K, S, H, A, R, const N: usize> Source<Result<Event, Error>> for Server<K, S, H, A, R, N>
```

The implementations retain the crypto trait bounds. Command buffers require
`AsRef<[u8]>`. The server no longer owns an input buffer of the caller's
type. A byte source retains bytes that the transport has not pulled.

`N` bounds channels and decision slots. Decisions share a fixed 35016 byte
payload buffer. Each decision has a fresh uint64 name and a deadline.
`new` takes a positive timeout in the world's Time units. Both step
implementations expire decisions and return the next deadline when idle.
An authentication timeout closes the transport with `Error::Timeout`.
A request timeout closes its channel and cancels that channel's decisions.
Exhausting decision storage closes the requesting channel, or the transport
for authentication. A decision can be answered once, after its event was
pulled. Wrong kinds, duplicate answers, expired names and dead names do
nothing. Replies on a channel follow request order; another channel's
unanswered request does not hold them up.

Every channel has 4096 bytes of send storage and 4096 bytes of receive
storage. Its advertised receive window is capped by that storage.
`Writable` grants additive write credit limited by both the peer window and
free send storage. Accepting a write reserves peer window space. Emission
splits it at the peer's packet limit. Window increases account for bytes
already reserved but not emitted. A write beyond credit closes that channel.
`Read` adds application receive credit, saturating at usize's maximum.
Pulling `Data` consumes that credit; only delivered bytes become an SSH
window adjustment. Ordinary and extended data retain their order and kind,
including across partial reads. These windows follow
[RFC 4254 section 5.2](https://www.rfc-editor.org/rfc/rfc4254.html#section-5.2).
Channel names increase independently of table slots; uint32 exhaustion
refuses an open rather than reusing a name. A terminal event releases the
slot. EOF and close follow previously accepted data.

Output is made from transport state, channel flags, byte buffers and
decision slots when pulled. There is no output queue. Only the packet
currently being serialized occupies the transmit array. Event spans are
valid until the next mutating call; `bytes` borrows their storage.

Public additions are `Error::Timeout`, `Event::Writable { channel, more }`,
`Command::Read { channel, more }`, and the `pending` fields of password and
request events. The tuple commands `Authenticate(bool)` and
`RequestResult(bool)` are replaced by named fields `pending` and `accepted`.
`Command::Release` and `Server::send_capacity` are removed. `Server` loses
its buffer type parameter; `new` gains `timeout`. `SM<Piece<B>>` is replaced
by `SM<u8>`. No public type or trait name is added.

# Proofs

`SshEngine.lean` is generated from `engines/src/ssh/state.rs`.
All previous theorems remain, with the channel preservation proof checked
against the updated model. The translated functions prove phase refinement,
phase totality, closed phase finality, authentication and connection guards,
total checked window arithmetic, exact sums, overflow rejection, and packet
limits. The translated name generator is total, advances strictly, and
refuses overflow. The translated grant is total, succeeds under the credit
invariant, and fills exactly the smaller of window and free storage.

Specification theorems prove preservation of channel window and credit
bounds, delivery only within read credit, one answer per question, no
effect from late or dead-name answers, bounded table length through answers
and timeouts, fresh channel names on open, and the wrapping control.
The proof files contain no added axioms or admitted proofs.

The following remain unproved:

- Full server refinement, including table traversal and payload compaction.
- Wire parser and emitter correspondence with the specification.
- Cryptographic transcript, key and rekey correctness.
- Whole-server buffer invariants and panic freedom.
- Interoperability with a complete external SSH implementation.
- Throughput or latency bounds.

# Translation

From the repository root:

```sh
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G \
  /home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon rustc \
  --preset=aeneas --error-on-warnings \
  --start-from crate::transition --start-from crate::increase --start-from crate::decrease \
  --start-from crate::grant --start-from crate::name \
  --dest-file verification/aeneas/engines/ssh/.lake/ssh_engine.llbc -- \
  --crate-name ssh_engine --crate-type lib --edition=2024 engines/src/ssh/state.rs \
  --out-dir verification/aeneas/engines/ssh/.lake
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G \
  /home/souvik/tools/aeneas/bin/aeneas -backend lean -impl-namespace \
  -no-progress-bar -warnings-as-errors -abort-on-error \
  -dest verification/aeneas/engines/ssh verification/aeneas/engines/ssh/.lake/ssh_engine.llbc
```

Run `lake build` in this directory. The extraction targets the phase,
arithmetic, grant and name functions, not the full server.
