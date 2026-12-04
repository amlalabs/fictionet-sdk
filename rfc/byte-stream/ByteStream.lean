module

public import ByteStream.ReceiveBuffer
public import ByteStream.Credit
public import ByteStream.Held
public import ByteStream.Examples
public import ByteStream.ServiceProgress
public import ByteStream.Runs
public import ByteStream.Ownership
public import ByteStream.Transfer
public import ByteStream.Slicing
public import ByteStream.Many

@[expose] public section

/-!
# Byte streams: reassembly and flow-control windows

Two parts that several protocols share. The **buffer** puts bytes that
arrive out of order back in stream order: TCP (RFC 9293 section 3.10.7.4),
QUIC streams and CRYPTO data (RFC 9000 sections 2.2 and 7.5, RFC 9001
section 4.1.3), MPTCP at the data level (RFC 8684 section 3.3.4), and TLS
handshake fragments (RFC 8446 section 5.1, where they arrive in order). The
**credit window** counts what a sender may still send: QUIC (RFC 9000
section 4.1), HTTP/2 (RFC 9113 section 6.9), TCP and MPTCP (RFC 9293 section
3.8.6, RFC 8684 section 3.3.5), and SSH channels (RFC 4254 section 5.2).
The **service** (`ByteStream.Service`) is the duplex byte stream a provider
such as TCP or TLS over TCP offers the protocol above it, HTTP/1 first: its
owned commands and events, storage accounting, closing and progress laws,
with `Service.Obligations` for an implementation. **Many streams**
(`ByteStream.Many`) is what crosses between a provider of many streams, TCP's
connections or QUIC's streams, and the layer above it: open and listen with
the stream's buffers, each stream's service commands and events, and the
buffers handed back when a stream closes. It is types only.

## Rules

Every MUST and MUST NOT of those sections that is about holding,
reordering or counting bytes, with the SHOULDs the protocols here keep, and
the definition that states it.

| RFC and section | Rule | Stated by |
| --- | --- | --- |
| RFC 9293 3.4 | a segment occupies SEG.SEQ to SEG.SEQ+SEG.LEN-1 | `OffsetData`, `OffsetData.stop`, `OffsetData.get` |
| RFC 9293 3.10.7.4 | segments are processed in SEG.SEQ order | `ReceiveBuffer.take`, `ReceiveBuffer.take_stream` |
| RFC 9293 3.10.7.4 | of a segment that straddles old and new data, only the new part is processed | `ReceiveBuffer.store`, `ReceiveBuffer.get_store` |
| RFC 9293 3.10.7.4 | portions outside the window are trimmed | `OffsetData.trim`, `OffsetData.get_trim`, `ReceiveBuffer.OnOverflow.trim` |
| RFC 9293 3.10.7.4 (SHLD-31) | segments above a gap are held for later processing | `ReceiveBuffer.store`, `ReceiveBuffer.get_store_isSome` |
| RFC 9293 3.10.7.4, seventh step | RCV.NXT advances over the data accepted | `ReceiveBuffer.frontier`, `ReceiveBuffer.frontier_store_of_start`, `ReceiveBuffer.get_frontier` |
| RFC 9293 3.10.7.4, seventh step; 3.8.6 (SHLD-14) | RCV.NXT + RCV.WND is not reduced | `ReceiveBuffer.window`, `ReceiveBuffer.frontier_add_window`, `ReceiveBuffer.rightEdge_take`, `ReceiveBuffer.rightEdge_store` |
| RFC 9293 3.8.6 (MUST-34) | the sender is robust against window shrinking; the usable window may be negative | `Credit.setLimit`, `Credit.available` |
| RFC 9293 3.8.6 (SHLD-15) | with a negative usable window the sender sends no new data | `Credit.usable`, `Credit.usable_eq_zero`, `Credit.not_allows_of_neg` |
| RFC 9000 2.2 | MUST be able to deliver stream data as an ordered byte stream | `ReceiveBuffer.take`, `ReceiveBuffer.take_stream` |
| RFC 9000 2.2 | data received out of order is buffered up to the advertised flow-control limit | `ReceiveBuffer.store`, `ReceiveBuffer.insert_fits`, `Credit.fits_of_limit` |
| RFC 9000 2.2 | data already received can be discarded | `ReceiveBuffer.store`, `ReceiveBuffer.OnConflict.keepFirst` |
| RFC 9000 2.2 | data at an offset MUST NOT change; the receiver MAY treat a change as PROTOCOL_VIOLATION | `OffsetData.Agrees`, `ReceiveBuffer.Conflicts`, `ReceiveBuffer.OnConflict.refuse`, `ReceiveBuffer.Refusal.conflict` |
| RFC 9000 2.2 | MAY deliver data out of order | `ReceiveBuffer.get` |
| RFC 9000 2.2 | MUST NOT send data on any stream without ensuring it is within the peer's flow-control limits | `Credit.Allows`, `Credit.Obligations.allows` |
| RFC 9000 4.1; RFC 9113 5.2.1 | senders MUST NOT send data in excess of either limit | `Credit.Allows`, `Credit.charge_allows` |
| RFC 9000 19.10 | a stream counts the largest offset received on it | `Credit.chargeTo`, `Credit.chargeTo_of_le` |
| RFC 9000 4.1, 19.9 | the connection keeps the sum of bytes received on all streams: the sum of each stream's largest offset | `Credit.chargeStream`, `Credit.chargeStream_sum`, `Credit.chargeStream_of_le` |
| RFC 9000 4.1 | MUST close with FLOW_CONTROL_ERROR if the sender violates a limit | `Credit.Violated`, `Credit.violated_chargeTo` |
| RFC 9000 4.1 | MUST ignore MAX_STREAM_DATA or MAX_DATA that do not increase a limit; a smaller limit has no effect | `Credit.raise`, `Credit.raise_of_le` |
| RFC 9000 4.5 | MUST use the final size to account for all bytes sent on the stream in the connection flow controller | `Credit.chargeStream`, `Credit.chargeStream_final` |
| RFC 9000 7.5 | MUST support buffering at least 4096 bytes of out-of-order CRYPTO data; how they are measured is a choice, below | `ReceiveBuffer.cryptoMinimum`, `ReceiveBuffer.CryptoReading`, `ReceiveBuffer.CryptoReading.Requires`, `ReceiveBuffer.MeetsCrypto`, `ReceiveBuffer.CryptoObligations`, `ReceiveBuffer.CryptoObligations.insert_not_overflow`, `ReceiveBuffer.meetsCrypto_span`, `ReceiveBuffer.not_meetsCrypto_count` |
| RFC 9000 7.5 | a buffer not expanded during the handshake: MUST close with CRYPTO_BUFFER_EXCEEDED; after the handshake MAY close or discard this and all future CRYPTO frames | `ReceiveBuffer.Refusal.overflow` reports inability; QUIC connection spec owns closure and sticky discard (`Machine.cryptoDiscarding`, `FrameStep.cryptoDiscard`), see Not here |
| RFC 9000 7.5 | packets containing discarded CRYPTO frames MUST be acknowledged | QUIC connection spec owns packet acknowledgment, see Not here |
| RFC 9001 4.1.3 | the offset finds the place in the data; new data is delivered to TLS in order | `ReceiveBuffer.store`, `ReceiveBuffer.take` |
| RFC 9113 6.9 | the receiver MUST account for every flow-controlled frame against the connection window, even one in error | `Credit.charge` |
| RFC 9113 6.9.1 | the sender MUST NOT send a frame longer than either window; an empty DATA frame with END_STREAM MAY be sent with no space available | `Credit.MaySend`, `Credit.allows_of_maySend`, `Credit.maySend_iff_of_not_awaitsPositive`, `Credit.EmptyEndStream.allowed` |
| RFC 9113 6.9.1, 7 | a receiver may treat a frame longer than the space available as FLOW_CONTROL_ERROR, never the empty DATA frame with END_STREAM, and never a frame the sender may send | `Credit.ExceededBy`, `Credit.exceededBy_iff`, `Credit.not_exceededBy_of_maySend`, `Credit.violated_charge` |
| RFC 9113 6.9.1 | after sending, both windows drop by the frame's length | `Credit.charge`, `Credit.available_charge` |
| RFC 9113 6.9.1 | a WINDOW_UPDATE adds its increment | `Credit.grant`, `Credit.available_grant` |
| RFC 9113 6.9.1 | MUST NOT allow a window past 2^31-1; MUST terminate the stream or connection on an update that passes it | `Credit.grant`, `Credit.grant_eq_some` |
| RFC 9113 6.9.2 | MUST adjust every maintained stream window by new minus old | `Credit.shift`, `Credit.available_shift` |
| RFC 9113 6.9.2 | MUST track a negative window and MUST NOT send new flow-controlled frames until WINDOW_UPDATE leaves it positive; SETTINGS alone does not release it; the empty END_STREAM frame against 6.9.1 is a recorded choice, below | `Credit.available`, `Credit.awaitsPositive`, `Credit.awaitsPositive_of_neg`, `Credit.not_awaitsPositive_of_pos`, `Credit.awaitsPositive_without_update`, `Credit.awaitsPositive_of_zero`, `Credit.MaySend`, `Credit.maySend_iff_of_awaitsPositive`, `Credit.not_maySend_blocked_of_awaitsPositive`, `Credit.EmptyEndStream` |
| RFC 9113 6.9.2 | MUST treat a change that takes a window past the maximum as a connection error | `Credit.shift`, `Credit.shift_eq_some` |
| RFC 8684 3.3.4 | MUST NOT shrink the right edge (DATA_ACK + receive window) | `ReceiveBuffer.rightEdge_take`, `Credit.le_raise` |
| RFC 8684 3.3.4 | in-window data goes in the connection-level in-order or out-of-order queue | `ReceiveBuffer.store`, `OffsetData.trim` |
| RFC 8684 3.3.5 | the sender updates its window only when the right edge increases | `Credit.raise` |
| RFC 8684 3.3.5 | the sender sends data sequence numbers within DATA_ACK and DATA_ACK + receive window | `Credit.Allows` |
| RFC 8684 3.3.5 | send buffer MUST be at least as large as receive buffer | MPTCP spec owns `SendBufferSizeOk` and `ValidConfig`, see Not here |
| RFC 8684 3.3.2, 3.3.6 | MUST retain sent data until acknowledged at the connection and every subflow used | MPTCP spec owns `MayFree`, `canFree`, `release` and the failed-subflow exception, see Not here |
| RFC 8684 3.3.6 | the receiver ignores retransmissions | `ReceiveBuffer.store` |
| RFC 8446 5.1 | handshake fragments are joined in order | `ReceiveBuffer.frontier_store_of_start`, `ReceiveBuffer.take_stream` |
| RFC 4254 5.2 | the window MUST NOT be increased above 2^32-1 | `Credit.grant` |
| RFC 4254 5.2 | MUST correctly handle window sizes of up to 2^32-1 bytes | `Credit.Obligations.bound_large` |
| RFC 9000 2.2; RFC 9293 3.10.7.4; RFC 8684 3.3.1, 3.3.6 | in sparse storage too, the first copy of a byte is kept and a repeated copy changes nothing; the fixed ring is that store inside its window | `Sparse.store`, `Sparse.store_of_some`, `Sparse.store_of_not_conflicts`, `Held.retain`, `Held.lookup_retain`, `Held.nodup_retain`, `ReceiveBuffer.get_store_sparse` |
| RFC 9000 2.2 | data at an offset MUST NOT change; the receiver MAY treat a change as PROTOCOL_VIOLATION, in sparse storage | `Sparse.Conflicts`, `ReceiveBuffer.conflicts_sparse` |
| RFC 9293 3.10.7.4, seventh step; RFC 8684 3.3.2 | RCV.NXT and the DATA_ACK advance over the contiguous run of held data | `Held.advance`, `Held.advance_spec` |
| RFC 9113 6.9.1; RFC 4254 5.2 | a protocol that keeps only the window reads it as an account | `Credit.ofWindow`, `Credit.available_ofWindow` |

The examples of RFC 9113 section 6.9.2 (-44 KB), section 6.9.1 (the
2^31-1 bound), RFC 9000 section 4.1 (a smaller MAX_DATA ignored, data sent
again counts nothing) and section 7.5 (4096 bytes) are checked in
`ByteStream.Examples`, with runs of the buffer for each rule and the inputs it
must refuse.

## Choices the RFCs leave open

`ReceiveBuffer.Choice` holds the buffer's: keep the first copy of changed data
or refuse it (RFC 9000 section 2.2), keep the part of a segment that fits or
refuse it whole (RFC 9293 section 3.10.7.4; RFC 9000 section 7.5). The capacity
is the implementation's (RFC 9000 section 4.2: "Implementations decide when and
how much credit to advertise"), at least `ReceiveBuffer.cryptoMinimum + 1` slots for
CRYPTO data under the span reading (`ReceiveBuffer.CryptoObligations`). When and how much credit to
grant is the caller's (RFC 9113 section 5.2.1, item 7).

**The empty END_STREAM frame in a window held back** (RFC 9113
sections 6.9.1 and 6.9.2). Section 6.9.1 says an empty DATA frame with
END_STREAM "MAY be sent if there is no available space in either flow-control
window"; section 6.9.2 says a sender with a negative window "MUST NOT send new
flow-controlled frames until it receives WINDOW_UPDATE frames that cause the
flow-control window to become positive". The RFC does not say which governs.
The conflict arises only for a window that is held back: one that went
negative and has not had a WINDOW_UPDATE leave it positive since
(`Credit.awaitsPositive`). A SETTINGS increase alone does not clear this state.
A window that is
zero and was never negative is not held back, and there every frame of length
zero fits, END_STREAM or not (`Credit.maySend_iff_of_not_awaitsPositive`).
`Credit.EmptyEndStream` names both readings for a window held back: `allowed`
lets 6.9.1 govern and sends the empty END_STREAM frame when no space is
available; `blocked` lets 6.9.2
govern and sends nothing until a WINDOW_UPDATE leaves the window positive. Under both, a window
that climbs back to exactly zero from below sends nothing else
(`Credit.maySend_iff_of_awaitsPositive`). A positive window still held back
after SETTINGS sends nothing under either reading: the empty END_STREAM
exception applies only when no space is available
(`Credit.not_maySend_of_awaitsPositive_of_pos`). The HTTP/2 spec picks one. The receiver's
check `Credit.ExceededBy` is the same under both: it flags a frame longer than
the space available, never the empty END_STREAM frame, and never a frame a
sender may send (`Credit.not_exceededBy_of_maySend`).

**How the 4096 bytes of out-of-order CRYPTO data are measured** (RFC 9000
section 7.5). "Implementations MUST support buffering at least 4096 bytes of
data received in out-of-order CRYPTO frames" does not say how the bytes are
counted. `ReceiveBuffer.CryptoReading` names both readings and
`ReceiveBuffer.CryptoReading.Requires` the frames each makes the buffer hold:
`span` every frame that ends at most 4097 bytes past the first missing byte,
reserving 4096 byte positions strictly after that missing byte;
`count` every frame while the out-of-order bytes held number at most 4096,
wherever they sit. `frontierWith` computes the gap-free prefix after the whole
frame arrives, and `outOfOrderWith` counts only bytes beyond that prefix:
incoming gap-filling bytes and the buffered bytes they release do not count.
`ReceiveBuffer.MeetsCrypto` says a buffer of a given
capacity holds every required frame whole once its reader has taken every
readable byte. The QUIC connection spec keeps the reader caught up: new CRYPTO
data is delivered to TLS in order (RFC 9001 section 4.1.3) and TLS takes it.
This buffer holds the offsets `[base, base + capacity)`: it meets `span`
exactly when it has at least 4097 slots (`ReceiveBuffer.meetsCrypto_span`,
`ReceiveBuffer.le_of_meetsCrypto_span`), and no capacity meets `count`
(`ReceiveBuffer.not_meetsCrypto_count`: a lone byte past the right edge counts
at most one byte, and it overflows). A QUIC spec that picks `count` needs
storage independent of offset distance, which this package does not offer.
`ReceiveBuffer.CryptoObligations` takes the reading as a parameter.

## Not here

What the protocols decide around these parts stays in their specs: TCP's
acceptability test, sequence-number lifting, SYN and FIN (RFC 9293 sections
3.4, 3.10.7.4); TCP's timing and policy around the window in section 3.8.6:
retransmission of data inside and beyond a shrunk window (SHLD-16, MAY-7,
SHLD-17), zero-window probing and keeping the connection open while probes
are answered (MUST-35, MUST-36, MUST-37, SHLD-29, SHLD-30, section 3.8.6.1),
silly window syndrome avoidance in the sender and the receiver (MUST-38,
MUST-39, section 3.8.6.2, with the Nagle algorithm of section 3.7.4), and
delayed acknowledgments (SHLD-18, MUST-40, SHLD-19, section 3.8.6.3). These
decide when to send and what window to offer; this package gives the
numbers they decide from (`Credit.usable`, `ReceiveBuffer.window`). QUIC's final-size errors, the
2^62 bound, stream states and blocked frames (RFC 9000 sections 3, 4.5, 19.8);
the CRYPTO overflow lifecycle (section 7.5): during the handshake expand or
close with CRYPTO_BUFFER_EXCEEDED; afterwards expand, close, or enter a sticky
state that discards this and every future CRYPTO frame. The QUIC connection
spec owns that state (`Machine.cryptoDiscarding`, `FrameStep.cryptoDiscard`)
and acknowledgment of packets containing discarded CRYPTO frames. A buffer
refusal alone does not permit isolated frame loss followed by accepting later
CRYPTO data. Also outside this package:
which HTTP/2 windows are maintained, the zero increment error, and data under
a pending SETTINGS reduction (RFC 9113 sections 6.5.3, 6.9, 6.9.3); MPTCP's
subflow checks and windows (RFC 8684 section 3.3.5), send-buffer capacity at
least receive-buffer capacity (`MptcpEngineSpec/ProtocolRules.lean`,
`SendBufferSizeOk`; the engine's `ValidConfig`), and retention until a Data
ACK plus acknowledgments on every subflow used (`MayFree`, engine `canFree`
and `release`, sections 3.3.2 and 3.3.6). The same owning spec handles the
declared-failed-subflow exception in section 3.3.6 and infinite-mapping
acknowledgments in section 3.7. TLS record framing (RFC
8446 section 5.1). The error code each refusal becomes is the caller's.


## INTERFACE

**ReceiveBuffer.** Made with a fixed capacity and the stream offset its reader
starts at (`ReceiveBuffer.empty`). Inputs: a segment with its absolute stream offset,
at most `ReceiveBuffer.segmentMaximum` bytes long, and the receiver's
`ReceiveBuffer.Choice` (`ReceiveBuffer.insert`), and a count of bytes the reader
asks for, any number below 2^64 (`ReceiveBuffer.take`). Outputs: the new buffer or a `ReceiveBuffer.Refusal` with the
buffer unchanged; the bytes taken, in order. Queries: `frontier`, `rightEdge`,
`window`, `get`. The caller lifts sequence numbers to absolute offsets,
removes SYN and FIN from the sequence space, checks credit, keeps a CRYPTO
reader caught up, and handles refusal according to its protocol, including
QUIC's sticky CRYPTO discard state if that post-handshake choice is taken.

**Credit.** Made with an initial limit and nothing counted. Inputs: octets
counted by length (`charge`), a stream counted up to an offset (`chargeTo`), a
stream and its connection counted together up to an offset or a final size
(`chargeStream`); a new limit taken if larger (`raise`) or as it is
(`setLimit`); an increment (`grant`) and a change of initial window (`shift`),
each refused past a maximum. Queries: `available`, `usable`, `Allows`,
`Violated`; for HTTP/2, `awaitsPositive` (the sender's held-back state, recomputed
after each change with an explicit flag for an accepted WINDOW_UPDATE),
`MaySend` (the sender's rule, with its `EmptyEndStream`
reading and `awaitsPositive` state) and `ExceededBy` (the receiver's check).

The implementation is code in `fictionet-core` with a fixed capacity. What it
must prove, against the translated code seen through conversions only, is
`ReceiveBuffer.Obligations` and `Credit.Obligations` below; a buffer used for
QUIC CRYPTO data proves `ReceiveBuffer.CryptoObligations` for the reading the
QUIC spec picks. Numbers and flags cross as `Nat`, `Int` and `Bool` (the
prover reads Aeneas scalars by their value); every other type crosses through
a conversion field of the `Implementation`, and the obligations say each
conversion reaches every spec value that can be passed in.
-/

namespace ByteStream

/-! ## What an implementation must prove -/

/-- The most bytes one segment carries into the buffer in one call: 2^32 - 1.
No protocol that uses the buffer delivers more at once. A TCP segment lies in
an IP packet of at most 2^16 - 1 octets (RFC 791 section 3.1), or in an IPv6
jumbogram of at most 2^32 - 1 octets, headers included (RFC 2675 section 2). An
MPTCP mapping has a 16-bit data-level length (RFC 8684 section 3.3.1). A QUIC
frame lies in a UDP payload of at most 65527 bytes (RFC 9000 section 18.2). A
TLS handshake fragment is at most 2^14 bytes (RFC 8446 section 5.1). So the
limit leaves out no segment a protocol can deliver, and an implementation
whose lengths are 32-bit numbers can meet it. -/
def ReceiveBuffer.segmentMaximum : Nat := 2 ^ 32 - 1

/-- A buffer implementation as the translation shows it. Each operation
returns `none` when the translated function fails. `view`, `segment`,
`choice`, `refusal`, `bytes` and `byte` are conversions from the code's types
to the spec's and carry no protocol logic. -/
structure ReceiveBuffer.Implementation (α : Type) where
  /-- The code's buffer. -/
  Machine : Type
  /-- The code's segment argument: an offset and the bytes. -/
  Input : Type
  /-- The code's form of the receiver's choices. -/
  ChoiceInput : Type
  /-- The code's refusal. -/
  RefusalOutput : Type
  /-- What the code hands the reader for a take. -/
  Output : Type
  /-- The code's byte. -/
  Byte : Type
  /-- The fixed number of slots. -/
  capacity : Nat
  /-- Offsets below `bound` are representable. -/
  bound : Nat
  create : Nat → Option Machine
  /-- The refusal, if any, and the buffer after. -/
  insert : ChoiceInput → Machine → Input → Option (Option RefusalOutput × Machine)
  take : Machine → Nat → Option (Output × Machine)
  frontier : Machine → Option Nat
  rightEdge : Machine → Option Nat
  window : Machine → Option Nat
  get : Machine → Nat → Option (Option Byte)
  view : Machine → ReceiveBuffer α
  segment : Input → OffsetData α
  choice : ChoiceInput → ReceiveBuffer.Choice
  refusal : RefusalOutput → ReceiveBuffer.Refusal
  bytes : Output → List α
  byte : Byte → α

/-- The buffers the code can reach: made by `create`, then changed by
`insert` and `take`. -/
inductive ReceiveBuffer.Implementation.Reachable {α : Type} (i : ReceiveBuffer.Implementation α) : i.Machine → Prop
  | create {base s} : i.create base = some s → Reachable i s
  | insert {c s x r s'} : Reachable i s → i.insert c s x = some (r, s') → Reachable i s'
  | take {s n out s'} : Reachable i s → i.take s n = some (out, s') → Reachable i s'

/-- Within its offset range the code is the spec: every call returns, and
returns what the spec says. -/
structure ReceiveBuffer.Obligations {α : Type} [DecidableEq α] (i : ReceiveBuffer.Implementation α) : Prop where
  /-- Offsets up to 2^62 (QUIC's bound, RFC 9000 section 2.1) are representable. -/
  bound_large : 2 ^ 62 ≤ i.bound
  /-- Every segment within range can be passed in, up to `segmentMaximum`
  bytes in one call. `insert` below has no such limit: it holds for every
  segment the code can be given. -/
  segments_cover : ∀ s : OffsetData α, s.stop ≤ i.bound → s.data.length ≤ ReceiveBuffer.segmentMaximum →
    ∃ x, i.segment x = s
  /-- Every choice can be passed in. -/
  choices_cover : ∀ c : ReceiveBuffer.Choice, ∃ x, i.choice x = c
  create : ∀ base, base + i.capacity ≤ i.bound →
    ∃ s, i.create base = some s ∧ i.view s = ReceiveBuffer.empty i.capacity base
  /-- The number of slots never changes. -/
  capacity : ∀ s, i.Reachable s → (i.view s).capacity = i.capacity
  insert : ∀ c s x, i.Reachable s → (i.view s).frontier + i.capacity ≤ i.bound →
    (i.segment x).stop ≤ i.bound →
    ∃ r s', i.insert c s x = some (r, s') ∧
      match (i.view s).insert (i.choice c) (i.segment x) with
      | .ok b => r = none ∧ i.view s' = b
      | .error e => r.map i.refusal = some e ∧ i.view s' = i.view s
  /-- The count is any number below 2^64. It is not an offset, so `bound` does
  not limit it: a count past the readable bytes takes them all, and a reader
  that wants everything passes the largest count, 2^64 - 1. -/
  take : ∀ s n, i.Reachable s → (i.view s).frontier + i.capacity ≤ i.bound → n < 2 ^ 64 →
    ∃ out s', i.take s n = some (out, s') ∧
      i.bytes out = ((i.view s).take n).1 ∧ i.view s' = ((i.view s).take n).2
  frontier : ∀ s, i.Reachable s → (i.view s).frontier + i.capacity ≤ i.bound →
    i.frontier s = some (i.view s).frontier
  rightEdge : ∀ s, i.Reachable s → (i.view s).frontier + i.capacity ≤ i.bound →
    i.rightEdge s = some (i.view s).rightEdge
  window : ∀ s, i.Reachable s → (i.view s).frontier + i.capacity ≤ i.bound →
    i.window s = some (i.view s).window
  get : ∀ s p, i.Reachable s → (i.view s).frontier + i.capacity ≤ i.bound → p < i.bound →
    ∃ o, i.get s p = some o ∧ o.map i.byte = (i.view s).get p

/-- A buffer for QUIC CRYPTO data under the reading `r` of RFC 9000 section
7.5: the buffer obligations, and its capacity meets the reading. The reading
is described under "Choices the RFCs leave open" above. Under `span` this is at least
`ReceiveBuffer.cryptoMinimum + 1` slots (`ReceiveBuffer.meetsCrypto_span`); under
`count` no buffer of this kind can prove it (`ReceiveBuffer.not_meetsCrypto_count`). -/
structure ReceiveBuffer.CryptoObligations {α : Type} [DecidableEq α] (r : ReceiveBuffer.CryptoReading)
    (i : ReceiveBuffer.Implementation α) : Prop extends ReceiveBuffer.Obligations i where
  meetsCrypto : ReceiveBuffer.MeetsCrypto α r i.capacity

/-- What `CryptoObligations` gives the QUIC connection: with the reader
caught up, a CRYPTO frame the reading requires is never refused for
overflow, whatever the choices. RFC 9000 section 7.5. -/
theorem ReceiveBuffer.CryptoObligations.insert_not_overflow {α : Type} [DecidableEq α]
    {r : ReceiveBuffer.CryptoReading} {i : ReceiveBuffer.Implementation α} (h : ReceiveBuffer.CryptoObligations r i)
    (c : i.ChoiceInput) (s : i.Machine) (x : i.Input) (reach : i.Reachable s)
    (range : (i.view s).frontier + i.capacity ≤ i.bound) (srange : (i.segment x).stop ≤ i.bound)
    (caught : (i.view s).frontier = (i.view s).base) (req : r.Requires (i.view s) (i.segment x)) :
    ∃ e s', i.insert c s x = some (e, s') ∧ e.map i.refusal ≠ some .overflow := by
  have fits : ¬ (i.view s).Overflows (i.segment x) :=
    h.meetsCrypto (i.view s) (i.segment x) (h.capacity s reach) caught req
  obtain ⟨e, s', hins, hm⟩ := h.insert c s x reach range srange
  refine ⟨e, s', hins, ?_⟩
  rcases (i.view s).insert_cases (i.choice c) (i.segment x) with ⟨he, -, ho⟩ | ⟨he, -⟩ | ⟨he, -⟩
  · exact absurd ho fits
  · rw [he] at hm; rw [hm.1]; intro hc; cases hc
  · rw [he] at hm; rw [hm.1]; intro hc; cases hc

/-- A credit implementation as the translation shows it. `grant` and
`shift` return whether they were accepted and the account after. `view` and
`reading` are conversions from the code's types to the spec's. -/
structure Credit.Implementation where
  Machine : Type
  /-- The code's form of the sender's `EmptyEndStream` reading. -/
  ReadingInput : Type
  /-- Limits and counts of absolute value below `bound` are representable. -/
  bound : Nat
  create : Int → Option Machine
  charge : Machine → Nat → Option Machine
  chargeTo : Machine → Nat → Option Machine
  /-- The connection account and the stream account, then the offset or final
  size; returns the connection and the stream after. -/
  chargeStream : Machine → Machine → Nat → Option (Machine × Machine)
  raise : Machine → Nat → Option Machine
  setLimit : Machine → Int → Option Machine
  grant : Machine → Nat → Nat → Option (Bool × Machine)
  shift : Machine → Nat → Nat → Nat → Option (Bool × Machine)
  available : Machine → Option Int
  usable : Machine → Option Nat
  allows : Machine → Nat → Option Bool
  /-- The held-back state before a change, whether it applies an accepted
  WINDOW_UPDATE, then the account after it. -/
  awaitsPositive : Bool → Bool → Machine → Option Bool
  /-- The reading, the held-back state, the frame's length and END_STREAM. -/
  maySend : Machine → ReadingInput → Bool → Nat → Bool → Option Bool
  /-- The frame's length and END_STREAM. -/
  exceededBy : Machine → Nat → Bool → Option Bool
  violated : Machine → Option Bool
  view : Machine → Credit
  reading : ReadingInput → Credit.EmptyEndStream

/-- An account whose numbers are representable. -/
def Credit.Implementation.Representable (i : Credit.Implementation) (w : Credit) : Prop :=
  -(i.bound : Int) < w.limit ∧ w.limit < i.bound ∧ w.used < i.bound

/-- The accounts the code can reach. -/
inductive Credit.Implementation.Reachable (i : Credit.Implementation) : i.Machine → Prop
  | create {l s} : i.create l = some s → Reachable i s
  | charge {s n s'} : Reachable i s → i.charge s n = some s' → Reachable i s'
  | chargeTo {s n s'} : Reachable i s → i.chargeTo s n = some s' → Reachable i s'
  | chargeStreamConn {c t n c' t'} : Reachable i c → Reachable i t → i.chargeStream c t n = some (c', t') →
      Reachable i c'
  | chargeStreamStream {c t n c' t'} : Reachable i c → Reachable i t → i.chargeStream c t n = some (c', t') →
      Reachable i t'
  | raise {s l s'} : Reachable i s → i.raise s l = some s' → Reachable i s'
  | setLimit {s l s'} : Reachable i s → i.setLimit s l = some s' → Reachable i s'
  | grant {s more max ok s'} : Reachable i s → i.grant s more max = some (ok, s') → Reachable i s'
  | shift {s old new max ok s'} : Reachable i s → i.shift s old new max = some (ok, s') →
      Reachable i s'

/-- Within its range the code is the spec: every call whose operands and
spec result are representable returns what the spec says. -/
structure Credit.Obligations (i : Credit.Implementation) : Prop where
  /-- HTTP/2 windows (2^31), SSH windows (2^32 - 1: RFC 4254 section 5.2,
  "Implementations MUST correctly handle window sizes of up to 2^32 - 1
  bytes") and QUIC limits (2^62) are representable. -/
  bound_large : 2 ^ 62 ≤ i.bound
  /-- Both readings can be passed in. -/
  readings_cover : ∀ c : Credit.EmptyEndStream, ∃ x, i.reading x = c
  create : ∀ l, i.Representable ⟨l, 0⟩ → ∃ s, i.create l = some s ∧ i.view s = ⟨l, 0⟩
  charge : ∀ s n, i.Reachable s → i.Representable (i.view s) → i.Representable ((i.view s).charge n) →
    ∃ s', i.charge s n = some s' ∧ i.view s' = (i.view s).charge n
  chargeTo : ∀ s n, i.Reachable s → i.Representable (i.view s) → i.Representable ((i.view s).chargeTo n) →
    ∃ s', i.chargeTo s n = some s' ∧ i.view s' = (i.view s).chargeTo n
  chargeStream : ∀ c t n, i.Reachable c → i.Reachable t → i.Representable (i.view c) →
    i.Representable (i.view t) → i.Representable (Credit.chargeStream (i.view c) (i.view t) n).1 →
    i.Representable (Credit.chargeStream (i.view c) (i.view t) n).2 →
    ∃ c' t', i.chargeStream c t n = some (c', t') ∧
      (i.view c', i.view t') = Credit.chargeStream (i.view c) (i.view t) n
  raise : ∀ s l, i.Reachable s → i.Representable (i.view s) → i.Representable ((i.view s).raise l) →
    ∃ s', i.raise s l = some s' ∧ i.view s' = (i.view s).raise l
  setLimit : ∀ s l, i.Reachable s → i.Representable (i.view s) → i.Representable ((i.view s).setLimit l) →
    ∃ s', i.setLimit s l = some s' ∧ i.view s' = (i.view s).setLimit l
  grant : ∀ s more max, i.Reachable s → i.Representable (i.view s) → more < i.bound → max < i.bound →
    ∃ ok s', i.grant s more max = some (ok, s') ∧
      match (i.view s).grant more max with
      | some w => ok = true ∧ i.view s' = w
      | none => ok = false ∧ i.view s' = i.view s
  shift : ∀ s old new max, i.Reachable s → i.Representable (i.view s) → old < i.bound → new < i.bound →
    max < i.bound →
    ∃ ok s', i.shift s old new max = some (ok, s') ∧
      match (i.view s).shift old new max with
      | some w => ok = true ∧ i.view s' = w
      | none => ok = false ∧ i.view s' = i.view s
  available : ∀ s, i.Reachable s → i.Representable (i.view s) → i.available s = some (i.view s).available
  usable : ∀ s, i.Reachable s → i.Representable (i.view s) → i.usable s = some (i.view s).usable
  allows : ∀ s n, i.Reachable s → i.Representable (i.view s) → n < i.bound →
    i.allows s n = some (decide ((i.view s).Allows n))
  awaitsPositive : ∀ was windowUpdate s, i.Reachable s → i.Representable (i.view s) →
    i.awaitsPositive was windowUpdate s = some (Credit.awaitsPositive was windowUpdate (i.view s))
  maySend : ∀ s c st n last, i.Reachable s → i.Representable (i.view s) → n < i.bound →
    i.maySend s c st n last = some (decide ((i.view s).MaySend (i.reading c) st n last))
  exceededBy : ∀ s n last, i.Reachable s → i.Representable (i.view s) → n < i.bound →
    i.exceededBy s n last = some (decide ((i.view s).ExceededBy n last))
  violated : ∀ s, i.Reachable s → i.Representable (i.view s) →
    i.violated s = some (decide (i.view s).Violated)

#print axioms ReceiveBuffer.CryptoObligations.insert_not_overflow

end ByteStream
