import ByteStream.ReceiveBuffer
import ByteStream.Credit
import ByteStream.Examples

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
| RFC 9000 7.5 | MUST support buffering at least 4096 bytes of out-of-order CRYPTO data, read as a span from the first missing byte (a recorded choice, below) | `ReceiveBuffer.cryptoMinimum`, `ReceiveBuffer.CryptoObligations.cryptoMinimum_le_capacity`, `ReceiveBuffer.not_overflows_of_caught_up`, `Examples.crypto_fits` |
| RFC 9000 7.5 | a buffer not expanded: MUST close with CRYPTO_BUFFER_EXCEEDED; after the handshake MAY discard the frame | `ReceiveBuffer.OnOverflow.refuse`, `ReceiveBuffer.Refusal.overflow` |
| RFC 9001 4.1.3 | the offset finds the place in the data; new data is delivered to TLS in order | `ReceiveBuffer.store`, `ReceiveBuffer.take` |
| RFC 9113 6.9 | the receiver MUST account for every flow-controlled frame against the connection window, even one in error | `Credit.charge` |
| RFC 9113 6.9.1 | the sender MUST NOT send a frame longer than either window; an empty DATA frame with END_STREAM MAY be sent with no space available | `Credit.MaySend`, `Credit.allows_of_maySend`, `Credit.EmptyEndStream.allowed` |
| RFC 9113 6.9.1 | after sending, both windows drop by the frame's length | `Credit.charge`, `Credit.available_charge` |
| RFC 9113 6.9.1 | a WINDOW_UPDATE adds its increment | `Credit.grant`, `Credit.available_grant` |
| RFC 9113 6.9.1 | MUST NOT allow a window past 2^31-1; MUST terminate the stream or connection on an update that passes it | `Credit.grant`, `Credit.grant_eq_some` |
| RFC 9113 6.9.2 | MUST adjust every maintained stream window by new minus old | `Credit.shift`, `Credit.available_shift` |
| RFC 9113 6.9.2 | MUST track a negative window and MUST NOT send new flow-controlled frames until it is positive; the empty END_STREAM frame against 6.9.1 is a recorded choice, below | `Credit.available`, `Credit.MaySend`, `Credit.maySend_iff_of_nonpos`, `Credit.not_maySend_blocked_of_nonpos`, `Credit.EmptyEndStream` |
| RFC 9113 6.9.2 | MUST treat a change that takes a window past the maximum as a connection error | `Credit.shift`, `Credit.shift_eq_some` |
| RFC 8684 3.3.4 | MUST NOT shrink the right edge (DATA_ACK + receive window) | `ReceiveBuffer.rightEdge_take`, `Credit.le_raise` |
| RFC 8684 3.3.4 | in-window data goes in the connection-level in-order or out-of-order queue | `ReceiveBuffer.store`, `OffsetData.trim` |
| RFC 8684 3.3.5 | the sender updates its window only when the right edge increases | `Credit.raise` |
| RFC 8684 3.3.5 | the sender sends data sequence numbers within DATA_ACK and DATA_ACK + receive window | `Credit.Allows` |
| RFC 8684 3.3.6 | the receiver ignores retransmissions | `ReceiveBuffer.store` |
| RFC 8446 5.1 | handshake fragments are joined in order | `ReceiveBuffer.frontier_store_of_start`, `ReceiveBuffer.take_stream` |
| RFC 4254 5.2 | the window MUST NOT be increased above 2^32-1 | `Credit.grant` |
| RFC 4254 5.2 | MUST correctly handle window sizes of up to 2^32-1 bytes | `Credit.Obligations.bound_large` |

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
how much credit to advertise"), at least `ReceiveBuffer.cryptoMinimum` for
CRYPTO data (`ReceiveBuffer.CryptoObligations`). When and how much credit to
grant is the caller's (RFC 9113 section 5.2.1, item 7).

**The empty END_STREAM frame in a window that is not positive** (RFC 9113
sections 6.9.1 and 6.9.2). Section 6.9.1 says an empty DATA frame with
END_STREAM "MAY be sent if there is no available space in either flow-control
window"; section 6.9.2 says a sender with a negative window "MUST NOT send new
flow-controlled frames until it receives WINDOW_UPDATE frames that cause the
flow-control window to become positive". The RFC does not say which governs.
`Credit.EmptyEndStream` names both readings: `allowed` lets 6.9.1 govern and
sends the empty frame, a negative window included; `blocked` lets 6.9.2
govern and sends no frame until the window is positive, which also gives up
the 6.9.1 MAY in a zero window. Under both, a window that climbs back to
exactly zero sends nothing else (`Credit.maySend_iff_of_nonpos`). The HTTP/2 spec
picks one.

**How the 4096 bytes of out-of-order CRYPTO data are measured** (RFC 9000
section 7.5). The buffer holds the offsets `[base, base + capacity)`. This spec
reads "buffering at least 4096 bytes of data received in out-of-order CRYPTO
frames" as a span: with at least 4096 slots and the reader caught up (TLS takes
every byte delivered in order, RFC 9001 section 4.1.3), every CRYPTO frame that
ends at most 4096 bytes past the first missing byte fits
(`ReceiveBuffer.not_overflows_of_caught_up`). The other reading counts the bytes
held. Under it this buffer is stricter than the RFC: a lone byte 4096 past the
first missing one is refused although one byte would be held
(`Examples.crypto_overflows`), and bytes readable but not yet taken use slots.
Meeting the count reading needs a buffer that stores runs, which this spec does
not offer. Until the QUIC connection spec picks a reading, this spec takes the
span.

## Not here

What the protocols decide around these parts stays in their specs: TCP's
acceptability test, sequence-number lifting, SYN and FIN, zero-window probing
(RFC 9293 sections 3.4, 3.8.6.1, 3.10.7.4); QUIC's final-size errors, the
2^62 bound, stream states and blocked frames (RFC 9000 sections 3, 4.5, 19.8);
which HTTP/2 windows are maintained, the zero increment error, and data under
a pending SETTINGS reduction (RFC 9113 sections 6.5.3, 6.9, 6.9.3); MPTCP's
subflow checks and windows (RFC 8684 section 3.3.5); TLS record framing (RFC
8446 section 5.1). The error code each refusal becomes is the caller's.

## INTERFACE

**ReceiveBuffer.** Made with a fixed capacity and the stream offset its reader
starts at (`ReceiveBuffer.empty`). Inputs: a segment with its absolute stream offset
and the receiver's `ReceiveBuffer.Choice` (`ReceiveBuffer.insert`), and a count of bytes the reader
asks for (`ReceiveBuffer.take`). Outputs: the new buffer or a `ReceiveBuffer.Refusal` with the
buffer unchanged; the bytes taken, in order. Queries: `frontier`, `rightEdge`,
`window`, `get`. The caller lifts sequence numbers to absolute offsets,
removes SYN and FIN from the sequence space, checks credit, and chooses the
error a refusal becomes.

**Credit.** Made with an initial limit and nothing counted. Inputs: octets
counted by length (`charge`), a stream counted up to an offset (`chargeTo`), a
stream and its connection counted together up to an offset or a final size
(`chargeStream`); a new limit taken if larger (`raise`) or as it is
(`setLimit`); an increment (`grant`) and a change of initial window (`shift`),
each refused past a maximum. Queries: `available`, `usable`, `Allows`,
`MaySend` (with the sender's `EmptyEndStream` reading), `Violated`.

The implementation is code in `fictionet-core` with a fixed capacity. What it
must prove, against the translated code seen through conversions only, is
`ReceiveBuffer.Obligations` and `Credit.Obligations` below; a buffer used for
QUIC CRYPTO data proves `ReceiveBuffer.CryptoObligations`.
-/

namespace ByteStream

/-! ## What an implementation must prove -/

/-- A buffer implementation as the translation shows it. Each operation
returns `none` when the translated function fails. `view`, `segment` and
`bytes` are conversions from the code's types to the spec's and carry no
protocol logic. -/
structure ReceiveBuffer.Implementation (α : Type) where
  /-- The code's buffer. -/
  Machine : Type
  /-- The code's segment argument: an offset and the bytes. -/
  Input : Type
  /-- What the code hands the reader for a take. -/
  Output : Type
  /-- The fixed number of slots. -/
  capacity : Nat
  /-- Offsets below `bound` are representable. -/
  bound : Nat
  create : Nat → Option Machine
  /-- The refusal, if any, and the buffer after. -/
  insert : ReceiveBuffer.Choice → Machine → Input → Option (Option ReceiveBuffer.Refusal × Machine)
  take : Machine → Nat → Option (Output × Machine)
  frontier : Machine → Option Nat
  rightEdge : Machine → Option Nat
  window : Machine → Option Nat
  get : Machine → Nat → Option (Option α)
  view : Machine → ReceiveBuffer α
  segment : Input → OffsetData α
  bytes : Output → List α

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
  /-- Every segment within range can be passed in. -/
  segments_cover : ∀ s : OffsetData α, s.stop ≤ i.bound → ∃ x, i.segment x = s
  create : ∀ base, base + i.capacity ≤ i.bound →
    ∃ s, i.create base = some s ∧ i.view s = ReceiveBuffer.empty i.capacity base
  insert : ∀ c s x, i.Reachable s → (i.view s).frontier + i.capacity ≤ i.bound →
    (i.segment x).stop ≤ i.bound →
    ∃ r s', i.insert c s x = some (r, s') ∧
      match (i.view s).insert c (i.segment x) with
      | .ok b => r = none ∧ i.view s' = b
      | .error e => r = some e ∧ i.view s' = i.view s
  take : ∀ s n, i.Reachable s → (i.view s).frontier + i.capacity ≤ i.bound →
    ∃ out s', i.take s n = some (out, s') ∧
      i.bytes out = ((i.view s).take n).1 ∧ i.view s' = ((i.view s).take n).2
  frontier : ∀ s, i.Reachable s → (i.view s).frontier + i.capacity ≤ i.bound →
    i.frontier s = some (i.view s).frontier
  rightEdge : ∀ s, i.Reachable s → (i.view s).frontier + i.capacity ≤ i.bound →
    i.rightEdge s = some (i.view s).rightEdge
  window : ∀ s, i.Reachable s → (i.view s).frontier + i.capacity ≤ i.bound →
    i.window s = some (i.view s).window
  get : ∀ s p, i.Reachable s → (i.view s).frontier + i.capacity ≤ i.bound → p < i.bound →
    i.get s p = some ((i.view s).get p)

/-- A buffer for QUIC CRYPTO data: the buffer obligations, and at least
`ReceiveBuffer.cryptoMinimum` slots. RFC 9000 section 7.5, read as a span
(see "Choices the RFCs leave open"). -/
structure ReceiveBuffer.CryptoObligations {α : Type} [DecidableEq α] (i : ReceiveBuffer.Implementation α) : Prop
    extends ReceiveBuffer.Obligations i where
  cryptoMinimum_le_capacity : ReceiveBuffer.cryptoMinimum ≤ i.capacity

/-- A credit implementation as the translation shows it. `grant` and
`shift` return whether they were accepted and the account after. -/
structure Credit.Implementation where
  Machine : Type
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
  maySend : Machine → EmptyEndStream → Nat → Bool → Option Bool
  violated : Machine → Option Bool
  view : Machine → Credit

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
  maySend : ∀ s c n last, i.Reachable s → i.Representable (i.view s) → n < i.bound →
    i.maySend s c n last = some (decide ((i.view s).MaySend c n last))
  violated : ∀ s, i.Reachable s → i.Representable (i.view s) →
    i.violated s = some (decide (i.view s).Violated)

end ByteStream
