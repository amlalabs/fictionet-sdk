module

public import WirePrelude
public meta import WirePrelude
public import CryptoSpec.AeadValid
public meta import CryptoSpec.ChaChaPoly

@[expose] public section

/-!
# Per-connection randomness

This file states, from the RFC text, where the protocols need values nobody
outside can guess, and what the random stream that supplies them guarantees.
It imports no translation of any implementation, so it can judge one. The
stream is core's `entropy::Stream` (`crates/base/core/src/entropy.rs`); the protocol
values are drawn by the engines.

## MUST and MUST NOT coverage

| Source | Requirement | Definition | Obligation |
| --- | --- | --- | --- |
| RFC 9293 3.4.1 (MUST-8) | ISNs come from a 32-bit clock that increments at least once every roughly 4 microseconds and wraps | `isnClock`, `IsnRate`, `isnClock_advances`, `isnClock_rate` | `IsnObligations.iss_spec`, `IsnObligations.rate_ok`, `IsnObligations.ticks_pos` |
| RFC 9293 3.4.1 (SHLD-1), RFC 6528 3 | ISN = M + F(localip, localport, remoteip, remoteport, secretkey) | `isn`, `SocketPair`, `isnHash` | `IsnObligations.iss_spec` |
| RFC 9293 3.4.1 (MUST-9), RFC 6528 3 | F() is not computable from the outside: F is `prf` under a key drawn from the engine's stream, a window no other draw uses | `isnHash`, `prf`, `Secret.isnKey` | `IsnObligations.iss_spec`, `IsnObligations.separate` (`Separate.apart`) |
| RFC 6528 4 | Random secrets are chosen per RFC 4086 | `Generator` (choice), `Generator.chacha20` | `StreamObligations` (core) |
| RFC 5452 9.2 | Unpredictable query ID over the full range 0-65535 | `queryId`, `queryId_full_range`, `queryId_injective` | `ResolverObligations.queryId` |
| RFC 5452 9.2 | Unpredictable source port for every outgoing UDP attempt | `PortAlgorithm.Unpredictable`, `selectPort`, `ResolverImplementation.querySent` | `ResolverObligations.unpredictable`, `ResolverObligations.query_selected` |
| RFC 5452 9.2 | Source ports from the range of available ports (53, or 1024 and above) that is as large as possible and practicable | `DnsAvailablePort`, `DnsPortRange` (choice: 53 left out), `DnsPortRange.available` | `ResolverObligations.range` |
| RFC 5452 9.2 | Different source ports for simultaneous outstanding queries | `DistinctSourcePorts` | `ResolverObligations.distinct` |
| RFC 6056 2.2 | The selected port gives a unique five-tuple (`check_suitable_port`) | `PortImplementation.suitable`, `selectPort_sound` | `PortObligations.suitable_unique`, `PortObligations.tuples_unique`, `PortObligations.select_assigned` |
| RFC 6056 3.3 | Ephemeral port selection obfuscates the port (Algorithms 1-5) | `PortAlgorithm`, `selectPort` | `PortObligations.select_spec` |
| RFC 6056 3.3.3, 3.3.4 | F() and G() are keyed hashes under secret keys | `portHash`, `prf`, `PortState` | `PortObligations.key1_drawn`, `PortObligations.key2_drawn` |
| RFC 6056 3.3.4 | table[i] = random() % 65536 at creation; TABLE_LENGTH entries | `alg4Table`, `selectPort_state` | `PortObligations.table_init`, `PortObligations.table_length` |
| RFC 6056 3.3.5 | next_ephemeral = random() % 65536 at creation | `alg5Start` | `PortObligations.start_init` |
| RFC 6056 5 | MUST NOT use Algorithm 1 with large lists of unavailable ports or with the IANA Registered Ports as the list | `PortConfig`, `PortAlgorithm.Allowed` | `PortObligations.allowed` |
| RFC 6056 3.2 | SHOULD use the largest range; SHOULD NOT include ports of local services | `PortRange.Recommended`, the `suitable` argument | none: SHOULD, left to the world's configuration |
| RFC 6056 3.5 | Algorithms 3 and 4 fall back to Algorithm 2 without a destination | `selectPort` | `PortObligations.select_spec` |
| RFC 9000 5.1 | Connection IDs carry no information that correlates them | `issueConnectionId` (every byte drawn) | `QuicEndpointObligations.issueConnectionId` |
| RFC 9000 5.1 | The same connection ID MUST NOT be issued more than once on a connection | `issueConnectionId`, `drawFresh_fresh` | `QuicEndpointObligations.issueConnectionId`, `QuicEndpointObligations.issued_grows` |
| RFC 9000 5.1.1 (MAY, picked), 5.2.2 | An endpoint may limit the connection IDs it issues; a server may refuse a connection | `issueConnectionIdWithin` | `QuicEndpointObligations.issueConnectionId`, `QuicEndpointObligations.avoid_bounded` |
| RFC 9000 7.2 | A client's first Destination Connection ID is unpredictable and at least 8 bytes | `initialDcid`, `InitialDcidLength` | `QuicClientObligations` |
| RFC 9000 8.1.4 | An address validation token MUST be difficult to guess (128 random bits suffice) | `tokenNonce`, `TokenNonceLength` | `QuicServerObligations` |
| RFC 9000 8.2.1 | Unpredictable data in every PATH_CHALLENGE frame | `pathChallengeData` | `QuicEndpointObligations.pathChallengeData` |
| RFC 9000 10.3 (SHOULD, picked) | Stateless reset filler indistinguishable from random | `resetFiller` | `QuicEndpointObligations.resetFiller` |
| RFC 9000 10.3 | A reset ends in the 16-byte token supplied for its connection ID | `QuicEndpointImplementation.suppliedResetToken` | `QuicEndpointObligations.statelessReset_spec` |
| RFC 9000 10.3.2 | The stateless reset token MUST be difficult to guess | `ResetTokenSource`, `resetToken`, `prf`, `resetToken_length` | `QuicEndpointObligations.resetToken`, `QuicEndpointObligations.reset_key`, `QuicEndpointObligations.reset_key_fixed` |
| RFC 9000 10.3.2 | A connection ID from a connection reset by revealing its token MUST NOT be reused for new connections at nodes sharing the static key | `issueConnectionId`, `drawFresh_fresh` | `QuicEndpointObligations.statelessReset_spec`, `QuicEndpointObligations.revealed_grows`, `QuicEndpointObligations.avoid_revealed` |
| RFC 9000 10.3.2 | Never reuse a connection ID with the same static key for another connection, including after closure | `issueConnectionId`, `drawFresh_fresh` | `QuicEndpointObligations.avoid_others` |
| RFC 9000 10.3.2 | Static-key tokens: one connection ID length for all connections (or a recoverable length), and no zero-length connection ID | `ResetTokenSource.CidRule`, `CidLength` | `QuicEndpointObligations.reset_cids`, `QuicEndpointObligations.cid_length` |
| RFC 9000 17.4 | Disable the spin bit for a random one in every 16 paths or connection IDs | `spinDisabled`, `SpinDenominator` | `QuicEndpointObligations.spinDisabled`, `QuicEndpointObligations.spin_denominator` |
| RFC 9000 17.4 (RECOMMENDED, picked) | A disabled spin bit is set to a random value | `spinValue` | `QuicEndpointObligations.spinValue` |
| RFC 8446 4.1.2 | First ClientHello.random: 32 bytes from a secure random number generator; retain after HRR | `clientRandom` | `TlsClientObligations.clientRandom`; retention belongs to the importing TLS message rules |
| RFC 8446 4.1.2 | Compatibility mode: a new 32-byte legacy_session_id, SHOULD be unpredictable; retain after HRR | `legacySessionId` | `TlsClientObligations.legacySessionId`; retention belongs to the importing TLS message rules |
| RFC 8446 4.1.3 | ServerHello.random is random except the overwritten last 8 bytes, independent of ClientHello.random | `DowngradeSentinel`, `serverRandom`, `serverRandom_spec` | `TlsServerObligations.serverRandom`, `TlsServerObligations.separate` |
| RFC 8446 4.3.2 | certificate_request_context (opaque<0..2^8-1>) unique in the connection, SHOULD be unpredictable | `certificateRequestContext`, `CertificateRequestContextLength`, `drawFresh_fresh` | `TlsServerObligations.certificateRequestContext`, `TlsServerObligations.context_length`, `TlsServerObligations.contexts_grow` |
| RFC 8446 4.6.1 | A fresh ticket_age_add for each ticket | `ticketAgeAdd` | `TlsServerObligations.ticketAgeAdd` |
| RFC 8446 C.1 | A cryptographically secure pseudorandom number generator | `Generator` (choice), `Generator.chacha20` | `StreamObligations` (core) |
| Fictionet: isolation | Separate forks; primitive stream outputs depend on their own draw operations; role calls preserve other row streams; removed windows are never reused | `isolated`, `step_local`, `Separate.rows_apart` | the `separate` field of every role, the `RealizesRow` fields |
| Fictionet: reproducibility | Every draw is a function of the root seed and the fork path | `reachable_derive`, `fill_derive` | `StreamObligations` (core) |
| Fictionet: chunking | Drawing a then b bytes equals drawing a + b | `fill_append` | `StreamObligations.fill_spec` |
| Fictionet: no reuse | A stream ends after 2^64 blocks; a draw past the end does not return, so the counter never wraps onto bytes already handed out | `keystreamLength` | `StreamObligations.fill_spec`, `randomU32_spec`, `randomU64_spec`, `randomF64Bits_spec`, `randomBelow_spec`, `fork_spec` |
| Fictionet: uniform bounded draws | Rejection sampling maps uniform words uniformly below the bound | `randomBelow_uniform`, `randomBelow_lt` | `StreamObligations.randomBelow_spec` |

## INTERFACE

A generator (`Generator`) is a block function: 64 bytes for a 32-byte seed
and a 64-bit block counter. Its keystream is the blocks for counters 0 to
2^64 - 1 in order, 2^70 bytes (`keystreamLength`). A stream ends there and
does not wrap: a draw that would read past the end does not return
(`StreamObligations`), because a wrapped counter would hand out the same bytes a
second time. The default generator is ChaCha20
(`Generator.chacha20`) keyed with the seed, in D. J. Bernstein's original
layout: a 64-bit block counter in state words 12 and 13 and zero in words 14
and 15, as in `rand_chacha::ChaCha20Rng`. RFC 8439 2.3 puts a 32-bit counter
in word 12 and a 96-bit nonce in words 13 to 15, so `Generator.chacha20` is
the shared crypto spec's block function (`CryptoSpec.chachaBlock`) with the
counter's high half as the first nonce word. For counters below 2^32 it is
RFC 8439's block with an all-zero nonce, which is how the Appendix A.1
vectors check it below.

A stream (`Stream`) is a seed and a position in the seed's keystream. Its
operations:

* `Stream.new seed`: position 0 (`Stream::new`).
* `fill G s n`: the next `n` keystream bytes; the stream advances by `n`
  (`Stream::fill`).
* `randomU32`, `randomU64`: 4 or 8 bytes read as a little-endian number
  (`random_u32`, `random_u64`).
* `randomF64Bits`: one `randomU64`, its high 53 bits as the IEEE 754 binary64 bits of
  a number in [0, 1) (`random_f64_bits`, the bits `f64::from_bits` reads; `unitBits_normal` says which number).
* `randomBelow G s bound`: uniform below `bound` by rejection
  (`random_below`). A zero bound draws nothing and gives 0. Otherwise 64-bit
  words are drawn until one is at least `threshold bound`, and that word
  modulo `bound` is the value. `none` is a rejection loop that never ends: it
  happens only when every word from the position on is rejected.
* `fork G s`: the next 32 bytes become the seed of a new stream at position
  0; the parent advances by exactly 32 (`Stream::fork`).
* `clone`: the same stream; equality means the same bytes remain to be
  drawn (`Stream.Same`).

Every value an engine draws comes from a stream it owns. The engine's own
stream (in its shared state) is used only to fork one stream per connection
when the connection is created and to draw engine-wide secrets (`Secret`):
the ISN key, the keys, table and starting point of port selection, a static
stateless reset key. Every other draw named in the table above comes from
the connection's stream, which lives in the connection's row. Two rows use
disjoint parent windows for their fork seeds. Disjoint windows do not imply
unequal seed bytes: collisions remain possible. An engine proves `Separate`:
it presents where in its keystream each row's fork and each secret was
taken (`Engine.window`), and those windows share no byte, lie behind the
engine's position, and are never handed out again; a row has a window
exactly while it is live, so a row that is removed and created again gets a
new fork (`Separate.rows_apart` is the consequence for two rows). Every
role structure carries `Separate` as its `separate` field. `isolated` states
that primitive stream results depend only on that stream's draw operations,
including their bounds. `RealizesRow` requires role calls to preserve other
row streams. Port selection may still depend on shared occupancy and port
state. `step_local` with `run_reads_forward` states that a stream position
is not consumed twice.

Engines prove each draw with `RealizesRow` against the definitions here, in
the obligation structure of each role they play (`IsnObligations`,
`PortObligations`, `ResolverObligations`, `QuicEndpointObligations`,
`QuicClientObligations`, `QuicServerObligations`, `TlsClientObligations`,
`TlsServerObligations`). Every field of a role is required. The protocol
spec that imports this one says, in its message rules, that the value on
the wire is the output of the role's function. Core's stream proves
`StreamObligations`. Time is the world's clock in world ticks (`core::Time`), the
same unit for every engine; the world states how many ticks make a second.

## Choices the RFCs leave open, and what this spec picks

* The generator: any CSPRNG meets RFC 8446 C.1 and RFC 4086. `Generator` is
  the choice; `Generator.chacha20` is the default. Its unpredictability is a property
  of the cipher, not something a Lean proof about this file can show.
* The keyed function of RFC 6528 (F()), RFC 6056 Algorithms 3 and 4 (F()
  and G()) and RFC 9000 10.3.2 (the static-key token): the RFCs name MD5,
  HMAC and HKDF as examples. This spec picks one, `prf`, the cascade over
  the generator, so that every secret rests on one assumption: the generator
  is a pseudorandom function of its seed. Keys are 32 bytes (RFC 6528 4: 128
  bits "should be adequate").
* The ISN clock rate (`IsnRate`): RFC 9293 3.4.1 describes a counter
  incrementing at least once every roughly 4 microseconds. This spec picks
  250000 to 262144 counts a second. The upper cap is Fictionet policy, not
  an RFC limit. The RFC's approximate 4.55-hour cycle describes that same
  clock, not another permitted rate; exactly 4 microseconds gives about
  4.77 hours. The cap keeps the chosen cycle longer than four hours.
* The port selection algorithm among RFC 6056 Algorithms 1-5 (Algorithm 1
  only where RFC 6056 5 permits it, and a resolver only 1 or 2), the port
  range, the excluded ports (`suitable`), Algorithm 3's starting
  next_ephemeral ("Could be random"), the table length of Algorithm 4, and N
  of Algorithm 5.
* A resolver's source ports (RFC 5452 9.2): the RFC allows "53, or 1024 and
  above" (`DnsAvailablePort`). The RFC 6056 algorithms number the ports of one
  contiguous range, min_ephemeral to max_ephemeral, and 53 lies outside
  1024-65535, so this spec picks 1024-65535 (`DnsPortRange`), one port fewer
  than the RFC's set. Every port it selects is a `DnsAvailablePort`
  (`DnsPortRange.available`).
* Resolver binding policy: `ResolverObligations.distinct` requires distinct
  numeric source ports across all bound rows exposed by the resolver role,
  including idle bindings. This is stronger than RFC 5452 9.2's requirement
  for simultaneous outstanding UDP queries. The role covers the resolver's
  sockets, not unrelated sockets of the host.
* Lengths of connection IDs (1 to 20 bytes, one length for every
  connection: zero-length connection IDs are not offered), of a client's
  first Destination Connection ID (8 to 20), of the random part of address
  validation tokens (16 or more), of certificate request contexts (1 to
  255); random or keyed stateless reset tokens; the spin-disabling
  denominator (at most 16).
* The limit on the connection IDs a new one is checked against
  (`QuicEndpointImplementation.cidCapacity`, any number the engine picks).
  RFC 9000 5.1.1: "An endpoint MAY limit the total number of connection IDs
  issued for each connection to avoid the risk of running out of connection
  IDs; see Section 10.3.2." This spec picks the limit, because the IDs to
  avoid are state a peer makes grow: each retired ID asks for a new one
  (5.1.1), and with a static key every ID issued on any connection must be
  avoided for good (10.3.2). Below the limit an endpoint issues exactly as
  `issueConnectionId` says; at the limit it issues none. A connection then
  keeps the IDs its peer already has, and a server that cannot issue a new
  connection's first ID refuses the connection (RFC 9000 5.2.2,
  CONNECTION_REFUSED). The IDs are never forgotten while the static key
  stays: 10.3.2 says the combination of connection ID and static key "MUST
  NOT be used for another connection".
* Two SHOULD and RECOMMENDED rules are picked and required: random stateless
  reset filler (RFC 9000 10.3) and a random spin bit when disabled (RFC 9000
  17.4).
* Byte order of drawn numbers: little-endian, like `Stream::random_u64`. Any
  fixed order is uniform; this one is fixed so that runs reproduce.
* RFC 8446 C.1: "Implementations can provide extra security ... by using
  separate CSPRNGs to generate public and private values." A connection may
  fork its stream once more and draw keys from the second stream; nothing
  here requires it.

Where an RFC gives `random() % num`, this spec draws uniformly below `num`
(`randomBelow`), which removes the modulo bias without changing anything else. RFC
6056 Algorithms 1 and 2 check `port` before assigning it; that is an error
in the pseudocode, and this spec checks the drawn `next_ephemeral`.
Algorithm 2 here draws once per candidate and does not make the final
unused draw the RFC loop makes after its last failed check.

## Scope

In scope: core's stream; RFC 9293 3.4.1 and RFC 6528 3-4; RFC 5452 9.2;
RFC 6056 2-3 and 5; the randomness rules of RFC 9000 5.1, 7.2, 8.1.4, 8.2.1,
10.3, 10.3.2 and 17.4; the random values of RFC 8446 4.1.2, 4.1.3, 4.3.2,
4.6.1 and C.1.

Left out, each with its reason:
* RFC 5452 9.1 (matching a response to its query) and 9.3: response
  handling, which belongs to the DNS engine spec. RFC 6056 4 (NAPT): no
  Fictionet engine translates ports.
* RFC 9000 10.3.2, nodes sharing a static key: their joint issuance and
  revealed-token history must be represented by one `Engine` when applying
  `QuicEndpointObligations.avoid_others` and `avoid_revealed`. Independent
  proofs for separate engines with the same key do not establish the rule.
* RFC 9000 10.3.2, reset-token uniqueness across connection IDs remains an
  endpoint and protocol assignment rule (`Fresh`, `FrameSendOk`). These
  importing rules must be retained: drawing 16 bytes or truncating a PRF
  does not prove that collisions cannot occur.
* Private keys and Diffie-Hellman exponents (RFC 8446 C.1 keying material,
  RFC 4253 8): key generation belongs to the crypto spec. Bounded draws above
  2^64 are not offered here; the crypto spec draws its keys with `fill`.
* What the client checks in a server random (the downgrade sentinels and the
  HelloRetryRequest value of RFC 8446 4.1.3) and the sentinel values
  themselves: wire rules of the TLS spec, which passes its downgrade sentinel
  to `serverRandom`. The HelloRetryRequest random is a fixed 32-byte value
  (the SHA-256 of "HelloRetryRequest"), not a draw, and does not go through
  `serverRandom`.
* SSH cookies and padding, MPTCP keys and nonces, DHCP transaction IDs and
  backoff, NDP random delays: those specs draw with `fill`, `randomU32` and
  `randomBelow` from here; their rules stay in their specs.
* `Hash` on streams and `Debug`: Rust trait contracts with no randomness rule.
-/

namespace EntropySpec

open Wire

/-! ## Seeds and generators -/

/-- `Stream::new(seed: [u8; 32])`: a stream starts from 32 bytes. -/
structure Seed where
  bytes : Bytes
  length_eq : bytes.length = 32

theorem Seed.ext {a b : Seed} (h : a.bytes = b.bytes) : a = b := by
  cases a; cases b; subst h; rfl

/-- RFC 8446 Appendix C.1 ("TLS requires a cryptographically secure
pseudorandom number generator") and RFC 4086: the generator, a block
function giving 64 bytes for a seed and a block counter. Which generator is
a choice; `Generator.chacha20` is the default. -/
structure Generator where
  block : Seed → Nat → Bytes
  length_block : ∀ seed counter, (block seed counter).length = 64

/-- Byte `i` of the keystream of `seed`: byte `i % 64` of the block for
counter `i / 64`. -/
def Generator.byteAt (G : Generator) (seed : Seed) (i : Nat) : Wire.Byte :=
  (G.block seed (i / 64)).getD (i % 64) (byte 0)

/-- The keystream of a seed holds 2^64 blocks of 64 bytes: the block counter
is 64 bits. Every position a stream reaches is at most this. -/
def keystreamLength : Nat := 64 * 2 ^ 64

/-- The `n` keystream bytes of `seed` from position `pos`. -/
def Generator.window (G : Generator) (seed : Seed) (pos n : Nat) : Bytes :=
  (List.range n).map fun k => G.byteAt seed (pos + k)

@[simp] theorem Generator.length_window (G : Generator) (seed : Seed) (pos n : Nat) :
    (G.window seed pos n).length = n := by
  simp [Generator.window]

theorem Generator.window_add (G : Generator) (seed : Seed) (pos a b : Nat) :
    G.window seed pos (a + b) = G.window seed pos a ++ G.window seed (pos + a) b := by
  induction b with
  | zero => simp [Generator.window]
  | succ b ih =>
    have e1 : G.window seed pos (a + (b + 1)) =
        G.window seed pos (a + b) ++ [G.byteAt seed (pos + (a + b))] := by
      simp only [Generator.window, show a + (b + 1) = (a + b) + 1 from rfl, List.range_succ,
        List.map_append, List.map_cons, List.map_nil]
    have e2 : G.window seed (pos + a) (b + 1) =
        G.window seed (pos + a) b ++ [G.byteAt seed (pos + a + b)] := by
      simp only [Generator.window, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [e1, e2, ih, List.append_assoc, Nat.add_assoc]

theorem Generator.getElem_window (G : Generator) (seed : Seed) (pos n i : Nat)
    (h : i < (G.window seed pos n).length) :
    (G.window seed pos n)[i] = G.byteAt seed (pos + i) := by
  simp [Generator.window]

/-- A window inside a longer window. -/
theorem Generator.window_sub (G : Generator) (seed : Seed) (pos n j m : Nat) (h : j + m ≤ n) :
    G.window seed (pos + j) m = ((G.window seed pos n).drop j).take m := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    rw [Generator.getElem_window, Generator.getElem_window, Nat.add_assoc]

/-- The default generator: ChaCha20 keyed with the seed, in D. J. Bernstein's
original layout (`rand_chacha::ChaCha20Rng`, stream 0): the 64-bit block
counter in state words 12 (low half) and 13 (high half), zero in words 14
and 15. RFC 8439 2.3's block function (`CryptoSpec.chachaBlock`) takes word
12 as its counter and words 13 to 15 as its nonce, so the high half of the
counter goes in as the first nonce word. -/
def Generator.chacha20 : Generator where
  block seed counter :=
    CryptoSpec.chachaBlock seed.bytes (counter % 2 ^ 32) (leBytes 4 (counter / 2 ^ 32) ++ leBytes 8 0)
  length_block _ _ := CryptoSpec.length_chachaBlock _ _ _

/-! ## Streams -/

/-- A stream: a seed and a position in its keystream. -/
structure Stream where
  seed : Seed
  pos : Nat

/-- `Stream::new`: position zero. -/
def Stream.new (seed : Seed) : Stream := ⟨seed, 0⟩

/-- The stream `n` bytes further on. -/
def Stream.skip (s : Stream) (n : Nat) : Stream := ⟨s.seed, s.pos + n⟩

theorem Stream.skip_skip (s : Stream) (a b : Nat) : (s.skip a).skip b = s.skip (a + b) := by
  simp [Stream.skip, Nat.add_assoc]

section
variable (G : Generator)

/-- `Stream::fill`: the next `n` keystream bytes; the stream advances by
exactly `n`. -/
def fill (s : Stream) (n : Nat) : Bytes × Stream := (G.window s.seed s.pos n, s.skip n)

/-- `random_u32`: four bytes as a little-endian number. -/
def randomU32 (s : Stream) : Nat × Stream := (leNat (fill G s 4).1, s.skip 4)

/-- `random_u64`: eight bytes as a little-endian number. -/
def randomU64 (s : Stream) : Nat × Stream := (leNat (fill G s 8).1, s.skip 8)

/-- The seed a fork gives its child: the parent's next 32 bytes. -/
def childSeed (s : Stream) : Seed := ⟨G.window s.seed s.pos 32, by simp⟩

/-- `Stream::fork`: the child stream, at position zero of a seed made of the
parent's next 32 bytes, and the parent advanced by exactly 32. -/
def fork (s : Stream) : Stream × Stream := (Stream.new (childSeed G s), s.skip 32)

/-- `random_below`: draws below this are rejected. It is `bound.wrapping_neg()
% bound`, which is 2^64 mod `bound` (`threshold_eq`). -/
def threshold (bound : Nat) : Nat := (2 ^ 64 - bound) % bound

/-- The `j`-th 64-bit word from the stream's position. -/
def wordAt (s : Stream) (j : Nat) : Nat := leNat (G.window s.seed (s.pos + 8 * j) 8)

/-- Word `k` is accepted by the rejection loop for `bound`. -/
def Accepts (s : Stream) (bound k : Nat) : Prop := threshold bound ≤ wordAt G s k

open Classical in
/-- `random_below`: zero for a zero bound, drawing nothing. Otherwise the
first accepted word modulo `bound`, the stream advanced past it; `none` when
no word is ever accepted, where the loop runs forever. -/
noncomputable def randomBelow (s : Stream) (bound : Nat) : Option (Nat × Stream) :=
  if bound = 0 then some (0, s)
  else if h : ∃ k, Accepts G s bound k then
    some (wordAt G s (Nat.find h) % bound, s.skip (8 * (Nat.find h + 1)))
  else none

/-- `random_f64_bits`: the IEEE 754 binary64 bits of the high 53 bits of a word
divided by 2^53. For a nonzero value `v` with `k = log2 v`, the biased
exponent is 970 + k and the fraction field is `v` without its leading one,
shifted to 52 bits (`unitBits_normal`). -/
def unitBits (w : Nat) : Nat :=
  let v := w / 2 ^ 11
  if v = 0 then 0 else (970 + Nat.log2 v) * 2 ^ 52 + (v - 2 ^ Nat.log2 v) * 2 ^ (52 - Nat.log2 v)

/-- `random_f64_bits`: one 64-bit word, as `unitBits`. -/
def randomF64Bits (s : Stream) : Nat × Stream := (unitBits (randomU64 G s).1, s.skip 8)

/-- `PartialEq for Stream`: the same bytes remain to be drawn. -/
def Stream.Same (s t : Stream) : Prop :=
  ∀ k, G.byteAt s.seed (s.pos + k) = G.byteAt t.seed (t.pos + k)

end

/-! ## Laws of the stream -/

section
variable (G : Generator)

/-- Drawing `a` bytes then `b` bytes gives the same bytes and the same
stream as drawing `a + b` at once. -/
theorem fill_append (s : Stream) (a b : Nat) :
    (fill G s a).1 ++ (fill G (fill G s a).2 b).1 = (fill G s (a + b)).1 ∧
      (fill G (fill G s a).2 b).2 = (fill G s (a + b)).2 := by
  refine ⟨?_, ?_⟩
  · simp only [fill, Stream.skip]
    rw [Generator.window_add]
  · simp [fill, Stream.skip_skip]

/-- A fork takes exactly the 32 bytes a `fill` of 32 would, and the parent
goes on from where that `fill` would leave it. -/
theorem fork_eq_fill (s : Stream) :
    ((fork G s).1).seed.bytes = (fill G s 32).1 ∧ (fork G s).2 = (fill G s 32).2 ∧
      ((fork G s).1).pos = 0 := ⟨rfl, rfl, rfl⟩

theorem threshold_eq (bound : Nat) (h0 : 0 < bound) (h : bound ≤ 2 ^ 64) :
    threshold bound = 2 ^ 64 % bound := by
  unfold threshold
  conv => rhs; rw [show 2 ^ 64 = (2 ^ 64 - bound) + bound by omega]
  rw [Nat.add_mod_right]

theorem threshold_lt (bound : Nat) (h0 : 0 < bound) : threshold bound < bound :=
  Nat.mod_lt _ h0

theorem randomBelow_lt (s : Stream) (bound v : Nat) (s' : Stream) (h0 : 0 < bound)
    (h : randomBelow G s bound = some (v, s')) : v < bound := by
  unfold randomBelow at h
  split_ifs at h with hb hx
  · omega
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact Nat.mod_lt _ h0

/-- A zero bound draws nothing. -/
theorem randomBelow_zero (s : Stream) : randomBelow G s 0 = some (0, s) := by
  simp [randomBelow]

/-- How many of the `n` numbers from `a` leave remainder `v` modulo `b`. -/
def residueCount (b v a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => residueCount b v a n + if (a + n) % b = v then 1 else 0

theorem residueCount_add (b v a n m : Nat) :
    residueCount b v a (n + m) = residueCount b v a n + residueCount b v (a + n) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show n + (m + 1) = (n + m) + 1 from rfl, residueCount, residueCount, ih,
      Nat.add_assoc a n m, Nat.add_assoc]

private theorem mod_of_lt_double (y b : Nat) (h : y < 2 * b) : y % b = if y < b then y else y - b := by
  split_ifs with hy
  · exact Nat.mod_eq_of_lt hy
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem residueCount_le (b v a n : Nat) (hb : 0 < b) (hv : v < b) (hn : n ≤ b) :
    residueCount b v a n = if (v + b - a % b) % b < n then 1 else 0 := by
  induction n with
  | zero => simp [residueCount]
  | succ n ih =>
    rw [residueCount, ih (by omega)]
    have hx : a % b < b := Nat.mod_lt _ hb
    have hsum : (a + n) % b = (a % b + n) % b := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show n < b by omega)]
    have key : (a + n) % b = v ↔ n = (v + b - a % b) % b := by
      rw [hsum, mod_of_lt_double (a % b + n) b (by omega),
        mod_of_lt_double (v + b - a % b) b (by omega)]
      split_ifs <;> omega
    by_cases h2 : n = (v + b - a % b) % b
    · have hy : (a + n) % b = v := key.2 h2
      have h1 : ¬ (v + b - a % b) % b < n := by omega
      have h3 : (v + b - a % b) % b < n + 1 := by omega
      simp only [h1, h3, hy, ↓reduceIte]
    · have hy : ¬ (a + n) % b = v := fun h => h2 (key.1 h)
      have h13 : (v + b - a % b) % b < n ↔ (v + b - a % b) % b < n + 1 := by omega
      by_cases h1 : (v + b - a % b) % b < n
      · simp only [h1, h13.1 h1, hy, ↓reduceIte]
      · have h3 : ¬ (v + b - a % b) % b < n + 1 := fun h => h1 (h13.2 h)
        simp only [h1, h3, hy, ↓reduceIte]

theorem residueCount_period (b v a : Nat) (hb : 0 < b) (hv : v < b) :
    residueCount b v a b = 1 := by
  rw [residueCount_le b v a b hb hv le_rfl]
  simp [Nat.mod_lt _ hb]

theorem residueCount_periods (b v a q : Nat) (hb : 0 < b) (hv : v < b) :
    residueCount b v a (q * b) = q := by
  induction q with
  | zero => simp [residueCount]
  | succ q ih => rw [Nat.succ_mul, residueCount_add, ih, residueCount_period _ _ _ hb hv]

/-- RFC 6056 3.3.1 and RFC 4086 ask for uniform choices. The words the
rejection loop accepts are those from `threshold bound` up to 2^64; among
them every value below `bound` is hit equally often, 2^64 / `bound` times. -/
theorem randomBelow_uniform (bound v : Nat) (h0 : 0 < bound) (hb : bound ≤ 2 ^ 64) (hv : v < bound) :
    residueCount bound v (threshold bound) (2 ^ 64 - threshold bound) = 2 ^ 64 / bound := by
  rw [threshold_eq bound h0 hb]
  have hq : 2 ^ 64 - 2 ^ 64 % bound = 2 ^ 64 / bound * bound := by
    have := Nat.div_add_mod (2 ^ 64) bound
    rw [Nat.mul_comm]
    omega
  rw [hq, residueCount_periods _ _ _ _ h0 hv]

/-- `random_f64_bits` gives the binary64 number `v / 2^53` for the word's high 53
bits `v`: a positive sign-free normal number below one whose biased exponent
`e` and fraction `m` satisfy `(2^52 + m) * 2^(e - 1075) = v * 2^-53`, written
here without fractions. A zero `v` gives the bits of +0.0. -/
theorem unitBits_normal (w : Nat) (hw : w < 2 ^ 64) (hv : w / 2 ^ 11 ≠ 0) :
    1 ≤ unitBits w / 2 ^ 52 ∧ unitBits w / 2 ^ 52 ≤ 1022 ∧ unitBits w < 2 ^ 63 ∧
      (2 ^ 52 + unitBits w % 2 ^ 52) * 2 ^ 53 =
        w / 2 ^ 11 * 2 ^ (1075 - unitBits w / 2 ^ 52) := by
  set v := w / 2 ^ 11 with hvdef
  have hv53 : v < 2 ^ 53 := by
    rw [hvdef, Nat.div_lt_iff_lt_mul (by positivity)]
    calc w < 2 ^ 64 := hw
      _ = 2 ^ 53 * 2 ^ 11 := by norm_num
  set k := Nat.log2 v with hk
  have hlo : 2 ^ k ≤ v := Nat.log2_self_le hv
  have hhi : v < 2 ^ (k + 1) := Nat.lt_log2_self
  have hk52 : k ≤ 52 := by
    have := (Nat.log2_lt hv).2 hv53
    omega
  have hpow : 2 ^ 52 = 2 ^ k * 2 ^ (52 - k) := by
    rw [← pow_add]; congr 1; omega
  obtain ⟨d, hd⟩ : ∃ d, v = 2 ^ k + d := ⟨v - 2 ^ k, by omega⟩
  have hdlt : d < 2 ^ k := by
    have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    omega
  have hm : d * 2 ^ (52 - k) < 2 ^ 52 := by
    rw [hpow]
    exact Nat.mul_lt_mul_of_pos_right hdlt (by positivity)
  have hbits : unitBits w = (970 + k) * 2 ^ 52 + d * 2 ^ (52 - k) := by
    simp only [unitBits]
    rw [ite_eq_right hv, ← hvdef, ← hk]
    congr 2
    omega
  have hdiv : unitBits w / 2 ^ 52 = 970 + k := by
    rw [hbits]
    have : (2 : Nat) ^ 52 = 4503599627370496 := by norm_num
    rw [this] at hm ⊢
    omega
  have hmod : unitBits w % 2 ^ 52 = d * 2 ^ (52 - k) := by
    rw [hbits]
    have : (2 : Nat) ^ 52 = 4503599627370496 := by norm_num
    rw [this] at hm ⊢
    omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [hbits]
    have h63 : (2 : Nat) ^ 63 = 2048 * 2 ^ 52 := by norm_num
    rw [h63]
    have : (970 + k) * 2 ^ 52 + d * 2 ^ (52 - k) < (970 + k) * 2 ^ 52 + 2 ^ 52 := by omega
    calc (970 + k) * 2 ^ 52 + d * 2 ^ (52 - k) < (970 + k) * 2 ^ 52 + 2 ^ 52 := this
      _ = (971 + k) * 2 ^ 52 := by ring
      _ ≤ 2048 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
  · rw [hmod, hdiv, show 1075 - (970 + k) = (52 - k) + 53 by omega, pow_add, hd, hpow]
    ring

theorem unitBits_zero (w : Nat) (hv : w / 2 ^ 11 = 0) : unitBits w = 0 := by
  simp only [unitBits, hv, ↓reduceIte]

end

/-! ## Fork paths: every draw is a function of the root seed and the path -/

section
variable (G : Generator)

/-- The seed reached from `root` by forking at the positions in `path`, the
first position in the root's keystream, the next in that child's, and so on. -/
def derive : Seed → List Nat → Seed
  | root, [] => root
  | root, p :: rest => derive (childSeed G ⟨root, p⟩) rest

theorem derive_snoc (root : Seed) (path : List Nat) (q : Nat) :
    derive G root (path ++ [q]) = childSeed G ⟨derive G root path, q⟩ := by
  induction path generalizing root with
  | nil => rfl
  | cons p rest ih => exact ih _

/-- One operation on a stream, as the Rust API offers them. -/
inductive Op where
  | fill (n : Nat)
  | randomU32
  | randomU64
  | randomF64Bits
  | randomBelow (bound : Nat)
  | fork

/-- What one operation gives back. -/
inductive Out where
  | bytes (b : Bytes)
  | value (n : Nat)
  | child (s : Stream)

/-- One operation; `none` is a rejection loop that never ends. -/
noncomputable def step (s : Stream) : Op → Option (Out × Stream)
  | .fill n => some (.bytes (fill G s n).1, (fill G s n).2)
  | .randomU32 => some (.value (randomU32 G s).1, (randomU32 G s).2)
  | .randomU64 => some (.value (randomU64 G s).1, (randomU64 G s).2)
  | .randomF64Bits => some (.value (randomF64Bits G s).1, (randomF64Bits G s).2)
  | .randomBelow bound => (randomBelow G s bound).map fun r => (.value r.1, r.2)
  | .fork => some (.child (fork G s).1, (fork G s).2)

/-- Operations in order. -/
noncomputable def run : Stream → List Op → Option (List Out × Stream)
  | s, [] => some ([], s)
  | s, op :: ops =>
    match step G s op with
    | none => none
    | some (out, s') => (run s' ops).map fun r => (out :: r.1, r.2)

theorem step_skip (s : Stream) (op : Op) (out : Out) (s' : Stream)
    (h : step G s op = some (out, s')) : ∃ n, s' = s.skip n := by
  cases op with
  | fill n => simp [step] at h; exact ⟨n, h.2.symm⟩
  | randomU32 => simp [step] at h; exact ⟨4, by rw [← h.2]; rfl⟩
  | randomU64 => simp [step] at h; exact ⟨8, by rw [← h.2]; rfl⟩
  | randomF64Bits => simp [step] at h; exact ⟨8, by rw [← h.2]; rfl⟩
  | randomBelow bound =>
    simp only [step, Option.map_eq_some_iff] at h
    obtain ⟨⟨v, t⟩, hb, he⟩ := h
    simp only [Prod.mk.injEq] at he
    rw [← he.2]
    unfold randomBelow at hb
    split_ifs at hb with h0 hx
    · simp only [Option.some.injEq, Prod.mk.injEq] at hb
      exact ⟨0, by rw [← hb.2]; rfl⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at hb
      exact ⟨_, hb.2.symm⟩
  | fork => simp [step] at h; exact ⟨32, by rw [← h.2]; rfl⟩

theorem step_child (s : Stream) (op : Op) (c s' : Stream)
    (h : step G s op = some (.child c, s')) : c = Stream.new (childSeed G s) := by
  cases op with
  | fork => simp [step] at h; exact h.1.symm
  | randomBelow bound =>
    simp only [step, Option.map_eq_some_iff] at h
    obtain ⟨_, _, he⟩ := h
    simp at he
  | _ => simp [step] at h

/-- Streams a world can reach from one root seed. -/
inductive Reachable (root : Seed) : Stream → Prop
  | root : Reachable root (Stream.new root)
  | step {s s' : Stream} {op : Op} {out : Out} :
      Reachable root s → step G s op = some (out, s') → Reachable root s'
  | child {s c s' : Stream} {op : Op} :
      Reachable root s → step G s op = some (.child c, s') → Reachable root c

/-- Reproducibility: every reachable stream is the root seed followed along a
fork path, at some position. -/
theorem reachable_derive (root : Seed) (s : Stream) (h : Reachable G root s) :
    ∃ path, s.seed = derive G root path := by
  induction h with
  | root => exact ⟨[], rfl⟩
  | step _ hs ih =>
    obtain ⟨n, rfl⟩ := step_skip G _ _ _ _ hs
    exact ih
  | @child s c s' op _ hs ih =>
    obtain ⟨path, hp⟩ := ih
    rw [step_child G _ _ _ _ hs]
    refine ⟨path ++ [s.pos], ?_⟩
    rw [derive_snoc, ← hp]
    rfl

/-- Every draw is a function of the root seed, the fork path and the
position only. -/
theorem fill_derive (root : Seed) (path : List Nat) (pos n : Nat) :
    (fill G ⟨derive G root path, pos⟩ n).1 = G.window (derive G root path) pos n := rfl

/-! ## Locality: a draw reads only the bytes it consumes -/

theorem wordAt_eq_of_window (s t : Stream) (j n : Nat) (hj : 8 * j + 8 ≤ n)
    (h : G.window t.seed t.pos n = G.window s.seed s.pos n) : wordAt G t j = wordAt G s j := by
  unfold wordAt
  rw [G.window_sub t.seed t.pos n (8 * j) 8 hj, G.window_sub s.seed s.pos n (8 * j) 8 hj, h]

/-- What a step gives and how far it moves are fixed by the keystream bytes
it consumes: any stream holding the same bytes there gives the same output
and moves as far. With `run_reads_forward`, no byte of a keystream is handed
out twice: a fork's seed bytes are never returned by the parent's draws. -/
theorem step_local (s : Stream) (op : Op) (out : Out) (s' : Stream)
    (h : step G s op = some (out, s')) (t : Stream)
    (ht : G.window t.seed t.pos (s'.pos - s.pos) = G.window s.seed s.pos (s'.pos - s.pos)) :
    step G t op = some (out, t.skip (s'.pos - s.pos)) := by
  classical
  cases op with
  | fill n =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [step, fill, Stream.skip, Nat.add_sub_cancel_left] at ht ⊢
    rw [ht]
  | randomU32 =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [step, randomU32, fill, Stream.skip, Nat.add_sub_cancel_left] at ht ⊢
    rw [ht]
  | randomU64 =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [step, randomU64, fill, Stream.skip, Nat.add_sub_cancel_left] at ht ⊢
    rw [ht]
  | randomF64Bits =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [step, randomF64Bits, randomU64, fill, Stream.skip, Nat.add_sub_cancel_left] at ht ⊢
    rw [ht]
  | fork =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [step, fork, Stream.skip, Nat.add_sub_cancel_left] at ht ⊢
    have : childSeed G t = childSeed G s := Seed.ext (by simp only [childSeed]; exact ht)
    rw [this]
  | randomBelow bound =>
    simp only [step, Option.map_eq_some_iff] at h
    obtain ⟨⟨v, u⟩, hb, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [step, Option.map_eq_some_iff]
    unfold randomBelow at hb ⊢
    by_cases h0 : bound = 0
    · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb ⊢
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨(0, t), rfl, by simp [Stream.skip]⟩
    · rw [ite_eq_right h0] at hb ⊢
      by_cases hx : ∃ k, Accepts G s bound k
      · rw [dite_eq_left hx] at hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        set k := Nat.find hx with hkdef
        simp only [Stream.skip, Nat.add_sub_cancel_left] at ht
        have hw : ∀ j ≤ k, wordAt G t j = wordAt G s j := fun j hj =>
          wordAt_eq_of_window G s t j (8 * (k + 1)) (by omega) ht
        have hacc : Accepts G t bound k := by
          unfold Accepts; rw [hw k le_rfl]; exact Nat.find_spec hx
        have hy : ∃ k, Accepts G t bound k := ⟨k, hacc⟩
        have hfind : Nat.find hy = k := by
          rw [Nat.find_eq_iff]
          refine ⟨hacc, fun j hj => ?_⟩
          unfold Accepts; rw [hw j hj.le]
          exact Nat.find_min hx hj
        rw [dite_eq_left hy]
        refine ⟨_, rfl, ?_⟩
        simp only [hfind, Prod.mk.injEq, Out.value.injEq]
        refine ⟨by rw [hw k le_rfl], by simp [Stream.skip]⟩
      · rw [dite_eq_right hx] at hb
        exact absurd hb (by simp)

/-- A run only moves forward: each step starts where the last one ended, so
the windows the steps consume follow one another without overlap. -/
theorem run_reads_forward (s : Stream) (ops : List Op) (outs : List Out) (s' : Stream)
    (h : run G s ops = some (outs, s')) : s'.seed = s.seed ∧ s.pos ≤ s'.pos := by
  induction ops generalizing s outs with
  | nil => simp [run] at h; obtain ⟨-, rfl⟩ := h; exact ⟨rfl, le_rfl⟩
  | cons op ops ih =>
    simp only [run] at h
    split at h
    · simp at h
    · rename_i out t hst
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨outs', u⟩, hr, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      obtain ⟨n, rfl⟩ := step_skip G _ _ _ _ hst
      obtain ⟨h1, h2⟩ := ih _ _ hr
      exact ⟨h1, by simp [Stream.skip] at h2; omega⟩

/-! ## Isolation: a connection's draws depend only on its own stream -/

/-- Named streams: the engine's and one per connection row. -/
abbrev Streams := Nat → Stream

/-- An operation on a world: an operation on stream `i`, or a fork of stream
`parent` whose child is installed as stream `child`. -/
inductive Streams.Op where
  | act (i : Nat) (op : EntropySpec.Op)
  | spawn (parent child : Nat)

/-- One world operation; outputs are tagged with the stream they came from. -/
noncomputable def Streams.step (w : Streams) : Streams.Op → Option ((Nat × Out) × Streams)
  | .act i op => (EntropySpec.step G (w i) op).map fun r => ((i, r.1), Function.update w i r.2)
  | .spawn i j =>
    some ((i, .child (fork G (w i)).1),
      Function.update (Function.update w i (fork G (w i)).2) j (fork G (w i)).1)

/-- Operations on streams in order. -/
noncomputable def Streams.run : Streams → List Streams.Op → Option (List (Nat × Out) × Streams)
  | w, [] => some ([], w)
  | w, op :: ops =>
    match Streams.step G w op with
    | none => none
    | some (out, w') => (Streams.run w' ops).map fun r => (out :: r.1, r.2)

/-- The operations a world operation applies to stream `k`. -/
def Streams.Op.touch (k : Nat) : Streams.Op → Option EntropySpec.Op
  | .act i op => if i = k then some op else none
  | .spawn i _ => if i = k then some .fork else none

/-- Isolation: as long as nothing installs a new stream at `k`, what stream
`k` gives back in a world run is what it gives back when it alone runs its
own operations, whatever the other streams do in between. -/
theorem isolated (k : Nat) (ops : List Streams.Op) (w : Streams) (outs : List (Nat × Out)) (w' : Streams)
    (hk : ∀ i, Streams.Op.spawn i k ∉ ops) (h : Streams.run G w ops = some (outs, w')) :
    run G (w k) (ops.filterMap (Streams.Op.touch k)) =
      some ((outs.filter (fun o => o.1 = k)).map Prod.snd, w' k) := by
  induction ops generalizing w outs with
  | nil => simp [Streams.run] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | cons op ops ih =>
    have hk' : ∀ i, Streams.Op.spawn i k ∉ ops := fun i hi => hk i (List.mem_cons_of_mem _ hi)
    simp only [Streams.run] at h
    split at h
    · simp at h
    · rename_i out w1 hst
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨outs', w2⟩, hr, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have ihr := ih w1 outs' hk' hr
      cases op with
      | act i o =>
        simp only [Streams.step, Option.map_eq_some_iff] at hst
        obtain ⟨⟨o1, s1⟩, hs, he⟩ := hst
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        by_cases hik : i = k
        · subst hik
          simp only [List.filterMap_cons, Streams.Op.touch, ↓reduceIte, run, hs, List.filter_cons,
            decide_true, List.map_cons]
          rw [Function.update_self] at ihr
          rw [ihr]
          rfl
        · simp only [List.filterMap_cons, Streams.Op.touch, hik, ↓reduceIte, List.filter_cons,
            decide_false]
          rw [Function.update_of_ne (Ne.symm hik)] at ihr
          simpa using ihr
      | spawn i j =>
        simp only [Streams.step, Option.some.injEq, Prod.mk.injEq] at hst
        obtain ⟨rfl, rfl⟩ := hst
        have hjk : j ≠ k := by
          rintro rfl
          exact hk i (List.mem_cons_self ..)
        rw [Function.update_of_ne (Ne.symm hjk)] at ihr
        by_cases hik : i = k
        · subst hik
          simp only [List.filterMap_cons, Streams.Op.touch, ↓reduceIte, run, step, List.filter_cons,
            decide_true, List.map_cons]
          rw [Function.update_self] at ihr
          rw [ihr]
          rfl
        · simp only [List.filterMap_cons, Streams.Op.touch, hik, ↓reduceIte, List.filter_cons,
            decide_false]
          rw [Function.update_of_ne (Ne.symm hik)] at ihr
          simpa using ihr

end

/-! ## Consumes -/

/-- A draw: a computation on a stream that may run forever (`none`). -/
abbrev Draw := StateT Stream Option

section
variable (G : Generator)

/-- `n` bytes from the stream. -/
def drawBytes (n : Nat) : Draw Bytes := fun s => some (fill G s n)

/-- A uniform number below `bound` (`randomBelow`). -/
noncomputable def drawBelow (bound : Nat) : Draw Nat := fun s => randomBelow G s bound

open Classical in
/-- RFC 9000 5.1 and RFC 8446 4.3.2: `len` bytes, drawn again until the value
is not in `used`. `none` when every later draw is in `used`. -/
noncomputable def drawFresh (used : List Bytes) (len : Nat) : Draw Bytes := fun s =>
  if h : ∃ k, G.window s.seed (s.pos + len * k) len ∉ used then
    some (G.window s.seed (s.pos + len * Nat.find h) len, s.skip (len * (Nat.find h + 1)))
  else none

theorem drawFresh_fresh (used : List Bytes) (len : Nat) (s : Stream) (v : Bytes) (s' : Stream)
    (h : drawFresh G used len s = some (v, s')) : v ∉ used ∧ v.length = len := by
  unfold drawFresh at h
  split_ifs at h with hx
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨Nat.find_spec hx, by simp⟩

end


end EntropySpec
