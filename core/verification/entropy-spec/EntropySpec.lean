import WirePrelude
import CryptoSpec.AeadValid

/-!
# Per-connection randomness

This file states, from the RFC text, where the protocols need values nobody
outside can guess, and what the random stream that supplies them guarantees.
It imports no translation of any implementation, so it can judge one. The
stream is core's `entropy::Stream` (`core/src/entropy.rs`); the protocol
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

/-! ## The keyed function (RFC 6528 3, RFC 6056 3.3.3, RFC 9000 10.3.2)

The RFCs ask for a pseudorandom function of a secret key in three places:
F() of TCP initial sequence numbers, F() and G() of RFC 6056 Algorithms 3
and 4, and the static-key stateless reset token. Which function is a choice
in each RFC ("MD5 would be a good choice", "a cryptographic hash function
like MD5", "HMAC ... or HKDF"). This spec picks one function for all three,
built from the generator, so that its unpredictability rests on the same
assumption as every other draw: the generator is a pseudorandom function of
its seed. An implementation cannot replace it with a function that ignores
the key, because the obligations name `prf` itself.

`prf G key msg` is the cascade construction (Bellare, Canetti and Krawczyk,
1996) over the generator's block function: the message, preceded by its
length as 8 bytes, is cut into 8-byte numbers; each number is a block
counter under the current key, and the first 32 bytes of that block are the
next key. The last key is the output. The length prefix makes the inputs
prefix-free, which is what the cascade needs to be a pseudorandom function
when the block function is one. -/

section
variable (G : Generator)

/-- One cascade step: the first 32 bytes of the block for counter `c` under
`key`. -/
def prfStep (key : Seed) (c : Nat) : Seed :=
  ⟨(G.block key c).take 32, by simp [G.length_block]⟩

/-- `b` cut into 8-byte little-endian numbers; a shorter last piece reads as
if padded with zeros. -/
def words64 (b : Bytes) : List Nat :=
  (List.range ((b.length + 7) / 8)).map fun i => leNat ((b.drop (8 * i)).take 8)

/-- The keyed pseudorandom function: 32 bytes for a 32-byte key and a
message. -/
def prf (key : Seed) (msg : Bytes) : Seed :=
  (words64 (leBytes 8 msg.length ++ msg)).foldl (prfStep G) key

/-- A secret drawn from the engine's stream at position `q`: the 32 bytes
there, as a key. It is the seed a fork at `q` would give a child. -/
abbrev keyAt (seed : Seed) (q : Nat) : Seed := childSeed G ⟨seed, q⟩

end

/-! ## TCP initial sequence numbers (RFC 9293 3.4.1, RFC 6528) -/

/-- RFC 9293 3.4.1: the clock increments at least once every roughly four
microseconds. This spec chooses rates from 250000 to 2^18 counts a second;
the upper bound is Fictionet policy, not an RFC limit. -/
def IsnRate (rate : Nat) : Prop := 250000 ≤ rate ∧ rate ≤ 2 ^ 18

/-- RFC 9293 3.4.1 (MUST-8, SHLD-1: "M is the 4 microsecond timer"): M at
world time `t`, counting `rate` a second on a world clock of
`ticksPerSecond` ticks a second, wrapping at 2^32. The world's tick rate is
configuration; the rate is the engine's choice under `IsnRate`. -/
def isnClock (rate ticksPerSecond t : Nat) : Nat := t * rate / ticksPerSecond % 2 ^ 32

/-- RFC 9293 3.4.1: "the connection's identifying parameters (localip,
localport, remoteip, remoteport)". -/
structure SocketPair where
  localAddress : Bytes
  localPort : Nat
  remoteAddress : Bytes
  remotePort : Nat

/-- The socket pair as a message for `prf`: each address after its length,
each port as 2 bytes. Different pairs give different messages. -/
def SocketPair.encode (p : SocketPair) : Bytes :=
  leBytes 1 p.localAddress.length ++ p.localAddress ++ leBytes 2 p.localPort ++
    leBytes 1 p.remoteAddress.length ++ p.remoteAddress ++ leBytes 2 p.remotePort

/-- RFC 9293 3.4.1 (MUST-9) and RFC 6528 3: F(localip, localport, remoteip,
remoteport, secretkey), a pseudorandom function of the pair and the key: the
first 4 bytes of `prf`, little-endian. "F() MUST NOT be computable from the
outside": its output is the generator's output under a key drawn from the
engine's stream (`Secret.isnKey`). -/
def isnHash (G : Generator) (key : Seed) (p : SocketPair) : Nat :=
  leNat ((prf G key p.encode).bytes.take 4)

/-- RFC 9293 3.4.1 (MUST-8, SHLD-1) and RFC 6528 3: ISN = M + F(localip,
localport, remoteip, remoteport, secretkey), modulo 2^32. -/
def isn (G : Generator) (rate ticksPerSecond : Nat) (key : Seed) (t : Nat) (p : SocketPair) :
    Nat :=
  (isnClock rate ticksPerSecond t + isnHash G key p) % 2 ^ 32

/-- RFC 9293 3.4.1: two incarnations of one connection get ISNs as far apart
as the clock moved, modulo 2^32; F() only shifts each connection's ISN
space. -/
theorem isn_difference (G : Generator) (rate ticksPerSecond : Nat) (key : Seed) (p : SocketPair)
    (t t' : Nat) :
    (isn G rate ticksPerSecond key t' p + 2 ^ 32 - isn G rate ticksPerSecond key t p) % 2 ^ 32 =
      (isnClock rate ticksPerSecond t' + 2 ^ 32 - isnClock rate ticksPerSecond t) % 2 ^ 32 := by
  unfold isn
  have h1 : isnClock rate ticksPerSecond t < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have h2 : isnClock rate ticksPerSecond t' < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  omega

/-- RFC 9293 3.4.1: the clock keeps its rate on any world clock: over `d`
ticks the unwrapped count grows by at least `d * rate / ticksPerSecond`. -/
theorem isnClock_rate (rate ticksPerSecond t d : Nat) :
    t * rate / ticksPerSecond + d * rate / ticksPerSecond ≤
      (t + d) * rate / ticksPerSecond := by
  rw [Nat.add_mul]; exact Nat.div_add_div_le_add_div

/-- RFC 9293 3.4.1: the clock never stands still for more than one count's
time: from `t` to `t + ticksPerSecond / rate + 1` ticks (at most one count
period and one tick, when the world counts at least `rate` ticks a second)
the unwrapped count grows by at least one. Under `IsnRate` one count period
is at most 4 microseconds. -/
theorem isnClock_advances (rate ticksPerSecond t : Nat) (hr : 0 < rate)
    (h : rate ≤ ticksPerSecond) :
    t * rate / ticksPerSecond + 1 ≤
      (t + ticksPerSecond / rate + 1) * rate / ticksPerSecond := by
  have hp : 0 < ticksPerSecond := by omega
  rw [Nat.le_div_iff_mul_le hp]
  have h1 : t * rate / ticksPerSecond * ticksPerSecond ≤ t * rate := Nat.div_mul_le_self _ _
  have h2 : ticksPerSecond ≤ (ticksPerSecond / rate + 1) * rate := by
    have := Nat.lt_div_mul_add (a := ticksPerSecond) (b := rate) hr
    rw [Nat.add_mul]; omega
  calc (t * rate / ticksPerSecond + 1) * ticksPerSecond
      = t * rate / ticksPerSecond * ticksPerSecond + ticksPerSecond := by ring
    _ ≤ t * rate + (ticksPerSecond / rate + 1) * rate := by omega
    _ = (t + ticksPerSecond / rate + 1) * rate := by ring

/-! ## DNS query IDs and source ports (RFC 5452 9.2) -/

/-- RFC 5452 9.2: "Use an unpredictable query ID for outgoing queries,
utilizing the full range available (0-65535)": two drawn bytes. -/
def queryId (G : Generator) : Draw Nat := do
  let b ← drawBytes G 2
  pure (leNat b)

/-- RFC 5452 9.2: every ID in 0-65535 is the value of some two drawn bytes. -/
theorem queryId_full_range (id : Nat) (h : id < 65536) :
    ∃ b : Bytes, b.length = 2 ∧ leNat b = id :=
  ⟨leBytes 2 id, length_leBytes 2 id, by rw [leNat_leBytes]; exact Nat.mod_eq_of_lt h⟩

/-- RFC 5452 9.2: different drawn bytes give different IDs, so the ID is as
unpredictable as the two bytes. -/
theorem queryId_injective (a b : Bytes) (ha : a.length = 2) (hb : b.length = 2)
    (h : leNat a = leNat b) : a = b := by
  rw [← leBytes_leNat a, ← leBytes_leNat b, ha, hb, h]

/-- RFC 5452 9.2: "Use multiple different source ports simultaneously in case
of multiple outstanding queries": no two outstanding queries (keys `k` with
a port) share a source port. -/
def DistinctSourcePorts {K : Type} (port : K → Option Nat) : Prop :=
  ∀ k k' p, port k = some p → port k' = some p → k = k'

/-! ## Ephemeral ports (RFC 6056) -/

/-- RFC 6056 2.1 and 3.2: the ephemeral port range `low`..`high`. -/
structure PortRange where
  low : Nat
  high : Nat
  low_le : low ≤ high
  high_lt : high < 65536

/-- RFC 6056 3.3.1: num_ephemeral = max_ephemeral - min_ephemeral + 1. -/
def PortRange.count (r : PortRange) : Nat := r.high + 1 - r.low

theorem PortRange.count_pos (r : PortRange) : 0 < r.count := by
  unfold PortRange.count; have := r.low_le; omega

/-- RFC 6056 3.2: "ephemeral port selection algorithms should use the whole
range 1024-65535". -/
def PortRange.Recommended (r : PortRange) : Prop := r.low = 1024 ∧ r.high = 65535

/-- RFC 5452 9.2: "the range of available ports (53, or 1024 and above)". -/
def DnsAvailablePort (port : Nat) : Prop := port = 53 ∨ (1024 ≤ port ∧ port < 65536)

/-- RFC 5452 9.2: a resolver's source port comes "from the range of available
ports (53, or 1024 and above) that is as large as possible and practicable".
The range is all of 1024-65535; ports that are not practicable (held by
local services, blocked by the operator) are left out through `suitable`,
the RFC 6056 list of unavailable ports, so the range itself is always the
largest. Port 53 is left out, a choice: RFC 6056 selection draws from one
contiguous range and 53 is not next to 1024-65535. -/
def DnsPortRange (r : PortRange) : Prop := r.low = 1024 ∧ r.high = 65535

/-- RFC 5452 9.2: every port of the resolver's range is one the RFC allows. -/
theorem DnsPortRange.available (r : PortRange) (h : DnsPortRange r) (p : Nat) (hl : r.low ≤ p)
    (hh : p ≤ r.high) : DnsAvailablePort p := by
  unfold DnsPortRange at h; unfold DnsAvailablePort; omega

/-- RFC 6056 3.3.3: what F() and G() are computed from: "the local IP
address, remote IP address, remote port". -/
structure Destination where
  localAddress : Bytes
  remoteAddress : Bytes
  remotePort : Nat

/-- The destination as a message for `prf`, each address after its length. -/
def Destination.encode (d : Destination) : Bytes :=
  leBytes 1 d.localAddress.length ++ d.localAddress ++
    leBytes 1 d.remoteAddress.length ++ d.remoteAddress ++ leBytes 2 d.remotePort

/-- RFC 6056 3.3.3 and 3.3.4: F(local_IP, remote_IP, remote_port,
secret_key) and G(), keyed hashes of the destination giving 32-bit numbers:
the first 4 bytes of `prf` under the key. -/
def portHash (G : Generator) (key : Seed) (d : Destination) : Nat :=
  leNat ((prf G key d.encode).bytes.take 4)

/-- RFC 6056 3.3.1: from `next`, try up to `count` ports upward, wrapping
from `high` to `low`; the first suitable one. -/
def scanUp (r : PortRange) (suitable : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | c + 1, next =>
    if suitable next then some next
    else scanUp r suitable c (if next = r.high then r.low else next + 1)

section
variable (G : Generator)

/-- RFC 6056 3.3.1, Algorithm 1: a random first port, then upward. -/
noncomputable def alg1 (r : PortRange) (suitable : Nat → Bool) : Draw (Option Nat) := do
  let i ← drawBelow G r.count
  pure (scanUp r suitable r.count (r.low + i))

/-- RFC 6056 3.3.2, Algorithm 2: a random port for each of up to `count`
tries. -/
noncomputable def alg2 (r : PortRange) (suitable : Nat → Bool) : Nat → Draw (Option Nat)
  | 0 => pure none
  | c + 1 => do
    let i ← drawBelow G r.count
    if suitable (r.low + i) then pure (some (r.low + i)) else alg2 r suitable c

/-- RFC 6056 3.3.3, Algorithm 3: port = min_ephemeral + (next_ephemeral +
offset) % num_ephemeral, next_ephemeral incremented on each try. The
variables are 32-bit unsigned integers that wrap. -/
def alg3 (r : PortRange) (suitable : Nat → Bool) (offset : Nat) : Nat → Nat → Option Nat × Nat
  | 0, next => (none, next)
  | c + 1, next =>
    let port := r.low + (next + offset) % 2 ^ 32 % r.count
    let next' := (next + 1) % 2 ^ 32
    if suitable port then (some port, next') else alg3 r suitable offset c next'

/-- RFC 6056 3.3.4, Algorithm 4: as Algorithm 3 with `table[index]` (a short
integer, wrapping at 2^16) in place of next_ephemeral. -/
def alg4 (r : PortRange) (suitable : Nat → Bool) (offset : Nat) : Nat → Nat → Option Nat × Nat
  | 0, entry => (none, entry)
  | c + 1, entry =>
    let port := r.low + (offset + entry) % 2 ^ 32 % r.count
    let entry' := (entry + 1) % 2 ^ 16
    if suitable port then (some port, entry') else alg4 r suitable offset c entry'

/-- RFC 6056 3.3.4: "table[i] = random() % 65536" for each of the
`tableLength` entries, at creation: entry `i` is the two bytes of the
engine's keystream at `q + 2 i`, little-endian. -/
def alg4Table (seed : Seed) (q tableLength : Nat) : List Nat :=
  (List.range tableLength).map fun i => leNat (G.window seed (q + 2 * i) 2)

@[simp] theorem length_alg4Table (seed : Seed) (q n : Nat) : (alg4Table G seed q n).length = n := by
  simp [alg4Table]

/-- RFC 6056 3.3.5, Algorithm 5: next_ephemeral grows by a random increment
in 1..N on each try. -/
noncomputable def alg5 (r : PortRange) (suitable : Nat → Bool) (N : Nat) :
    Nat → Nat → Draw (Option Nat × Nat)
  | 0, next => pure (none, next)
  | c + 1, next => do
    let inc ← drawBelow G N
    let next' := (next + inc + 1) % 2 ^ 32
    let port := r.low + next' % r.count
    if suitable port then pure (some port, next') else alg5 r suitable N c next'

/-- RFC 6056 3.3.5: "next_ephemeral = random() % 65536" at creation: the two
bytes of the engine's keystream at `q`, little-endian. -/
def alg5Start (seed : Seed) (q : Nat) : Nat := leNat (G.window seed q 2)

end

/-- RFC 6056 3.3: the five algorithms, with their parameters. The keys and
hashes of Algorithms 3 and 4 are not parameters: the hashes are `portHash`
and the keys are drawn (`PortState.key1`, `PortState.key2`). -/
inductive PortAlgorithm where
  /-- Algorithm 1, simple port randomization. -/
  | simple
  /-- Algorithm 2, another simple port randomization. -/
  | redraw
  /-- Algorithm 3, simple hash-based selection. -/
  | hashed
  /-- Algorithm 4, double-hash selection, with TABLE_LENGTH. -/
  | doubleHashed (tableLength : Nat)
  /-- Algorithm 5, random increments: N. -/
  | randomIncrements (N : Nat)

/-- RFC 6056 5: what the system's configuration says about its list of
unavailable ports. Both are facts the world states when it builds the
engine; whether a list is "large" is the world's judgment. -/
structure PortConfig where
  /-- "support numerous applications resulting in large lists of unavailable
  ports". -/
  largeExclusionList : Bool
  /-- "use the IANA Registered Ports without modification" as the list of
  unavailable ports. -/
  ianaRegisteredExcluded : Bool

/-- RFC 6056 5: "Systems that support numerous applications resulting in
large lists of unavailable ports, or that use the IANA Registered Ports
without modification, MUST NOT use Algorithm 1." Other systems may. Algorithm
4 needs a table and Algorithm 5 a positive N. -/
def PortAlgorithm.Allowed (c : PortConfig) : PortAlgorithm → Prop
  | .simple => c.largeExclusionList = false ∧ c.ianaRegisteredExcluded = false
  | .redraw => True
  | .hashed => True
  | .doubleHashed tableLength => 0 < tableLength
  | .randomIncrements N => 0 < N

/-- RFC 5452 9.2: "an unpredictable source port". Algorithms 3, 4 and 5 give
ports that follow from the last port to the same destination (Algorithm 3
counts up by one, Algorithm 4 by one per table entry, Algorithm 5 by at most
N), so a resolver uses Algorithm 1 or 2, which draw every selection afresh. -/
def PortAlgorithm.Unpredictable : PortAlgorithm → Prop
  | .simple => True
  | .redraw => True
  | _ => False

/-- The engine-wide state of port selection: next_ephemeral (Algorithms 3
and 5), table[] (Algorithm 4), and the secret keys of Algorithms 3 and 4
(secret_key, secret_key1, secret_key2: `key1` keys F, `key2` keys G). -/
structure PortState where
  next : Nat
  table : List Nat
  key1 : Seed
  key2 : Seed

/-- RFC 6056 3.3 and 3.5: select a port with `alg` in range `r`; `suitable`
is check_suitable_port (a unique five-tuple and not a port held back for a
local service). Without a destination, Algorithms 3 and 4 fall back to
Algorithm 2 (3.5: "should consider using Algorithm 2"). `none` inside the
result is the RFC's ERROR. -/
noncomputable def selectPort (G : Generator) (alg : PortAlgorithm) (r : PortRange)
    (suitable : Nat → Bool) (d : Option Destination) (st : PortState) :
    Draw (Option Nat × PortState) :=
  match alg, d with
  | .simple, _ => do
    let p ← alg1 G r suitable
    pure (p, st)
  | .redraw, _ => do
    let p ← alg2 G r suitable r.count
    pure (p, st)
  | .hashed, some d =>
    let result := alg3 r suitable (portHash G st.key1 d) r.count st.next
    pure (result.1, { st with next := result.2 })
  | .doubleHashed tableLength, some d =>
    let index := portHash G st.key2 d % tableLength
    let result := alg4 r suitable (portHash G st.key1 d) r.count (st.table.getD index 0)
    pure (result.1, { st with table := st.table.set index result.2 })
  | .randomIncrements N, _ => do
    let result ← alg5 G r suitable N r.count st.next
    pure (result.1, { st with next := result.2 })
  | .hashed, none => do
    let p ← alg2 G r suitable r.count
    pure (p, st)
  | .doubleHashed _, none => do
    let p ← alg2 G r suitable r.count
    pure (p, st)

theorem PortRange.mem_of_mod (r : PortRange) (x : Nat) :
    r.low ≤ r.low + x % r.count ∧ r.low + x % r.count ≤ r.high := by
  have := Nat.mod_lt x r.count_pos
  unfold PortRange.count at this ⊢
  have := r.low_le
  omega

theorem scanUp_sound (r : PortRange) (suitable : Nat → Bool) (c next p : Nat)
    (hn : r.low ≤ next ∧ next ≤ r.high) (h : scanUp r suitable c next = some p) :
    suitable p = true ∧ r.low ≤ p ∧ p ≤ r.high := by
  induction c generalizing next with
  | zero => simp [scanUp] at h
  | succ c ih =>
    simp only [scanUp] at h
    split_ifs at h with hs hh
    · simp only [Option.some.injEq] at h; subst h; exact ⟨hs, hn⟩
    · exact ih _ ⟨le_rfl, r.low_le⟩ h
    · exact ih _ (by omega) h

theorem alg3_sound (r : PortRange) (suitable : Nat → Bool) (offset c next p n : Nat)
    (h : alg3 r suitable offset c next = (some p, n)) :
    suitable p = true ∧ r.low ≤ p ∧ p ≤ r.high := by
  induction c generalizing next with
  | zero => simp [alg3] at h
  | succ c ih =>
    simp only [alg3] at h
    split_ifs at h with hs
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      rw [← h.1]; exact ⟨hs, r.mem_of_mod _⟩
    · exact ih _ h

theorem alg4_sound (r : PortRange) (suitable : Nat → Bool) (offset c entry p n : Nat)
    (h : alg4 r suitable offset c entry = (some p, n)) :
    suitable p = true ∧ r.low ≤ p ∧ p ≤ r.high := by
  induction c generalizing entry with
  | zero => simp [alg4] at h
  | succ c ih =>
    simp only [alg4] at h
    split_ifs at h with hs
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      rw [← h.1]; exact ⟨hs, r.mem_of_mod _⟩
    · exact ih _ h

section
variable (G : Generator)

theorem uniform_range (r : PortRange) (s : Stream) (i : Nat) (s' : Stream)
    (h : drawBelow G r.count s = some (i, s')) : r.low ≤ r.low + i ∧ r.low + i ≤ r.high := by
  have := randomBelow_lt G s r.count i s' r.count_pos h
  unfold PortRange.count at this
  have := r.low_le
  omega

theorem alg1_sound (r : PortRange) (suitable : Nat → Bool) (s : Stream) (p : Nat) (s' : Stream)
    (h : alg1 G r suitable s = some (some p, s')) :
    suitable p = true ∧ r.low ≤ p ∧ p ≤ r.high := by
  simp only [alg1, bind, StateT.bind, Option.bind_eq_some_iff, pure, StateT.pure] at h
  obtain ⟨⟨i, t⟩, hi, he⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  exact scanUp_sound r suitable _ _ p (uniform_range G r s i t hi) he.1

theorem alg2_sound (r : PortRange) (suitable : Nat → Bool) (c : Nat) (s : Stream) (p : Nat)
    (s' : Stream) (h : alg2 G r suitable c s = some (some p, s')) :
    suitable p = true ∧ r.low ≤ p ∧ p ≤ r.high := by
  induction c generalizing s with
  | zero => simp [alg2, pure, StateT.pure] at h
  | succ c ih =>
    simp only [alg2, bind, StateT.bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨i, t⟩, hi, he⟩ := h
    split_ifs at he with hs
    · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact ⟨hs, uniform_range G r s i t hi⟩
    · exact ih t he

theorem alg5_sound (r : PortRange) (suitable : Nat → Bool) (N c next : Nat) (s : Stream)
    (p n : Nat) (s' : Stream) (h : alg5 G r suitable N c next s = some ((some p, n), s')) :
    suitable p = true ∧ r.low ≤ p ∧ p ≤ r.high := by
  induction c generalizing next s with
  | zero => simp [alg5, pure, StateT.pure] at h
  | succ c ih =>
    simp only [alg5, bind, StateT.bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨i, t⟩, -, he⟩ := h
    split_ifs at he with hs
    · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨⟨rfl, -⟩, -⟩ := he
      exact ⟨hs, r.mem_of_mod _⟩
    · exact ih _ t he

/-- RFC 6056 2.2: a selected port passed check_suitable_port and lies in the
configured range. Five-tuple uniqueness additionally requires the engine's
`PortObligations.suitable_unique`. -/
theorem selectPort_sound (alg : PortAlgorithm) (r : PortRange) (suitable : Nat → Bool)
    (d : Option Destination) (st : PortState) (s : Stream) (p : Nat) (st' : PortState)
    (s' : Stream) (h : selectPort G alg r suitable d st s = some ((some p, st'), s')) :
    suitable p = true ∧ r.low ≤ p ∧ p ≤ r.high := by
  have h2 : ∀ (t : Stream) (t' : Stream),
      (do let p ← alg2 G r suitable r.count; pure (p, st) : Draw (Option Nat × PortState)) t =
        some ((some p, st'), t') → suitable p = true ∧ r.low ≤ p ∧ p ≤ r.high := by
    intro t t' ht
    simp only [bind, StateT.bind, Option.bind_eq_some_iff, pure, StateT.pure] at ht
    obtain ⟨⟨q, u⟩, hq, he⟩ := ht
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨rfl, -⟩, rfl⟩ := he
    exact alg2_sound G r suitable _ t p _ hq
  cases alg with
  | simple =>
    simp only [selectPort, bind, StateT.bind, Option.bind_eq_some_iff, pure, StateT.pure] at h
    obtain ⟨⟨q, u⟩, hq, he⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨rfl, -⟩, rfl⟩ := he
    exact alg1_sound G r suitable s p _ hq
  | redraw => exact h2 s s' h
  | hashed =>
    cases d with
    | none => exact h2 s s' h
    | some d =>
      simp only [selectPort, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨hp, -⟩, -⟩ := h
      exact alg3_sound r suitable _ _ _ p _ (Prod.ext hp rfl)
  | doubleHashed tableLength =>
    cases d with
    | none => exact h2 s s' h
    | some d =>
      simp only [selectPort, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨hp, -⟩, -⟩ := h
      exact alg4_sound r suitable _ _ _ p _ (Prod.ext hp rfl)
  | randomIncrements N =>
    simp only [selectPort, bind, StateT.bind, Option.bind_eq_some_iff, pure, StateT.pure] at h
    obtain ⟨⟨⟨q, n⟩, u⟩, hq, he⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨rfl, -⟩, rfl⟩ := he
    exact alg5_sound G r suitable N _ _ s p n _ hq

/-- RFC 6056 3.3: selection keeps the keys, and keeps Algorithm 4's table at
its length, so `table[index]` always names an entry. -/
theorem selectPort_state (alg : PortAlgorithm) (r : PortRange) (suitable : Nat → Bool)
    (d : Option Destination) (st : PortState) (s : Stream) (res : Option Nat) (st' : PortState)
    (s' : Stream) (h : selectPort G alg r suitable d st s = some ((res, st'), s')) :
    st'.key1 = st.key1 ∧ st'.key2 = st.key2 ∧ st'.table.length = st.table.length := by
  cases alg <;> cases d <;>
    simp only [selectPort, bind, StateT.bind, Option.bind_eq_some_iff, pure, StateT.pure,
      Option.some.injEq, Prod.mk.injEq] at h <;>
    first
    | (obtain ⟨⟨_, rfl⟩, -⟩ := h; simp)
    | (obtain ⟨_, -, ⟨_, rfl⟩, -⟩ := h; simp)

end

/-! ## QUIC (RFC 9000) -/

section
variable (G : Generator)

/-- RFC 9000 5.1: a new connection ID of `len` bytes, every byte drawn, so it
carries nothing an observer could correlate; drawn again while it equals one
already issued on the connection ("the same connection ID MUST NOT be issued
more than once on the same connection"). -/
noncomputable def issueConnectionId (issued : List Bytes) (len : Nat) : Draw Bytes :=
  drawFresh G issued len

/-- RFC 9000 5.1.1 and 10.3.2: issuing a connection ID under the endpoint's
limit `capacity` on the IDs a new one must differ from ("An endpoint MAY
limit the total number of connection IDs issued for each connection to avoid
the risk of running out of connection IDs; see Section 10.3.2"). While fewer
than `capacity` IDs are in `avoid`, it is `issueConnectionId`. At the limit
the endpoint issues none: `none`, a refusal, not a draw that runs forever. -/
noncomputable def issueConnectionIdWithin (capacity : Nat) (avoid : List Bytes) (len : Nat) :
    Draw Bytes := fun s =>
  if avoid.length < capacity then issueConnectionId G avoid len s else none

/-- An ID issued under the limit is drawn as `issueConnectionId` draws it, so
it is not in `avoid`. -/
theorem issueConnectionIdWithin_some (capacity : Nat) (avoid : List Bytes) (len : Nat) (s : Stream)
    (v : Bytes) (s' : Stream) (h : issueConnectionIdWithin G capacity avoid len s = some (v, s')) :
    avoid.length < capacity ∧ issueConnectionId G avoid len s = some (v, s') := by
  unfold issueConnectionIdWithin at h
  split_ifs at h with hc
  exact ⟨hc, h⟩

/-- RFC 9000 19.15 and 17.2: an issued connection ID is 1 to 20 bytes. -/
def CidLength (len : Nat) : Prop := 1 ≤ len ∧ len ≤ 20

/-- RFC 9000 7.2: a client's first Destination Connection ID: "an
unpredictable value. This Destination Connection ID MUST be at least 8 bytes
in length." -/
def initialDcid (len : Nat) : Draw Bytes := drawBytes G len

/-- RFC 9000 7.2 and 17.2: the first Destination Connection ID is 8 to 20
bytes. -/
def InitialDcidLength (len : Nat) : Prop := 8 ≤ len ∧ len ≤ 20

/-- RFC 9000 8.2.1: "The endpoint MUST use unpredictable data in every
PATH_CHALLENGE frame": 8 drawn bytes per frame. -/
def pathChallengeData : Draw Bytes := drawBytes G 8

/-- RFC 9000 8.1.4: "An address validation token MUST be difficult to guess.
Including a random value with at least 128 bits of entropy in the token
would be sufficient": the token's random part. -/
def tokenNonce (len : Nat) : Draw Bytes := drawBytes G len

/-- RFC 9000 8.1.4: the random part is at least 16 bytes. -/
def TokenNonceLength (len : Nat) : Prop := 16 ≤ len

/-- RFC 9000 10.3: the Unpredictable Bits of a Stateless Reset, which
"SHOULD be indistinguishable from random". -/
def resetFiller (len : Nat) : Draw Bytes := drawBytes G len

/-- RFC 9000 10.3.2: how stateless reset tokens are made, a choice: a random
token per connection ID ("randomly generate a secret for every connection"),
or a pseudorandom function of a static key and the connection ID, "truncated
to 16 bytes". The function is `prf`; the static key is an engine-wide draw
(`Secret.resetKey`). -/
inductive ResetTokenSource where
  | random
  | keyed

/-- RFC 9000 10.3.2: the static-key design "MUST either use the same
connection ID length for all connections or encode the length of the
connection ID such that it can be recovered without state. In addition, it
cannot provide a zero-length connection ID." This spec picks the same
length: every connection ID the endpoint issues is `cidLength` bytes, one
engine-wide value (`QuicEndpointImplementation.cidLength`), and it is not zero.
Encoding the length inside the connection ID is left out: it would make
some bytes of the ID not drawn, against `issueConnectionId`. -/
def ResetTokenSource.CidRule (src : ResetTokenSource) (cidLength : Nat) : Prop :=
  match src with
  | .random => True
  | .keyed => 0 < cidLength

/-- RFC 9000 10.3 and 10.3.2: "The stateless reset token MUST be difficult to
guess"; "a 16-byte value". Random: 16 bytes drawn from the connection's
stream. Keyed: `prf` under the static key `key`, truncated to 16 bytes. -/
def resetToken (src : ResetTokenSource) (key : Seed) (cid : Bytes) : Draw Bytes :=
  match src with
  | .random => drawBytes G 16
  | .keyed => pure ((prf G key cid).bytes.take 16)

/-- RFC 9000 10.3: a stateless reset token is 16 bytes, either way. -/
theorem resetToken_length (src : ResetTokenSource) (key : Seed) (cid : Bytes) (s : Stream) (t : Bytes)
    (s' : Stream) (h : resetToken G src key cid s = some (t, s')) : t.length = 16 := by
  cases src with
  | random =>
    simp only [resetToken, drawBytes, fill, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | keyed =>
    simp only [resetToken, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp [(prf G key cid).length_eq]

/-- RFC 9000 17.4: disable the spin bit "for a random selection of at least
one in every 16 network paths, or for one in every 16 connection IDs": the
denominator is at most 16. -/
def SpinDenominator (d : Nat) : Prop := 1 ≤ d ∧ d ≤ 16

/-- RFC 9000 17.4: disabled with probability 1/d for this path or
connection ID. -/
noncomputable def spinDisabled (d : Nat) : Draw Bool := do
  let v ← drawBelow G d
  pure (v = 0)

/-- RFC 9000 17.4: "It is RECOMMENDED that endpoints set the spin bit to a
random value": the low bit of one drawn byte. -/
def spinValue : Draw Bool := do
  let b ← drawBytes G 1
  pure ((b.headD (byte 0)).val % 2 = 1)

end

/-! ## TLS 1.3 (RFC 8446) -/

section
variable (G : Generator)

/-- RFC 8446 4.1.2: draw the client's random once per connection. The client
retains this value for the second ClientHello after a HelloRetryRequest. -/
def clientRandom : Draw Bytes := drawBytes G 32

/-- RFC 8446 4.1.2: in compatibility mode without a pre-TLS 1.3 session,
draw a new unpredictable 32-byte session ID once per connection. Reuse it
in the second ClientHello after a HelloRetryRequest. -/
def legacySessionId : Draw Bytes := drawBytes G 32

/-- RFC 8446 4.1.3: a value that overwrites "the last 8 bytes" of
ServerHello.random: exactly 8 bytes. -/
structure DowngradeSentinel where
  bytes : Bytes
  length_eq : bytes.length = 8

/-- RFC 8446 4.1.3: ServerHello.random is 32 drawn bytes, from the server's
own stream, so "generated independently of the ClientHello.random". When
negotiating TLS 1.2 or below, "the last 8 bytes MUST be overwritten" with
`sentinel` (the TLS spec's value); "the remaining bytes MUST be random". -/
def serverRandom (sentinel : Option DowngradeSentinel) : Draw Bytes := do
  let r ← drawBytes G 32
  pure (match sentinel with
    | none => r
    | some s => r.take 24 ++ s.bytes)

/-- RFC 8446 4.1.3: ServerHello.random is 32 bytes; only the last 8 are
overwritten, and they are the sentinel; the first 24 are always the drawn
bytes. -/
theorem serverRandom_spec (sentinel : Option DowngradeSentinel) (s : Stream) (r : Bytes) (s' : Stream)
    (h : serverRandom G sentinel s = some (r, s')) :
    r.length = 32 ∧ r.take 24 = (fill G s 32).1.take 24 ∧ s' = s.skip 32 ∧
      ∀ x, sentinel = some x → r.drop 24 = x.bytes := by
  simp only [serverRandom, drawBytes, bind, StateT.bind, Option.bind_eq_some_iff, pure,
    StateT.pure] at h
  obtain ⟨⟨b, t⟩, hb, he⟩ := h
  simp only [Option.some.injEq] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨rfl, rfl⟩ := he
  cases sentinel with
  | none => exact ⟨by simp, rfl, rfl, by simp⟩
  | some x =>
    have hx := x.length_eq
    refine ⟨by simp [hx], by simp [fill], rfl, ?_⟩
    intro y hy
    simp only [Option.some.injEq] at hy
    subst hy
    simp

/-- RFC 8446 4.6.1: "ticket_age_add: A securely generated, random 32-bit
value ... The server MUST generate a fresh value for each ticket". -/
def ticketAgeAdd : Draw Nat := do
  let b ← drawBytes G 4
  pure (leNat b)

/-- RFC 8446 4.3.2: a certificate_request_context for post-handshake
authentication: "MUST be unique within the scope of this connection" and
"SHOULD make the context unpredictable"; `used` holds the contexts of the
connection so far. -/
noncomputable def certificateRequestContext (used : List Bytes) (len : Nat) : Draw Bytes :=
  drawFresh G used len

/-- RFC 8446 4.3.2: `opaque certificate_request_context<0..2^8-1>`, so at
most 255 bytes; a post-handshake context must differ from every earlier one,
which an empty context cannot do twice, so at least 1 byte. -/
def CertificateRequestContextLength (len : Nat) : Prop := 1 ≤ len ∧ len ≤ 255

end

/-! ## RFC test vectors and examples -/

namespace Examples

/-- The all-zero seed of RFC 8439 A.1 test vectors 1 and 2. -/
def zeroSeed : Seed := ⟨List.replicate 32 (byte 0), by simp⟩

/-- RFC 8439 A.1, test vector 1 (block counter 0). -/
def vector1 : List Nat :=
  [0x76, 0xb8, 0xe0, 0xad, 0xa0, 0xf1, 0x3d, 0x90, 0x40, 0x5d, 0x6a, 0xe5, 0x53, 0x86, 0xbd, 0x28,
   0xbd, 0xd2, 0x19, 0xb8, 0xa0, 0x8d, 0xed, 0x1a, 0xa8, 0x36, 0xef, 0xcc, 0x8b, 0x77, 0x0d, 0xc7,
   0xda, 0x41, 0x59, 0x7c, 0x51, 0x57, 0x48, 0x8d, 0x77, 0x24, 0xe0, 0x3f, 0xb8, 0xd8, 0x4a, 0x37,
   0x6a, 0x43, 0xb8, 0xf4, 0x15, 0x18, 0xa1, 0x1c, 0xc3, 0x87, 0xb6, 0x69, 0xb2, 0xee, 0x65, 0x86]

/-- RFC 8439 A.1, test vector 2 (block counter 1). -/
def vector2 : List Nat :=
  [0x9f, 0x07, 0xe7, 0xbe, 0x55, 0x51, 0x38, 0x7a, 0x98, 0xba, 0x97, 0x7c, 0x73, 0x2d, 0x08, 0x0d,
   0xcb, 0x0f, 0x29, 0xa0, 0x48, 0xe3, 0x65, 0x69, 0x12, 0xc6, 0x53, 0x3e, 0x32, 0xee, 0x7a, 0xed,
   0x29, 0xb7, 0x21, 0x76, 0x9c, 0xe6, 0x4e, 0x43, 0xd5, 0x71, 0x33, 0xb0, 0x74, 0xd8, 0x39, 0xd5,
   0x31, 0xed, 0x1f, 0x28, 0x51, 0x0a, 0xfb, 0x45, 0xac, 0xe1, 0x0a, 0x1f, 0x4b, 0x79, 0x4d, 0x6f]

/-- The default stream from the zero seed is the RFC 8439 keystream: its
first bytes are test vector 1. (Each checked byte recomputes its block in
the kernel, so the checks below take a few bytes each.) -/
example : (fill Generator.chacha20 (Stream.new zeroSeed) 4).1.map (·.val) = vector1.take 4 := by
  decide +kernel

/-- Bytes 62 to 65 cross from block 0 (test vector 1) into block 1 (test
vector 2). -/
example : (fill Generator.chacha20 ((Stream.new zeroSeed).skip 62) 4).1.map (·.val) =
    vector1.drop 62 ++ vector2.take 2 := by
  decide +kernel

/-- A fork's child is seeded with the parent's first 32 bytes, and the parent
then gives bytes 32 onward. -/
example : ((fork Generator.chacha20 (Stream.new zeroSeed)).1.seed.bytes.take 2).map (·.val) =
    vector1.take 2 := by
  decide +kernel
example : (fill Generator.chacha20 (fork Generator.chacha20 (Stream.new zeroSeed)).2 2).1.map (·.val) =
    (vector1.drop 32).take 2 := by
  decide +kernel

/-- `random_u64` on the zero seed reads 76 b8 e0 ad a0 f1 3d 90 little-endian. -/
example : (randomU64 Generator.chacha20 (Stream.new zeroSeed)).1 = 0x903df1a0ade0b876 := by
  decide +kernel

/-- RFC 5452 9.2: the first query ID from the zero seed is bytes 76 b8,
little-endian. -/
example : (queryId Generator.chacha20 (Stream.new zeroSeed)).map Prod.fst = some 0xb876 := by
  simp only [queryId, drawBytes, bind, StateT.bind, Option.bind, pure, StateT.pure, Option.map]
  decide +kernel

/-- A query ID made by incrementing a counter is not the spec's ID: the
second ID from the zero seed is bytes e0 ad, not 0xb876 + 1. -/
example : (fill Generator.chacha20 ((Stream.new zeroSeed).skip 2) 2).1.map (·.val) ≠ [0x77, 0xb8] := by
  decide +kernel

/-- RFC 9293 3.4.1: on a world clock of one tick per microsecond, the
4-microsecond clock reads 250 at 1000 ticks, and wraps after 2^32 counts
("it cycles approximately every 4.55 hours"). On a nanosecond world clock it
reads the same at 1000000 ticks; on a millisecond clock it moves by 250 per
tick. -/
example : isnClock 250000 1000000 1000 = 250 := by decide
example : isnClock 250000 1000000 (4 * 2 ^ 32 + 8) = 2 := by decide
example : isnClock 250000 1000000000 1000000 = 250 := by decide
example : isnClock 250000 1000 1 = 250 := by decide

/-- RFC 9293 3.4.1 with Fictionet's rate policy: four microseconds per count
and the chosen cap are allowed. A millisecond counter is too slow; a
gigahertz counter exceeds the policy cap, not an RFC upper bound. -/
example : IsnRate 250000 ∧ IsnRate (2 ^ 18) := by unfold IsnRate; decide
example : 2 ^ 32 / 2 ^ 18 = 16384 ∧ 455 * 36 ≤ 16384 ∧ 16384 < 456 * 36 := by decide
example : ¬ IsnRate 1000 ∧ ¬ IsnRate 1000000000 := by unfold IsnRate; decide

/-- RFC 9293 3.4.1: at 250000 a second, 2^32 counts are about 4.77 hours,
between 4 and 5 hours. -/
example : 4 * 3600 * 1000000 < 4 * 2 ^ 32 ∧ 4 * 2 ^ 32 < 5 * 3600 * 1000000 := by decide

/-- RFC 9293 3.4.1 (MUST-9): F() depends on the key. With the default
generator, the same socket pair gives different F() under the zero key and
under a key with one changed byte, and different pairs give different F()
under one key. (`#guard` evaluates; the cascade is too deep for the kernel's
evaluator.) -/
def pairA : SocketPair := ⟨[10, 0, 0, 1].map byte, 49152, [10, 0, 0, 2].map byte, 80⟩
def pairB : SocketPair := ⟨[10, 0, 0, 1].map byte, 49153, [10, 0, 0, 2].map byte, 80⟩
def oneSeed : Seed := ⟨byte 1 :: List.replicate 31 (byte 0), by simp⟩
#guard isnHash Generator.chacha20 zeroSeed pairA != isnHash Generator.chacha20 oneSeed pairA
#guard isnHash Generator.chacha20 zeroSeed pairA != isnHash Generator.chacha20 zeroSeed pairB

/-- The cascade on an empty message under the zero key is the first 32 bytes
of RFC 8439 A.1 test vector 1's block for counter 0 (the length prefix is
eight zero bytes, the number 0), so `prf` runs the generator as specified. -/
example : ((prf Generator.chacha20 zeroSeed []).bytes.take 2).map (·.val) = vector1.take 2 := by
  decide +kernel

/-- RFC 9293 3.4.1: with F giving the pair `2^32 - 1` more than the clock,
the ISN wraps. -/
example (G : Generator) (key : Seed) (p : SocketPair) (h : isnHash G key p = 2 ^ 32 - 1) :
    isn G 250000 1000000 key 1000 p = 249 := by
  simp [isn, h, isnClock]

/-- RFC 6056 3.3.3: Algorithm 3 with every port suitable gives
min_ephemeral + (next_ephemeral + offset) % num_ephemeral and moves
next_ephemeral on by one. -/
example : alg3 ⟨1024, 1031, by decide, by decide⟩ (fun _ => true) 70000 8 5 =
    (some (1024 + 70005 % 8), 6) := by decide

/-- RFC 6056 3.3.3: unsuitable ports are skipped in order. -/
example : alg3 ⟨1024, 1027, by decide, by decide⟩ (fun p => p != 1024 && p != 1025) 0 4 0 =
    (some 1026, 3) := by decide

/-- RFC 6056 3.3.1: the upward scan wraps from max_ephemeral to
min_ephemeral, and reports ERROR when no port is suitable. -/
example : scanUp ⟨1024, 1027, by decide, by decide⟩ (fun p => p == 1024) 4 1026 = some 1024 := by
  decide
example : scanUp ⟨1024, 1027, by decide, by decide⟩ (fun _ => false) 4 1026 = none := by decide

/-- RFC 6056 5: Algorithm 1 is not allowed with a large list of unavailable
ports, nor with the IANA Registered Ports as the list; otherwise it is. -/
example : ¬ PortAlgorithm.Allowed ⟨true, false⟩ .simple := by simp [PortAlgorithm.Allowed]
example : ¬ PortAlgorithm.Allowed ⟨false, true⟩ .simple := by simp [PortAlgorithm.Allowed]
example : PortAlgorithm.Allowed ⟨false, false⟩ .simple := by simp [PortAlgorithm.Allowed]

/-- RFC 5452 9.2: Algorithm 3 is not unpredictable enough for a resolver. -/
example : ¬ PortAlgorithm.Unpredictable .hashed := fun h => h

/-- RFC 5452 9.2: a resolver may not shrink its range to 1024-2047. -/
example : ¬ DnsPortRange ⟨1024, 2047, by decide, by decide⟩ := by simp [DnsPortRange]

/-- RFC 5452 9.2: 53 and 1024 and above are available; 54-1023 are not. -/
example : DnsAvailablePort 53 ∧ DnsAvailablePort 1024 ∧ ¬ DnsAvailablePort 54 ∧ ¬ DnsAvailablePort 1023 := by
  unfold DnsAvailablePort; decide

/-- RFC 6056 3.3.4: entry `i` of Algorithm 4's table is keystream bytes
`2 i` and `2 i + 1`: from the zero seed, entry 1 is e0 ad little-endian. -/
example : alg4Table Generator.chacha20 zeroSeed 0 2 = [0xb876, 0xade0] := by
  decide +kernel

/-- RFC 8446 4.3.2: an empty certificate_request_context cannot be unique
twice, and 256 bytes do not fit the length byte. -/
example : ¬ CertificateRequestContextLength 0 ∧ ¬ CertificateRequestContextLength 256 := by simp [CertificateRequestContextLength]

/-- RFC 9000 7.2: a 4-byte first Destination Connection ID is too short. -/
example : ¬ InitialDcidLength 4 := by unfold InitialDcidLength; decide

/-- RFC 9000 17.4: disabling for one in 32 paths is not enough. -/
example : ¬ SpinDenominator 32 := by unfold SpinDenominator; decide

/-- RFC 8446 4.1.3: negotiating TLS 1.2, the last 8 bytes of the server
random are 44 4F 57 4E 47 52 44 01 ("DOWNGRD" and 01); the first bytes are
the drawn ones. -/
def downgrade12 : DowngradeSentinel := ⟨[0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x01].map byte, rfl⟩
example : (serverRandom Generator.chacha20 (some downgrade12)
    (Stream.new zeroSeed)).map (fun r => (r.1.drop 24).map (·.val)) =
      some [0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x01] := by
  simp only [serverRandom, drawBytes, bind, StateT.bind, Option.bind, pure, StateT.pure, Option.map,
    downgrade12]
  decide +kernel
example : (serverRandom Generator.chacha20 (some downgrade12)
    (Stream.new zeroSeed)).map (fun r => (r.1.take 2).map (·.val)) = some (vector1.take 2) := by
  simp only [serverRandom, drawBytes, bind, StateT.bind, Option.bind, pure, StateT.pure, Option.map]
  decide +kernel

end Examples

/-! ## Obligations of core's stream -/

/-- Core's stream, as an implementation presents it: its states, the stream
each state stands for (`view`, a conversion), and the Rust API. Results are
`none` when the call does not return. -/
structure StreamImplementation where
  Machine : Type
  view : Machine → Stream
  new : Seed → Machine
  clone : Machine → Machine
  fill : Machine → Nat → Option (Bytes × Machine)
  randomU32 : Machine → Option (Nat × Machine)
  randomU64 : Machine → Option (Nat × Machine)
  randomF64Bits : Machine → Option (Nat × Machine)
  randomBelow : Machine → Nat → Option (Nat × Machine)
  fork : Machine → Option (Machine × Machine)
  eq : Machine → Machine → Bool

/-- The states reachable through the API from `new`. -/
inductive StreamImplementation.Reachable (i : StreamImplementation) : i.Machine → Prop
  | new (seed : Seed) : Reachable i (i.new seed)
  | clone {m : i.Machine} : Reachable i m → Reachable i (i.clone m)
  | fill {m m' : i.Machine} {n : Nat} {b : Bytes} :
      Reachable i m → i.fill m n = some (b, m') → Reachable i m'
  | randomU32 {m m' : i.Machine} {v : Nat} : Reachable i m → i.randomU32 m = some (v, m') → Reachable i m'
  | randomU64 {m m' : i.Machine} {v : Nat} : Reachable i m → i.randomU64 m = some (v, m') → Reachable i m'
  | randomF64Bits {m m' : i.Machine} {v : Nat} : Reachable i m → i.randomF64Bits m = some (v, m') → Reachable i m'
  | randomBelow {m m' : i.Machine} {bound v : Nat} :
      Reachable i m → i.randomBelow m bound = some (v, m') → Reachable i m'
  | forkChild {m c m' : i.Machine} : Reachable i m → i.fork m = some (c, m') → Reachable i c
  | forkParent {m c m' : i.Machine} : Reachable i m → i.fork m = some (c, m') → Reachable i m'

/-- A call that draws `n` bytes from `s` and gives `a`: when the bytes fit in
the keystream it returns `a` and a state that stands for `s` advanced by
`n`; when they do not, it does not return. -/
def Consumes {M α : Type} (view : M → Stream) (call : Option (α × M)) (s : Stream) (n : Nat)
    (a : α) : Prop :=
  if s.pos + n ≤ keystreamLength then ∃ m', call = some (a, m') ∧ view m' = s.skip n
  else call = none

/-- What core's stream must prove, for every generator it is given (the
generator is a parameter of the Rust type, proved over any implementation
of it). Each field is one obligation, about reachable states. -/
structure StreamObligations (G : Generator) (i : StreamImplementation) : Prop where
  /-- `Stream::new` is the stream at position zero of the seed. -/
  new_view : ∀ seed, i.view (i.new seed) = Stream.new seed
  /-- `clone` is the same stream. -/
  clone_view : ∀ m, i.Reachable m → i.view (i.clone m) = i.view m
  /-- `fill` draws `fill G`, for every length a slice can have here. -/
  fill_spec : ∀ n, n < 2 ^ 32 → ∀ m, i.Reachable m →
    Consumes i.view (i.fill m n) (i.view m) n (fill G (i.view m) n).1
  /-- `random_u32`. -/
  randomU32_spec : ∀ m, i.Reachable m → Consumes i.view (i.randomU32 m) (i.view m) 4 (randomU32 G (i.view m)).1
  /-- `random_u64`. -/
  randomU64_spec : ∀ m, i.Reachable m → Consumes i.view (i.randomU64 m) (i.view m) 8 (randomU64 G (i.view m)).1
  /-- `random_f64_bits`. -/
  randomF64Bits_spec : ∀ m, i.Reachable m → Consumes i.view (i.randomF64Bits m) (i.view m) 8 (randomF64Bits G (i.view m)).1
  /-- `random_below`, for every 64-bit bound: the spec's value when the loop
  ends inside the keystream, and no return when it does not end there. -/
  randomBelow_spec : ∀ bound, bound < 2 ^ 64 → ∀ m, i.Reachable m →
    match randomBelow G (i.view m) bound with
    | some (v, s') =>
      if s'.pos ≤ keystreamLength then ∃ m', i.randomBelow m bound = some (v, m') ∧ i.view m' = s'
      else i.randomBelow m bound = none
    | none => i.randomBelow m bound = none
  /-- `Stream::fork`: the child and the parent advanced by 32, or no return
  when 32 bytes do not fit. -/
  fork_spec : ∀ m, i.Reachable m →
    if (i.view m).pos + 32 ≤ keystreamLength then
      ∃ c m', i.fork m = some (c, m') ∧ i.view c = (fork G (i.view m)).1 ∧
        i.view m' = (fork G (i.view m)).2
    else i.fork m = none
  /-- Equal streams have the same bytes left to draw. -/
  eq_sound : ∀ m n, i.Reachable m → i.Reachable n → i.eq m n = true →
    Stream.Same G (i.view m) (i.view n)
  /-- A stream equals any state that stands for the same stream. -/
  eq_complete : ∀ m n, i.Reachable m → i.Reachable n → i.view m = i.view n → i.eq m n = true

/-! ## Obligations of engines that draw

An engine proves `Separate` once and gives it as the `separate` field of
each role it plays: `IsnObligations` (TCP), `PortObligations` (any transport that picks
ephemeral ports), `ResolverObligations` (a DNS resolver),
`QuicEndpointObligations` with `QuicClientObligations` or `QuicServerObligations`,
and `TlsClientObligations` or `TlsServerObligations`. Every field of a role
is required: a role has no optional draws. The protocol spec that imports
this one states, in its message rules, that the value the engine puts on
the wire is the output of the role's function. PATH_CHALLENGE data is
`pathChallengeData`. ClientHello.random and legacy_session_id are drawn
once per connection with `clientRandom` and `legacySessionId`, then retained
unchanged after HelloRetryRequest (RFC 8446 4.1.2); the second ClientHello
does not call either draw again. Every outgoing DNS UDP attempt, including
a retry, must be represented by `ResolverImplementation.querySent` with
its actual wire ID, source port and destination. -/

/-- Engine-wide secrets, each a window of the engine's keystream. -/
inductive Secret where
  /-- RFC 9293 3.4.1 and RFC 6528 3: the ISN key, secretkey. -/
  | isnKey
  /-- RFC 6056 3.3.3 and 3.3.4: secret_key of Algorithm 3, secret_key1 of
  Algorithm 4. -/
  | portKey₁
  /-- RFC 6056 3.3.4: secret_key2 of Algorithm 4. -/
  | portKey₂
  /-- RFC 6056 3.3.4: the initial table of `n` entries. -/
  | portTable (n : Nat)
  /-- RFC 6056 3.3.5: the initial next_ephemeral. -/
  | portStart
  /-- RFC 9000 10.3.2: the static key of keyed stateless reset tokens. -/
  | resetKey

/-- How many keystream bytes a secret takes: 32 for a key (RFC 6528 4:
"Key lengths of 128 bits should be adequate"; a key here is a generator
seed), 2 per table entry and 2 for next_ephemeral ("random() % 65536"). -/
def Secret.length : Secret → Nat
  | .portTable n => 2 * n
  | .portStart => 2
  | _ => 32

/-- What a window of the engine's keystream is for: the fork that seeds the
stream of connection row `k` (32 bytes), or a secret. -/
inductive WindowUse (Key : Type) where
  | row (k : Key)
  | secret (s : Secret)

/-- The length of a window. -/
def WindowUse.length {Key : Type} : WindowUse Key → Nat
  | .row _ => 32
  | .secret s => s.length

/-- Windows `[p, p + a)` and `[q, q + b)` of one keystream share no byte. -/
def Apart (p a q b : Nat) : Prop := p + a ≤ q ∨ q + b ≤ p

/-- An engine as it presents its randomness: its states, its transitions,
the engine's own stream, the stream of each live connection row, and where
in the engine's keystream each row's fork and each secret was taken
(`window`, an abstraction the engine defines over its state). -/
structure Engine where
  State : Type
  Key : Type
  create : Seed → State
  Next : State → State → Prop
  stream : State → Stream
  row : State → Key → Option Stream
  window : State → WindowUse Key → Option Nat

/-- The states an engine created from `seed` reaches. -/
inductive Engine.Reachable (E : Engine) (seed : Seed) : E.State → Prop
  | create : Reachable E seed (E.create seed)
  | next {e e' : E.State} : Reachable E seed e → E.Next e e' → Reachable E seed e'

/-- The INTERFACE rule: each row's stream is a separate fork of the engine's
stream, and no keystream byte serves two purposes. The engine's stream is
the creation seed and only moves forward; a row's stream is seeded by the 32
bytes of its window, and a row has a window exactly while it is live; every
window lies behind the engine's position and shares no byte with another; a
window a transition hands out is new, past every byte used before; and a
row's stream does not move back. A row that is removed loses its window, so
creating it again takes a new parent window. This does not assert that
the bytes of distinct seed windows cannot collide. -/
structure Separate (G : Generator) (E : Engine) : Prop where
  create_stream : ∀ seed, (E.stream (E.create seed)).seed = seed
  /-- Fictionet's finite generator counter: root and row positions cannot
  pass the end of their keystreams. -/
  stream_bounded : ∀ seed e, E.Reachable seed e → (E.stream e).pos ≤ keystreamLength
  row_bounded : ∀ seed e k s, E.Reachable seed e → E.row e k = some s → s.pos ≤ keystreamLength
  stream_forward : ∀ seed e e', E.Reachable seed e → E.Next e e' →
    (E.stream e').seed = (E.stream e).seed ∧ (E.stream e).pos ≤ (E.stream e').pos
  row_fork : ∀ seed e k s, E.Reachable seed e → E.row e k = some s →
    ∃ p, E.window e (.row k) = some p ∧ s.seed = childSeed G ⟨seed, p⟩
  window_none_of_row_none : ∀ seed e k, E.Reachable seed e → E.row e k = none → E.window e (.row k) = none
  behind : ∀ seed e u p, E.Reachable seed e → E.window e u = some p →
    p + u.length ≤ (E.stream e).pos
  apart : ∀ seed e u v p q, E.Reachable seed e → u ≠ v → E.window e u = some p →
    E.window e v = some q → Apart p u.length q v.length
  window_fresh : ∀ seed e e' u p, E.Reachable seed e → E.Next e e' → E.window e' u = some p →
    E.window e u = some p ∨ (E.stream e).pos ≤ p
  row_forward : ∀ seed e e' k s s', E.Reachable seed e → E.Next e e' → E.row e k = some s →
    E.row e' k = some s' → E.window e' (.row k) = E.window e (.row k) → s.pos ≤ s'.pos

theorem Separate.stream_seed {G : Generator} {E : Engine} (hS : Separate G E) {seed : Seed}
    {e : E.State} (h : E.Reachable seed e) : (E.stream e).seed = seed := by
  induction h with
  | create => exact hS.create_stream seed
  | next hr hn ih => rw [(hS.stream_forward _ _ _ hr hn).1, ih]

/-- Two live rows derive their seeds from parent keystream windows that
share no position. This does not assert unequal seed bytes. -/
theorem Separate.rows_apart {G : Generator} {E : Engine} (hS : Separate G E) {seed : Seed}
    {e : E.State} (hr : E.Reachable seed e) {k k' : E.Key} (hk : k ≠ k') {s s' : Stream}
    (h1 : E.row e k = some s) (h2 : E.row e k' = some s') :
    ∃ p q, Apart p 32 q 32 ∧ s.seed.bytes = G.window seed p 32 ∧
      s'.seed.bytes = G.window seed q 32 := by
  obtain ⟨p, hp, hs⟩ := hS.row_fork seed e k s hr h1
  obtain ⟨q, hq, hs'⟩ := hS.row_fork seed e k' s' hr h2
  have hne : (WindowUse.row k : WindowUse E.Key) ≠ WindowUse.row k' := fun h => hk (WindowUse.row.inj h)
  exact ⟨p, q, hS.apart seed e _ _ p q hr hne hp hq, by rw [hs]; rfl, by rw [hs']; rfl⟩

/-- A connection's draws: the engine function `f`, on state `e` and row `k`,
realizes the spec draw `d seed e k` on the row's stream: it is a transition,
gives the same value, keeps the row's fork window and every other row,
and leaves its stream where the spec does. It does not return when the
spec's draw runs forever or consumes beyond the finite keystream. -/
def RealizesRow (E : Engine) {α : Type} (f : E.State → E.Key → Option (α × E.State))
    (d : Seed → E.State → E.Key → Draw α) : Prop :=
  ∀ seed e k s, E.Reachable seed e → E.row e k = some s →
    match d seed e k s with
    | some (a, s') => if s'.pos ≤ keystreamLength then
        ∃ e', f e k = some (a, e') ∧ E.Next e e' ∧
        E.row e' k = some s' ∧ E.window e' (.row k) = E.window e (.row k) ∧
        ∀ other, other ≠ k → E.row e' other = E.row e other ∧
          E.window e' (.row other) = E.window e (.row other)
      else f e k = none
    | none => f e k = none

/-- A successful engine draw returns the specified value and preserves
the identity of its row. -/
theorem RealizesRow.result {E : Engine} {α : Type}
    {f : E.State → E.Key → Option (α × E.State)} {d : Seed → E.State → E.Key → Draw α}
    (h : RealizesRow E f d) {seed : Seed} {e e' : E.State} {k : E.Key} {s : Stream} {a : α}
    (hr : E.Reachable seed e) (hs : E.row e k = some s) (hf : f e k = some (a, e')) :
    ∃ s', d seed e k s = some (a, s') ∧ E.Next e e' ∧ E.row e' k = some s' ∧
      E.window e' (.row k) = E.window e (.row k) ∧ s'.pos ≤ keystreamLength := by
  have hd := h seed e k s hr hs
  cases hx : d seed e k s with
  | none => simp [hx, hf] at hd
  | some value =>
    obtain ⟨b, t⟩ := value
    rw [hx] at hd
    dsimp only at hd
    split_ifs at hd with hb
    swap
    · simp [hf] at hd
    obtain ⟨out, hout, hn, ht, hw, -⟩ := hd
    rw [hf] at hout
    cases hout
    exact ⟨t, rfl, hn, ht, hw, hb⟩

/-- A row that is created by a transition gets a window past every byte the
engine had used: it never takes the parent window of a row that was
removed. -/
theorem Separate.new_row_fresh {G : Generator} {E : Engine} (hS : Separate G E) {seed : Seed}
    {e e' : E.State} (hr : E.Reachable seed e) (hn : E.Next e e') {k : E.Key} {p : Nat}
    (hk : E.row e k = none) (hp : E.window e' (.row k) = some p) : (E.stream e).pos ≤ p := by
  rcases hS.window_fresh seed e e' _ p hr hn hp with h | h
  · rw [hS.window_none_of_row_none seed e k hr hk] at h; cases h
  · exact h

/-- What the engine remembers per row grows exactly by `f`: across a
transition that keeps row `k` (the row is live and its window is the same),
when `f` on row `k` makes that transition and returns `c`, `used` gains `c`
at the end; any other transition leaves `used` unchanged. -/
def Grows (E : Engine) (used : E.State → E.Key → List Bytes)
    (f : E.State → E.Key → Option (Bytes × E.State)) : Prop :=
  ∀ seed e e' k, E.Reachable seed e → E.Next e e' → (E.row e k).isSome →
    E.window e' (.row k) = E.window e (.row k) →
    (∀ c, f e k = some (c, e') → used e' k = used e k ++ [c]) ∧
      ((∀ c, f e k ≠ some (c, e')) → used e' k = used e k)

/-! ### TCP -/

/-- RFC 9293 3.4.1 and RFC 6528 3: what a TCP engine proves about `iss e t
p`, its initial send sequence number in state `e` at world time `t` for the
socket pair `p`, on a world clock of `ticksPerSecond` ticks a second (the
world's configuration, not the engine's), with its clock counting `rate` a
second (the engine's choice). The key is the engine's `Secret.isnKey`
window. -/
structure IsnObligations (G : Generator) (E : Engine) (ticksPerSecond rate : Nat)
    (iss : E.State → Nat → SocketPair → Nat) : Prop where
  /-- The INTERFACE rule: the ISN key is a window no other draw uses. -/
  separate : Separate G E
  /-- The world's clock ticks. -/
  ticks_pos : 0 < ticksPerSecond
  /-- RFC 9293 3.4.1 (MUST-8): roughly every 4 microseconds. -/
  rate_ok : IsnRate rate
  /-- RFC 9293 3.4.1 (MUST-8, MUST-9, SHLD-1), RFC 6528 3: ISN = M + F(pair,
  key), with M the clock and F `isnHash` under the drawn key. -/
  iss_spec : ∀ seed e, E.Reachable seed e → ∃ q, E.window e (.secret .isnKey) = some q ∧
    ∀ t p, iss e t p = isn G rate ticksPerSecond (keyAt G seed q) t p

/-! ### Ephemeral ports and resolvers -/

/-- RFC 6056 and RFC 5452 9.2: port selection as an engine presents it.
`select e k d` picks a port for row `k` toward destination `d`, drawing from
the row's stream (Algorithms 1, 2 and 5); `suitable e k d` is
check_suitable_port for that row and destination. `sourcePort e k` is every
assigned source port, including explicit application bindings; `ephemeral`
marks those selected by the engine. `destination` includes the local
address and the remote address and port; `protocol` identifies the transport.
The importing engine must expose all live bindings and put these values
on the wire. An unknown destination remains `none` until connection time. -/
structure PortImplementation (E : Engine) where
  algorithm : PortAlgorithm
  range : PortRange
  suitable : E.State → E.Key → Option Destination → Nat → Bool
  portState : E.State → PortState
  select : E.State → E.Key → Option Destination → Option (Option Nat × E.State)
  sourcePort : E.State → E.Key → Option Nat
  ephemeral : E.State → E.Key → Bool
  protocol : E.Key → Nat
  destination : E.State → E.Key → Option Destination

/-- What an engine proves about its ephemeral ports, under the world's
`config` (RFC 6056 5). -/
structure PortObligations (G : Generator) (E : Engine) (config : PortConfig)
    (i : PortImplementation E) : Prop where
  /-- The INTERFACE rule: the keys, table and start are windows no other
  draw uses. -/
  separate : Separate G E
  /-- Only live rows have a source port. -/
  port_live : ∀ seed e k p, E.Reachable seed e → i.sourcePort e k = some p → (E.row e k).isSome
  /-- Creation may contain explicit bindings, but ephemeral ports must be
  selected by a transition. -/
  initial_explicit : ∀ seed k, i.ephemeral (E.create seed) k = false
  /-- RFC 6056 2.2: a candidate must not duplicate any live five-tuple,
  including one bound explicitly by the application. Different destinations
  may share a source port. -/
  suitable_unique : ∀ seed e k d p, E.Reachable seed e → i.suitable e k (some d) p = true →
    ∀ k', k' ≠ k → (E.row e k').isSome → i.protocol k' = i.protocol k →
      i.destination e k' = some d → i.sourcePort e k' ≠ some p
  /-- RFC 6056 2.2: every connected row has a unique five-tuple, including
  after a destination is attached to a previously unconnected binding. -/
  tuples_unique : ∀ seed e k k' d p, E.Reachable seed e → k' ≠ k →
    i.protocol k' = i.protocol k → i.destination e k = some d →
    i.destination e k' = some d → i.sourcePort e k = some p → i.sourcePort e k' ≠ some p
  /-- RFC 6056 2.2 and 3.3: a successful selection installs the selected
  port for its actual destination. -/
  select_assigned : ∀ seed e k d p e', E.Reachable seed e →
    i.select e k d = some (some p, e') →
      i.sourcePort e' k = some p ∧ i.ephemeral e' k = true ∧ i.destination e' k = d
  /-- RFC 6056 3.3 and RFC 5452 9.2: a row's source port is one selection
  made for it while it was live: across a transition it is the port the row
  already had (the same row: its window unchanged), or the port `select`
  returned for the row in that transition. -/
  port_selected : ∀ seed e e' k p, E.Reachable seed e → E.Next e e' →
    i.ephemeral e' k = true → i.sourcePort e' k = some p →
    (E.window e' (.row k) = E.window e (.row k) ∧
      i.ephemeral e k = true ∧ i.sourcePort e k = some p) ∨
      ∃ s d, E.row e k = some s ∧ i.select e k d = some (some p, e')
  /-- RFC 6056 5 and 3.3. -/
  allowed : i.algorithm.Allowed config
  /-- RFC 6056 3.3.3 and 3.3.4: secret_key (secret_key1) is drawn. -/
  key1_drawn : (i.algorithm = .hashed ∨ ∃ n, i.algorithm = .doubleHashed n) →
    ∀ seed e, E.Reachable seed e →
      ∃ q, E.window e (.secret .portKey₁) = some q ∧ (i.portState e).key1 = keyAt G seed q
  /-- RFC 6056 3.3.4: secret_key2 is drawn. -/
  key2_drawn : ∀ n, i.algorithm = .doubleHashed n → ∀ seed e, E.Reachable seed e →
    ∃ q, E.window e (.secret .portKey₂) = some q ∧ (i.portState e).key2 = keyAt G seed q
  /-- RFC 6056 3.3.4: "table[i] = random() % 65536" at creation. -/
  table_init : ∀ n, i.algorithm = .doubleHashed n → ∀ seed,
    ∃ q, E.window (E.create seed) (.secret (.portTable n)) = some q ∧
      (i.portState (E.create seed)).table = alg4Table G seed q n
  /-- RFC 6056 3.3.5: "next_ephemeral = random() % 65536" at creation. -/
  start_init : ∀ N, i.algorithm = .randomIncrements N → ∀ seed,
    ∃ q, E.window (E.create seed) (.secret .portStart) = some q ∧
      (i.portState (E.create seed)).next = alg5Start G seed q
  /-- The selection state changes only by selecting a port for a live row. -/
  state_kept : ∀ seed e e', E.Reachable seed e → E.Next e e' →
    i.portState e' = i.portState e ∨
      ∃ k s d r, E.row e k = some s ∧ i.select e k d = some (r, e')
  /-- RFC 6056 3.3 and 3.5: the port and the new selection state are those
  of the algorithm. -/
  select_spec : ∀ d, RealizesRow E
    (fun e k => (i.select e k d).map fun r => ((r.1, i.portState r.2), r.2))
    (fun _ e k => selectPort G i.algorithm i.range (i.suitable e k d) d (i.portState e))

/-- RFC 6056 3.3.4: Algorithm 4's table always has TABLE_LENGTH entries, so
every `table[index]` is an entry that selection moves on. -/
theorem PortObligations.table_length {G : Generator} {E : Engine} {config : PortConfig}
    {i : PortImplementation E} (h : PortObligations G E config i) (n : Nat)
    (hn : i.algorithm = .doubleHashed n) {seed : Seed} {e : E.State} (hr : E.Reachable seed e) :
    (i.portState e).table.length = n := by
  induction hr with
  | create =>
    obtain ⟨q, -, hq⟩ := h.table_init n hn seed
    rw [hq, length_alg4Table]
  | @next e e' hr hnext ih =>
    rcases h.state_kept seed e e' hr hnext with hk | ⟨k, s, d, r, hrow, hsel⟩
    · rw [hk, ih]
    · have hm : (i.select e k d).map (fun r => ((r.1, i.portState r.2), r.2)) =
          some ((r, i.portState e'), e') := by rw [hsel]; rfl
      obtain ⟨s', hd, -⟩ := (h.select_spec d).result hr hrow hm
      rw [(selectPort_state G _ _ _ _ _ _ _ _ _ hd).2.2, ih]

/-- RFC 6056 2.2: an actual selected port cannot collide with another live
row's five-tuple. This uses the algorithm's acceptance theorem and the
engine's meaning of suitability together. -/
theorem PortObligations.selected_unique {G : Generator} {E : Engine} {config : PortConfig}
    {i : PortImplementation E} (h : PortObligations G E config i)
    {seed : Seed} {e e' : E.State} {k k' : E.Key} {s : Stream} {d : Destination} {p : Nat}
    (hr : E.Reachable seed e) (hs : E.row e k = some s)
    (hsel : i.select e k (some d) = some (some p, e')) (hne : k' ≠ k)
    (hlive : (E.row e k').isSome) (hproto : i.protocol k' = i.protocol k)
    (hdest : i.destination e k' = some d) : i.sourcePort e k' ≠ some p := by
  have hm : (i.select e k (some d)).map (fun r => ((r.1, i.portState r.2), r.2)) =
      some ((some p, i.portState e'), e') := by rw [hsel]; rfl
  obtain ⟨s', hd, -⟩ := (h.select_spec (some d)).result hr hs hm
  have accepted := (selectPort_sound G _ _ _ _ _ _ _ _ _ hd).1
  exact h.suitable_unique seed e k d p hr accepted k' hne hlive hproto hdest

/-- RFC 5452 9.2: a resolver's draws and outgoing UDP query attempts.
`querySent e k d id port e'` represents every emitted attempt, including
retries, with its actual wire values. Rows may be long-lived sockets;
each attempt must still select afresh. -/
structure ResolverImplementation (E : Engine) extends PortImplementation E where
  queryId : E.State → E.Key → Option (Nat × E.State)
  querySent : E.State → E.Key → Option Destination → Nat → Nat → E.State → Prop

/-- What a resolver proves, under the world's `config`. `Separate` comes
with `ports`. -/
structure ResolverObligations (G : Generator) (E : Engine) (config : PortConfig)
    (i : ResolverImplementation E) : Prop where
  /-- RFC 6056, through which the source port is chosen; it includes
  `PortObligations.port_selected`, so a query's port is a selection made for
  its live row. -/
  ports : PortObligations G E config i.toPortImplementation
  /-- RFC 5452 9.2: "an unpredictable source port". -/
  unpredictable : i.algorithm.Unpredictable
  /-- RFC 5452 9.2: "as large as possible and practicable". -/
  range : DnsPortRange i.range
  /-- RFC 5452 9.2 with Fictionet's stronger binding policy: all bound
  resolver rows use distinct numeric ports, including idle bindings. -/
  distinct : ∀ seed e, E.Reachable seed e → DistinctSourcePorts (i.sourcePort e)
  /-- RFC 5452 9.2: "an unpredictable query ID ... the full range". -/
  queryId : RealizesRow E i.queryId (fun _ _ _ => EntropySpec.queryId G)
  /-- RFC 5452 9.2: each outgoing UDP attempt selects its port and draws its
  ID, even on a retained socket. A retained port alone cannot justify a
  send. The selected number may coincide with an earlier draw by chance. -/
  query_selected : ∀ seed e k d id port e', E.Reachable seed e →
    i.querySent e k d id port e' → ∃ s middle,
      E.row e k = some s ∧ i.select e k d = some (some port, middle) ∧
      i.queryId middle k = some (id, e') ∧ i.sourcePort e' k = some port ∧
      i.destination e' k = d

/-- RFC 5452 9.2: even on a retained socket, each UDP query consumes fresh
stream bytes. A send cannot reuse an earlier selection and draw state. -/
theorem ResolverObligations.query_advances {G : Generator} {E : Engine} {config : PortConfig}
    {i : ResolverImplementation E} (h : ResolverObligations G E config i)
    {seed : Seed} {e e' : E.State} {k : E.Key} {s : Stream} {d : Option Destination}
    {id port : Nat} (hr : E.Reachable seed e) (hs : E.row e k = some s)
    (hsent : i.querySent e k d id port e') :
    ∃ s', E.row e' k = some s' ∧ s.pos < s'.pos := by
  obtain ⟨start, middle, hstart, hsel, hid, -, -⟩ :=
    h.query_selected seed e k d id port e' hr hsent
  have hm : (i.select e k d).map (fun r => ((r.1, i.portState r.2), r.2)) =
      some ((some port, i.portState middle), middle) := by rw [hsel]; rfl
  obtain ⟨sm, -, hn, hrow, hw, -⟩ := (h.ports.select_spec d).result hr hs hm
  have forward := h.ports.separate.row_forward seed e middle k s sm hr hn hs hrow hw
  obtain ⟨out, hdraw, -, hout, -⟩ := h.queryId.result (.next hr hn) hrow hid
  have advance : out.pos = sm.pos + 2 := by
    simp only [EntropySpec.queryId, drawBytes, bind, StateT.bind, Option.bind, pure, StateT.pure,
      Option.some.injEq, Prod.mk.injEq] at hdraw
    rw [← hdraw.2]
    rfl
  exact ⟨out, hout, by omega⟩

/-! ### QUIC -/

/-- RFC 9000: the draws of every QUIC endpoint, client or server, each from
the stream of the connection's row. Every locally issued ID, including
initial and preferred-address IDs, must come from `issueConnectionId`.
Nodes sharing a static key must be represented by one engine history. -/
structure QuicEndpointImplementation (E : Engine) where
  cidLength : Nat
  issued : E.State → E.Key → List Bytes
  /-- The connection IDs a new ID for row `k` must differ from. -/
  avoid : E.State → E.Key → List Bytes
  /-- RFC 9000 5.1.1: the most IDs `avoid` holds; the engine's choice. -/
  cidCapacity : Nat
  issueConnectionId : E.State → E.Key → Option (Bytes × E.State)
  pathChallengeData : E.State → E.Key → Option (Bytes × E.State)
  resetTokens : ResetTokenSource
  resetToken : E.State → E.Key → Bytes → Option (Bytes × E.State)
  /-- Tokens supplied for this connection ID that remain available for a
  reset. This is an abstraction of state, not a required stored collection. -/
  suppliedResetToken : E.State → Bytes → Bytes → Prop
  /-- RFC 9000 10.3: the token of a stateless reset the engine sends for a
  packet to connection ID `cid`; `none` when it sends none. -/
  statelessReset : E.State → Bytes → Option (Bytes × E.State)
  /-- The connection IDs whose stateless reset token the engine has sent. -/
  revealed : E.State → List Bytes
  resetFiller : E.State → E.Key → Nat → Option (Bytes × E.State)
  spinDenominator : Nat
  spinDisabled : E.State → E.Key → Option (Bool × E.State)
  spinValue : E.State → E.Key → Option (Bool × E.State)

/-- What every QUIC endpoint proves. -/
structure QuicEndpointObligations (G : Generator) (E : Engine) (i : QuicEndpointImplementation E) : Prop where
  /-- The INTERFACE rule: each connection's stream is its own fork, and the
  static key is a window no other draw uses. -/
  separate : Separate G E
  /-- RFC 9000 19.15 and 17.2; one length for every connection ID. -/
  cid_length : CidLength i.cidLength
  /-- RFC 9000 10.3.2: the static-key design's connection ID rule. -/
  reset_cids : i.resetTokens.CidRule i.cidLength
  /-- RFC 9000 5.1: every byte drawn, different from every ID in `avoid`;
  RFC 9000 5.1.1: none once `avoid` is at the engine's limit. -/
  issueConnectionId : RealizesRow E i.issueConnectionId
    (fun _ e k => issueConnectionIdWithin G i.cidCapacity (i.avoid e k) i.cidLength)
  /-- RFC 9000 5.1.1 and 10.3.2: the IDs to avoid, which peers make grow,
  stay within the engine's limit. -/
  avoid_bounded : ∀ seed e k, E.Reachable seed e → (E.row e k).isSome →
    (i.avoid e k).length ≤ i.cidCapacity
  /-- RFC 9000 5.1: a new ID differs from every ID issued on the
  connection. -/
  avoid_own : ∀ seed e k, E.Reachable seed e → (E.row e k).isSome → i.issued e k ⊆ i.avoid e k
  /-- RFC 9000 10.3.2: with a static key, exclude every previously issued
  ID, including IDs from closed connections and previous incarnations of
  the same row. History is a trace property, not a required stored list. -/
  avoid_others : i.resetTokens = .keyed → ∀ seed before after e k k' cid,
    E.Reachable seed before → i.issueConnectionId before k' = some (cid, after) →
    Relation.ReflTransGen E.Next after e → (E.row e k).isSome → cid ∈ i.avoid e k
  /-- RFC 9000 5.1: an issued ID is remembered for the rest of the
  connection. -/
  issued_grows : Grows E i.issued i.issueConnectionId
  /-- RFC 9000 8.2.1. -/
  pathChallengeData : RealizesRow E i.pathChallengeData (fun _ _ _ => EntropySpec.pathChallengeData G)
  /-- RFC 9000 10.3.2: the static key is drawn. -/
  reset_key : i.resetTokens = .keyed → ∀ seed e, E.Reachable seed e →
    ∃ q, E.window e (.secret .resetKey) = some q
  /-- RFC 9000 10.3.2: the key is static: once drawn, its window never moves,
  so the token of a connection ID stays the one the peer was given. -/
  reset_key_fixed : i.resetTokens = .keyed → ∀ seed e e' q, E.Reachable seed e → E.Next e e' →
    E.window e (.secret .resetKey) = some q → E.window e' (.secret .resetKey) = some q
  /-- RFC 9000 10.3 and 10.3.2: "difficult to guess". -/
  resetToken : ∀ cid, RealizesRow E (fun e k => i.resetToken e k cid)
    (fun seed e _ => EntropySpec.resetToken G i.resetTokens
      (keyAt G seed ((E.window e (.secret .resetKey)).getD 0)) cid)
  /-- RFC 9000 10.3 and 10.3.2: a reset carries the same 16-byte token
  supplied for its connection ID. Random tokens must come from an earlier
  successful token call on this execution; keyed tokens are derived from
  the static key. Sending records the connection ID as revealed. -/
  statelessReset_spec : ∀ seed e cid t e', E.Reachable seed e →
    i.statelessReset e cid = some (t, e') →
      E.Next e e' ∧ cid ∈ i.revealed e' ∧ t.length = 16 ∧
        (i.resetTokens = .random → i.suppliedResetToken e cid t ∧
          ∃ before after k, E.Reachable seed before ∧
            i.resetToken before k cid = some (t, after) ∧
            Relation.ReflTransGen E.Next after e) ∧
        (i.resetTokens = .keyed → ∃ q, E.window e (.secret .resetKey) = some q ∧
          t = (prf G (keyAt G seed q) cid).bytes.take 16)
  /-- The record of revealed connection IDs is never cleared. -/
  revealed_grows : ∀ seed e e', E.Reachable seed e → E.Next e e' → i.revealed e ⊆ i.revealed e'
  /-- RFC 9000 10.3.2: "A connection ID from a connection that is reset by
  revealing the stateless reset token MUST NOT be reused for new connections
  at nodes that share a static key": with a static key, a new ID differs
  from every revealed one. -/
  avoid_revealed : i.resetTokens = .keyed → ∀ seed e k, E.Reachable seed e → (E.row e k).isSome →
    i.revealed e ⊆ i.avoid e k
  /-- RFC 9000 10.3: "indistinguishable from random". -/
  resetFiller : ∀ len, RealizesRow E (fun e k => i.resetFiller e k len)
    (fun _ _ _ => EntropySpec.resetFiller G len)
  /-- RFC 9000 17.4. -/
  spin_denominator : SpinDenominator i.spinDenominator
  spinDisabled : RealizesRow E i.spinDisabled (fun _ _ _ => EntropySpec.spinDisabled G i.spinDenominator)
  /-- RFC 9000 17.4 (RECOMMENDED, picked here): a random value. -/
  spinValue : RealizesRow E i.spinValue (fun _ _ _ => EntropySpec.spinValue G)

/-- RFC 9000 10.3.2: an ID issued under the static key can never be issued
again later, even if the old connection closed and its row was reused. -/
theorem QuicEndpointObligations.never_reissued {G : Generator} {E : Engine}
    {i : QuicEndpointImplementation E} (h : QuicEndpointObligations G E i)
    (hkey : i.resetTokens = .keyed) {seed : Seed} {before after e e' : E.State}
    {old current : E.Key} {cid next : Bytes} {s : Stream}
    (hbefore : E.Reachable seed before) (hissued : i.issueConnectionId before old = some (cid, after))
    (hpath : Relation.ReflTransGen E.Next after e) (hr : E.Reachable seed e)
    (hs : E.row e current = some s) (hnext : i.issueConnectionId e current = some (next, e')) :
    next ≠ cid := by
  have used := h.avoid_others hkey seed before after e current old cid hbefore hissued hpath
    (by simp [hs])
  obtain ⟨s', hd, -⟩ := h.issueConnectionId.result hr hs hnext
  have fresh := (drawFresh_fresh G _ _ _ _ _ (issueConnectionIdWithin_some G _ _ _ _ _ _ hd).2).1
  intro heq
  exact fresh (heq ▸ used)

/-- RFC 9000 7.2: a client's first Destination Connection ID. -/
structure QuicClientImplementation (E : Engine) where
  initialDcidLength : Nat
  initialDcid : E.State → E.Key → Option (Bytes × E.State)

/-- What a QUIC client proves besides `QuicEndpointObligations`. -/
structure QuicClientObligations (G : Generator) (E : Engine) (i : QuicClientImplementation E) :
    Prop where
  separate : Separate G E
  initial_length : InitialDcidLength i.initialDcidLength
  initialDcid : RealizesRow E i.initialDcid
    (fun _ _ _ => EntropySpec.initialDcid G i.initialDcidLength)

/-- RFC 9000 8.1.4: the random part of the address validation tokens a
server issues (Retry, NEW_TOKEN). -/
structure QuicServerImplementation (E : Engine) where
  tokenNonceLength : Nat
  tokenNonce : E.State → E.Key → Option (Bytes × E.State)

/-- What a QUIC server proves besides `QuicEndpointObligations`. -/
structure QuicServerObligations (G : Generator) (E : Engine) (i : QuicServerImplementation E) :
    Prop where
  separate : Separate G E
  token_length : TokenNonceLength i.tokenNonceLength
  tokenNonce : RealizesRow E i.tokenNonce (fun _ _ _ => EntropySpec.tokenNonce G i.tokenNonceLength)

/-! ### TLS 1.3 -/

/-- RFC 8446 4.1.2: a client's draws. -/
structure TlsClientImplementation (E : Engine) where
  clientRandom : E.State → E.Key → Option (Bytes × E.State)
  legacySessionId : E.State → E.Key → Option (Bytes × E.State)

/-- What a TLS client proves. -/
structure TlsClientObligations (G : Generator) (E : Engine) (i : TlsClientImplementation E) :
    Prop where
  /-- The INTERFACE rule. -/
  separate : Separate G E
  /-- RFC 8446 4.1.2. -/
  clientRandom : RealizesRow E i.clientRandom (fun _ _ _ => EntropySpec.clientRandom G)
  legacySessionId : RealizesRow E i.legacySessionId (fun _ _ _ => EntropySpec.legacySessionId G)

/-- RFC 8446 4.1.3, 4.3.2 and 4.6.1: a server's draws. -/
structure TlsServerImplementation (E : Engine) where
  serverRandom : E.State → E.Key → Option DowngradeSentinel → Option (Bytes × E.State)
  ticketAgeAdd : E.State → E.Key → Option (Nat × E.State)
  contextLength : Nat
  usedContexts : E.State → E.Key → List Bytes
  certificateRequestContext : E.State → E.Key → Option (Bytes × E.State)

/-- What a TLS server proves. -/
structure TlsServerObligations (G : Generator) (E : Engine) (i : TlsServerImplementation E) :
    Prop where
  /-- The INTERFACE rule: the server random is independent of the client's
  (RFC 8446 4.1.3) because each connection draws from its own fork. -/
  separate : Separate G E
  /-- RFC 8446 4.1.3. -/
  serverRandom : ∀ sentinel, RealizesRow E (fun e k => i.serverRandom e k sentinel)
    (fun _ _ _ => EntropySpec.serverRandom G sentinel)
  /-- RFC 8446 4.6.1. -/
  ticketAgeAdd : RealizesRow E i.ticketAgeAdd (fun _ _ _ => EntropySpec.ticketAgeAdd G)
  /-- RFC 8446 4.3.2. -/
  context_length : CertificateRequestContextLength i.contextLength
  certificateRequestContext : RealizesRow E i.certificateRequestContext
    (fun _ e k => EntropySpec.certificateRequestContext G (i.usedContexts e k) i.contextLength)
  /-- RFC 8446 4.3.2: a context is remembered for the rest of the
  connection. -/
  contexts_grow : Grows E i.usedContexts i.certificateRequestContext

/-- A role's draws cannot be left out: a TLS client that never returns a
ClientHello.random fails `TlsClientObligations` on an engine with one live
row. -/
example (G : Generator) :
    let E : Engine := ⟨Unit, Unit, fun _ => (), fun _ _ => True, fun _ => Stream.new zeroSeed,
      fun _ _ => some (Stream.new zeroSeed), fun _ _ => none⟩
    ¬ TlsClientObligations G E ⟨fun _ _ => none, fun _ _ => none⟩ := by
  intro E h
  have := h.clientRandom zeroSeed () () _ .create rfl
  simp [clientRandom, drawBytes, fill, Stream.skip, Stream.new, keystreamLength] at this

/-- RFC 9000 5.1 and RFC 8446 4.3.2: an engine that hands out a value and
never records it fails `Grows`, so it cannot meet `issued_grows` or
`contexts_grow`. -/
example :
    let E : Engine := ⟨Unit, Unit, fun _ => (), fun _ _ => True, fun _ => Stream.new zeroSeed,
      fun _ _ => some (Stream.new zeroSeed), fun _ _ => some 0⟩
    ¬ Grows E (fun _ _ => []) (fun _ _ => some ([], ())) := by
  intro E h
  have := (h zeroSeed () () () .create trivial rfl rfl).1 [] rfl
  simp at this

#print axioms RealizesRow.result
#print axioms PortObligations.selected_unique
#print axioms ResolverObligations.query_advances
#print axioms QuicEndpointObligations.never_reissued

end EntropySpec
