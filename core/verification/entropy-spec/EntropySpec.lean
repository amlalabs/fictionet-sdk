import WirePrelude

/-!
# Per-connection randomness

This file states, from the RFC text, where the protocols need values nobody
outside can guess, and what the random stream that supplies them guarantees.
It imports no translation of any implementation, so it can judge one. The
stream is core's `entropy::Stream` (`core/src/entropy.rs`); the protocol
values are drawn by the engines.

## MUST and MUST NOT coverage

| Source | Requirement | Definition |
| --- | --- | --- |
| RFC 9293 3.4.1 (MUST-8) | ISNs are selected by a 32-bit clock that increases until it wraps | `IsnClock`, `IsnClock.value`, `isn` |
| RFC 9293 3.4.1 (SHLD-1), RFC 6528 3 | ISN = M + F(localip, localport, remoteip, remoteport, secretkey) | `isn`, `SocketPair`, `IsnFunction` |
| RFC 9293 3.4.1 (MUST-9), RFC 6528 3 | F() is not computable from the outside: its key is a stream draw that no other draw returns | `isnKey`, `step_local`, `run_reads_forward` |
| RFC 6528 4 | Random secrets are chosen per RFC 4086 | `Generator` (choice), `chacha20` |
| RFC 5452 9.2 | Unpredictable query ID over the full range 0-65535 | `queryId`, `queryId_full_range`, `queryId_injective` |
| RFC 5452 9.2 | Unpredictable source port from as large a range as practicable (53, or 1024 and above) | `DnsPortRange`, `selectPort` |
| RFC 5452 9.2 | Different source ports for simultaneous outstanding queries | `DistinctSourcePorts` |
| RFC 6056 2.2 | The selected port gives a unique five-tuple (`check_suitable_port`) | `selectPort_sound` |
| RFC 6056 3.3 | Ephemeral port selection obfuscates the port (Algorithms 1-5) | `PortAlgorithm`, `selectPort` |
| RFC 6056 5 | MUST NOT use Algorithm 1 with large unavailable-port lists | `PortAlgorithm.Allowed` |
| RFC 6056 3.2 | SHOULD use the largest range; SHOULD NOT include ports of local services | `PortRange.Recommended`, the `suitable` argument |
| RFC 6056 3.5 | Algorithms 3 and 4 fall back to Algorithm 2 without a destination | `selectPort` |
| RFC 9000 5.1 | Connection IDs carry no information that correlates them | `issueConnectionId` (every byte drawn) |
| RFC 9000 5.1 | The same connection ID MUST NOT be issued more than once on a connection | `issueConnectionId`, `drawFresh_fresh` |
| RFC 9000 7.2 | A client's first Destination Connection ID is unpredictable and at least 8 bytes | `initialDestinationId`, `InitialDcidLength` |
| RFC 9000 8.1.4 | An address validation token MUST be difficult to guess (128 random bits suffice) | `tokenNonce`, `TokenNonceLength` |
| RFC 9000 8.2.1 | Unpredictable data in every PATH_CHALLENGE frame | `pathChallengeData` |
| RFC 9000 10.3 | Stateless reset filler SHOULD be indistinguishable from random | `resetFiller` |
| RFC 9000 10.3.2 | The stateless reset token MUST be difficult to guess | `ResetTokens`, `resetToken` |
| RFC 9000 17.4 | Disable the spin bit for a random one in every 16 paths or connection IDs | `spinDisabled`, `SpinDenominator` |
| RFC 9000 17.4 (RECOMMENDED) | A disabled spin bit is set to a random value | `spinValue` |
| RFC 8446 4.1.2 | ClientHello.random: 32 bytes from a secure random number generator | `clientRandom` |
| RFC 8446 4.1.2 | Compatibility mode: a new 32-byte legacy_session_id, SHOULD be unpredictable | `legacySessionId` |
| RFC 8446 4.1.3 | ServerHello.random is random except the overwritten last 8 bytes, independent of ClientHello.random | `serverRandom`, `serverRandom_prefix` |
| RFC 8446 4.3.2 | certificate_request_context unique in the connection, SHOULD be unpredictable | `requestContext`, `drawFresh_fresh` |
| RFC 8446 4.6.1 | A fresh ticket_age_add for each ticket | `ticketAgeAdd` |
| RFC 8446 C.1 | A cryptographically secure pseudorandom number generator | `Generator` (choice), `chacha20` |
| Fictionet: isolation | A connection's draws depend only on its own operations and its fork | `isolated`, `step_local` |
| Fictionet: reproducibility | Every draw is a function of the root seed and the fork path | `reachable_derive`, `fill_derive` |
| Fictionet: chunking | Drawing a then b bytes equals drawing a + b | `fill_append` |
| Fictionet: uniform bounded draws | Rejection sampling maps uniform words uniformly below the bound | `below_uniform`, `below_lt` |

## INTERFACE

A generator (`Generator`) is a block function: 64 bytes for a 32-byte seed
and a 64-bit block counter. Its keystream is the blocks for counters 0, 1, 2,
... in order, the counter wrapping at 2^64. The default generator is ChaCha20
(`chacha20`, RFC 8439 section 2.3) keyed with the seed, with a 64-bit block
counter in state words 12 and 13 and zero in words 14 and 15. This is the
layout of D. J. Bernstein's original and of `rand_chacha::ChaCha20Rng`; for
counters below 2^32 it is RFC 8439's layout with an all-zero nonce, which is
how the Appendix A.1 vectors check it below.

A stream (`Stream`) is a seed and a position in the seed's keystream. Its
operations:

* `Stream.new seed`: position 0 (`Stream::new`).
* `fill G s n`: the next `n` keystream bytes; the stream advances by `n`
  (`Stream::fill`, `fill_bytes`).
* `word32`, `word64`: 4 or 8 bytes read as a little-endian number
  (`next_u32`, `next_u64`, `random_u64`).
* `unitDraw`: one `word64`, its high 53 bits as the IEEE 754 binary64 bits of
  a number in [0, 1) (`random_f64`; `unitBits_normal` says which number).
* `below G s bound`: uniform below `bound` by rejection
  (`random_below`). A zero bound draws nothing and gives 0. Otherwise 64-bit
  words are drawn until one is at least `threshold bound`, and that word
  modulo `bound` is the value. `none` is a rejection loop that never ends: it
  happens only when every word from the position on is rejected.
* `fork G s`: the next 32 bytes become the seed of a new stream at position
  0; the parent advances by exactly 32 (`Stream::fork`).
* `clone`: the same stream; equality means the same bytes remain to be
  drawn (`Same`).

Every value an engine draws comes from a stream it owns. The engine's own
stream (in its shared state) is used only to fork one stream per connection
when the connection is created and to draw engine-wide secrets when the
engine is created: the ISN key (`isnKey`), keys of hashed port selection, a
static stateless reset key. Every other draw named in the table above comes
from the connection's stream, which lives in the connection's row. Two rows
never hold clones of one stream: each row's stream is a separate fork. Under
this rule `isolated` says what a connection draws depends only on the
operations on its own stream, and `step_local` with `run_reads_forward` says
no keystream byte is handed out twice.

Engines prove their draws with `Realizes` against the definitions here.
Core's stream proves `Obligations`. Time is the world's clock in world ticks
(`core::Time`), the same unit for every engine.

## Choices the RFCs leave open, and what this spec picks

* The generator: any CSPRNG meets RFC 8446 C.1 and RFC 4086. `Generator` is
  the choice; `chacha20` is the default. Its unpredictability is a property
  of the cipher, not something a Lean proof about this file can show.
* The ISN clock period (RFC 9293: "typically ... at least once every roughly
  4 microseconds"): `IsnClock.period`, recommended 4 microseconds
  (`IsnClock.Recommended`). F() and the key length: `IsnFunction` and the
  length passed to `isnKey`; RFC 6528 suggests MD5 and 128 bits.
* The port selection algorithm among RFC 6056 Algorithms 2-5, the port
  range, the excluded ports (`suitable`), the hash functions and table length
  of Algorithms 3 and 4, and N of Algorithm 5.
* Lengths of connection IDs (1 to 20 bytes), of a client's first Destination
  Connection ID (8 to 20), of the random part of address validation tokens
  (16 or more), of certificate request contexts; random or keyed stateless
  reset tokens; the spin-disabling denominator (at most 16).
* Byte order of drawn numbers: little-endian, like `Stream::random_u64`. Any
  fixed order is uniform; this one is fixed so that runs reproduce.
* RFC 8446 C.1: "Implementations can provide extra security ... by using
  separate CSPRNGs to generate public and private values." A connection may
  fork its stream once more and draw keys from the second stream; nothing
  here requires it.

Where an RFC gives `random() % num`, this spec draws uniformly below `num`
(`below`), which removes the modulo bias without changing anything else. RFC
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
* Private keys and Diffie-Hellman exponents (RFC 8446 C.1 keying material,
  RFC 4253 8): key generation belongs to the crypto spec. Bounded draws above
  2^64 are not offered here; the crypto spec draws its keys with `fill`.
* What the client checks in a server random (the downgrade sentinels and the
  HelloRetryRequest value of RFC 8446 4.1.3) and the sentinel values
  themselves: wire rules of the TLS spec, which passes its sentinel to
  `serverRandom`.
* SSH cookies and padding, MPTCP keys and nonces, DHCP transaction IDs and
  backoff, NDP random delays: those specs draw with `fill`, `word32` and
  `below` from here; their rules stay in their specs.
* `Hash` on streams and `Debug`: Rust trait contracts with no randomness rule.
-/

namespace Entropy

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
a choice; `chacha20` is the default. -/
structure Generator where
  block : Seed → Nat → Bytes
  length_block : ∀ seed counter, (block seed counter).length = 64

/-- Byte `i` of the keystream of `seed`: byte `i % 64` of the block for
counter `i / 64`, the counter wrapping at 2^64. -/
def Generator.byteAt (G : Generator) (seed : Seed) (i : Nat) : Wire.Byte :=
  (G.block seed (i / 64 % 2 ^ 64)).getD (i % 64) (byte 0)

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

/-! ## ChaCha20, the default generator (RFC 8439 section 2) -/

/-- RFC 8439 2.1: 32-bit words; sums are modulo 2^32. -/
def w32 (n : Nat) : Nat := n % 2 ^ 32

/-- RFC 8439 2.1: "<<< n" is an n-bit left roll of a 32-bit word. -/
def rotl (x n : Nat) : Nat := w32 (x <<< n) ||| (x >>> (32 - n))

/-- RFC 8439 2.1 and 2.2: the quarter round on words `a`, `b`, `c`, `d` of
the state. -/
def quarter (st : List Nat) (a b c d : Nat) : List Nat :=
  let A := st.getD a 0
  let B := st.getD b 0
  let C := st.getD c 0
  let D := st.getD d 0
  let A := w32 (A + B)
  let D := rotl (D ^^^ A) 16
  let C := w32 (C + D)
  let B := rotl (B ^^^ C) 12
  let A := w32 (A + B)
  let D := rotl (D ^^^ A) 8
  let C := w32 (C + D)
  let B := rotl (B ^^^ C) 7
  (((st.set a A).set b B).set c C).set d D

/-- RFC 8439 2.3: a column round then a diagonal round. -/
def doubleRound (st : List Nat) : List Nat :=
  let st := quarter st 0 4 8 12
  let st := quarter st 1 5 9 13
  let st := quarter st 2 6 10 14
  let st := quarter st 3 7 11 15
  let st := quarter st 0 5 10 15
  let st := quarter st 1 6 11 12
  let st := quarter st 2 7 8 13
  quarter st 3 4 9 14

/-- RFC 8439 2.3: `n` double rounds. -/
def rounds : Nat → List Nat → List Nat
  | 0, st => st
  | n + 1, st => rounds n (doubleRound st)

/-- RFC 8439 2.3: four bytes, little-endian, as a word. -/
def leWord (l : List Nat) : Nat :=
  l.getD 0 0 + 256 * l.getD 1 0 + 65536 * l.getD 2 0 + 16777216 * l.getD 3 0

/-- RFC 8439 2.3: "serialize the state by writing the numbers in
little-endian order". -/
def serialize : List Nat → List Nat
  | [] => []
  | w :: ws => w % 256 :: w / 256 % 256 :: w / 65536 % 256 :: w / 16777216 % 256 :: serialize ws

theorem length_serialize (l : List Nat) : (serialize l).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons w ws ih => simp only [serialize, List.length_cons, ih]; omega

/-- RFC 8439 2.3: the ChaCha20 block function on a 32-byte key (as numbers
below 256) and state words 12 to 15: the constants, the key, words 12 to 15;
20 rounds; the input state added word by word; serialized. -/
def chachaBlock (key : List Nat) (w12 w13 w14 w15 : Nat) : List Nat :=
  let init := [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] ++
    (List.range 8).map (fun i => leWord ((key.drop (4 * i)).take 4)) ++ [w12, w13, w14, w15]
  serialize (List.zipWith (fun x y => w32 (x + y)) (rounds 10 init) init)

theorem length_quarter (st : List Nat) (a b c d : Nat) :
    (quarter st a b c d).length = st.length := by
  simp [quarter]

theorem length_doubleRound (st : List Nat) : (doubleRound st).length = st.length := by
  simp [doubleRound, length_quarter]

theorem length_rounds (n : Nat) (st : List Nat) : (rounds n st).length = st.length := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih => rw [rounds, ih, length_doubleRound]

theorem length_chachaBlock (key : List Nat) (w12 w13 w14 w15 : Nat) :
    (chachaBlock key w12 w13 w14 w15).length = 64 := by
  simp [chachaBlock, length_serialize, length_rounds]

/-- The default generator: ChaCha20 keyed with the seed, the 64-bit block
counter in words 12 (low half) and 13 (high half), zero in words 14 and 15
(`rand_chacha::ChaCha20Rng`, stream 0). -/
def chacha20 : Generator where
  block seed counter :=
    (chachaBlock (seed.bytes.map (·.val)) (counter % 2 ^ 32) (counter / 2 ^ 32 % 2 ^ 32) 0 0).map byte
  length_block seed counter := by simp [length_chachaBlock]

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

/-- `next_u32`: four bytes as a little-endian number. -/
def word32 (s : Stream) : Nat × Stream := (leNat (fill G s 4).1, s.skip 4)

/-- `random_u64`, `next_u64`: eight bytes as a little-endian number. -/
def word64 (s : Stream) : Nat × Stream := (leNat (fill G s 8).1, s.skip 8)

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
noncomputable def below (s : Stream) (bound : Nat) : Option (Nat × Stream) :=
  if bound = 0 then some (0, s)
  else if h : ∃ k, Accepts G s bound k then
    some (wordAt G s (Nat.find h) % bound, s.skip (8 * (Nat.find h + 1)))
  else none

/-- `random_f64`: the IEEE 754 binary64 bits of the high 53 bits of a word
divided by 2^53. For a nonzero value `v` with `k = log2 v`, the biased
exponent is 970 + k and the fraction field is `v` without its leading one,
shifted to 52 bits (`unitBits_normal`). -/
def unitBits (w : Nat) : Nat :=
  let v := w / 2 ^ 11
  if v = 0 then 0 else (970 + Nat.log2 v) * 2 ^ 52 + (v - 2 ^ Nat.log2 v) * 2 ^ (52 - Nat.log2 v)

/-- `random_f64`: one 64-bit word, as `unitBits`. -/
def unitDraw (s : Stream) : Nat × Stream := (unitBits (word64 G s).1, s.skip 8)

/-- `PartialEq for Stream`: the same bytes remain to be drawn. -/
def Same (s t : Stream) : Prop :=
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

theorem below_lt (s : Stream) (bound v : Nat) (s' : Stream) (h0 : 0 < bound)
    (h : below G s bound = some (v, s')) : v < bound := by
  unfold below at h
  split_ifs at h with hb hx
  · omega
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact Nat.mod_lt _ h0

/-- A zero bound draws nothing. -/
theorem below_zero (s : Stream) : below G s 0 = some (0, s) := by
  simp [below]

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

theorem mod_of_lt_double (y b : Nat) (h : y < 2 * b) : y % b = if y < b then y else y - b := by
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
theorem below_uniform (bound v : Nat) (h0 : 0 < bound) (hb : bound ≤ 2 ^ 64) (hv : v < bound) :
    residueCount bound v (threshold bound) (2 ^ 64 - threshold bound) = 2 ^ 64 / bound := by
  rw [threshold_eq bound h0 hb]
  have hq : 2 ^ 64 - 2 ^ 64 % bound = 2 ^ 64 / bound * bound := by
    have := Nat.div_add_mod (2 ^ 64) bound
    rw [Nat.mul_comm]
    omega
  rw [hq, residueCount_periods _ _ _ _ h0 hv]

/-- `random_f64` gives the binary64 number `v / 2^53` for the word's high 53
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
  | word32
  | word64
  | unit
  | below (bound : Nat)
  | fork

/-- What one operation gives back. -/
inductive Out where
  | bytes (b : Bytes)
  | value (n : Nat)
  | child (s : Stream)

/-- One operation; `none` is a rejection loop that never ends. -/
noncomputable def step (s : Stream) : Op → Option (Out × Stream)
  | .fill n => some (.bytes (fill G s n).1, (fill G s n).2)
  | .word32 => some (.value (word32 G s).1, (word32 G s).2)
  | .word64 => some (.value (word64 G s).1, (word64 G s).2)
  | .unit => some (.value (unitDraw G s).1, (unitDraw G s).2)
  | .below bound => (below G s bound).map fun r => (.value r.1, r.2)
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
  | word32 => simp [step] at h; exact ⟨4, by rw [← h.2]; rfl⟩
  | word64 => simp [step] at h; exact ⟨8, by rw [← h.2]; rfl⟩
  | unit => simp [step] at h; exact ⟨8, by rw [← h.2]; rfl⟩
  | below bound =>
    simp only [step, Option.map_eq_some_iff] at h
    obtain ⟨⟨v, t⟩, hb, he⟩ := h
    simp only [Prod.mk.injEq] at he
    rw [← he.2]
    unfold below at hb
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
  | below bound =>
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
  | word32 =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [step, word32, fill, Stream.skip, Nat.add_sub_cancel_left] at ht ⊢
    rw [ht]
  | word64 =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [step, word64, fill, Stream.skip, Nat.add_sub_cancel_left] at ht ⊢
    rw [ht]
  | unit =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [step, unitDraw, word64, fill, Stream.skip, Nat.add_sub_cancel_left] at ht ⊢
    rw [ht]
  | fork =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [step, fork, Stream.skip, Nat.add_sub_cancel_left] at ht ⊢
    have : childSeed G t = childSeed G s := Seed.ext (by simp only [childSeed]; exact ht)
    rw [this]
  | below bound =>
    simp only [step, Option.map_eq_some_iff] at h
    obtain ⟨⟨v, u⟩, hb, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [step, Option.map_eq_some_iff]
    unfold below at hb ⊢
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
abbrev World := Nat → Stream

/-- An operation on a world: an operation on stream `i`, or a fork of stream
`parent` whose child is installed as stream `child`. -/
inductive WOp where
  | act (i : Nat) (op : Op)
  | spawn (parent child : Nat)

/-- One world operation; outputs are tagged with the stream they came from. -/
noncomputable def wstep (w : World) : WOp → Option ((Nat × Out) × World)
  | .act i op => (step G (w i) op).map fun r => ((i, r.1), Function.update w i r.2)
  | .spawn i j =>
    some ((i, .child (fork G (w i)).1),
      Function.update (Function.update w i (fork G (w i)).2) j (fork G (w i)).1)

/-- World operations in order. -/
noncomputable def wrun : World → List WOp → Option (List (Nat × Out) × World)
  | w, [] => some ([], w)
  | w, op :: ops =>
    match wstep G w op with
    | none => none
    | some (out, w') => (wrun w' ops).map fun r => (out :: r.1, r.2)

/-- The operations a world operation applies to stream `k`. -/
def WOp.touch (k : Nat) : WOp → Option Op
  | .act i op => if i = k then some op else none
  | .spawn i _ => if i = k then some .fork else none

/-- Isolation: as long as nothing installs a new stream at `k`, what stream
`k` gives back in a world run is what it gives back when it alone runs its
own operations, whatever the other streams do in between. -/
theorem isolated (k : Nat) (ops : List WOp) (w : World) (outs : List (Nat × Out)) (w' : World)
    (hk : ∀ i, WOp.spawn i k ∉ ops) (h : wrun G w ops = some (outs, w')) :
    run G (w k) (ops.filterMap (WOp.touch k)) =
      some ((outs.filter (fun o => o.1 = k)).map Prod.snd, w' k) := by
  induction ops generalizing w outs with
  | nil => simp [wrun] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | cons op ops ih =>
    have hk' : ∀ i, WOp.spawn i k ∉ ops := fun i hi => hk i (List.mem_cons_of_mem _ hi)
    simp only [wrun] at h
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
        simp only [wstep, Option.map_eq_some_iff] at hst
        obtain ⟨⟨o1, s1⟩, hs, he⟩ := hst
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        by_cases hik : i = k
        · subst hik
          simp only [List.filterMap_cons, WOp.touch, ↓reduceIte, run, hs, List.filter_cons,
            decide_true, List.map_cons]
          rw [Function.update_self] at ihr
          rw [ihr]
          rfl
        · simp only [List.filterMap_cons, WOp.touch, hik, ↓reduceIte, List.filter_cons,
            decide_false]
          rw [Function.update_of_ne (Ne.symm hik)] at ihr
          simpa using ihr
      | spawn i j =>
        simp only [wstep, Option.some.injEq, Prod.mk.injEq] at hst
        obtain ⟨rfl, rfl⟩ := hst
        have hjk : j ≠ k := by
          rintro rfl
          exact hk i (List.mem_cons_self ..)
        rw [Function.update_of_ne (Ne.symm hjk)] at ihr
        by_cases hik : i = k
        · subst hik
          simp only [List.filterMap_cons, WOp.touch, ↓reduceIte, run, step, List.filter_cons,
            decide_true, List.map_cons]
          rw [Function.update_self] at ihr
          rw [ihr]
          rfl
        · simp only [List.filterMap_cons, WOp.touch, hik, ↓reduceIte, List.filter_cons,
            decide_false]
          rw [Function.update_of_ne (Ne.symm hik)] at ihr
          simpa using ihr

end

/-! ## Draws -/

/-- A draw: a computation on a stream that may run forever (`none`). -/
abbrev Draw := StateT Stream Option

section
variable (G : Generator)

/-- `n` bytes from the stream. -/
def take (n : Nat) : Draw Bytes := fun s => some (fill G s n)

/-- A uniform number below `bound` (`below`). -/
noncomputable def uniform (bound : Nat) : Draw Nat := fun s => below G s bound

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

/-- A connection's draws: the engine function `f` on states `E`, whose
connection stream is `view`, realizes the spec draw `d e`: it gives the same
value and leaves the stream where the spec does, and runs forever exactly
when the spec does. -/
def Realizes {E α : Type} (view : E → Stream) (f : E → Option (α × E)) (d : E → Draw α) : Prop :=
  ∀ e, match d e (view e) with
    | some (a, s') => ∃ e', f e = some (a, e') ∧ view e' = s'
    | none => f e = none

end

/-! ## TCP initial sequence numbers (RFC 9293 3.4.1, RFC 6528) -/

/-- RFC 9293 3.4.1 (MUST-8): "a 32-bit counter that typically increments at
least once every roughly 4 microseconds". The clock counts world ticks in
units of `period`; the period is the choice. -/
structure IsnClock where
  period : Nat
  period_pos : 0 < period

/-- RFC 9293 3.4.1: M, the clock at world time `t`, wrapping at 2^32. -/
def IsnClock.value (c : IsnClock) (t : Nat) : Nat := t / c.period % 2 ^ 32

/-- RFC 9293 3.4.1: the recommended clock ticks every 4 microseconds, for a
world clock with `ticksPerMicrosecond` ticks per microsecond. -/
def IsnClock.Recommended (c : IsnClock) (ticksPerMicrosecond : Nat) : Prop :=
  c.period = 4 * ticksPerMicrosecond

/-- RFC 9293 3.4.1: "the connection's identifying parameters (localip,
localport, remoteip, remoteport)". -/
structure SocketPair where
  localAddress : Bytes
  localPort : Nat
  remoteAddress : Bytes
  remotePort : Nat

/-- RFC 9293 3.4.1 and RFC 6528 3: F(), a pseudorandom function of the key
and the socket pair. Which function is a choice (RFC 6528: "MD5 would be a
good choice"). -/
abbrev IsnFunction := Bytes → SocketPair → Nat

/-- RFC 9293 3.4.1 (SHLD-1) and RFC 6528 3: ISN = M + F(localip, localport,
remoteip, remoteport, secretkey), modulo 2^32. -/
def isn (c : IsnClock) (F : IsnFunction) (key : Bytes) (t : Nat) (p : SocketPair) : Nat :=
  (c.value t + F key p) % 2 ^ 32

/-- RFC 9293 3.4.1 (MUST-9) and RFC 6528 3: the secret key is drawn from the
engine's stream when the engine is created ("Key lengths of 128 bits should
be adequate": `keyLength` 16 or more). -/
def isnKey (G : Generator) (keyLength : Nat) : Draw Bytes := take G keyLength

/-- RFC 9293 3.4.1: two incarnations of one connection get ISNs as far apart
as the clock moved, modulo 2^32; F() only shifts each connection's ISN
space. -/
theorem isn_difference (c : IsnClock) (F : IsnFunction) (key : Bytes) (p : SocketPair) (t t' : Nat) :
    (isn c F key t' p + 2 ^ 32 - isn c F key t p) % 2 ^ 32 =
      (c.value t' + 2 ^ 32 - c.value t) % 2 ^ 32 := by
  unfold isn
  have h1 : c.value t < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have h2 : c.value t' < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  omega

/-! ## DNS query IDs and source ports (RFC 5452 9.2) -/

/-- RFC 5452 9.2: "Use an unpredictable query ID for outgoing queries,
utilizing the full range available (0-65535)": two drawn bytes. -/
def queryId (G : Generator) : Draw Nat := do
  let b ← take G 2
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
of multiple outstanding queries": the source ports of the outstanding
queries are pairwise different. -/
def DistinctSourcePorts (ports : List Nat) : Prop := ports.Nodup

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

/-- RFC 5452 9.2: a resolver's source ports come from "the range of available
ports (53, or 1024 and above)"; a range here is the part from 1024 up. -/
def DnsPortRange (r : PortRange) : Prop := 1024 ≤ r.low

/-- RFC 6056 3.3.3: what F() and G() are computed from: "the local IP
address, remote IP address, remote port". -/
structure Destination where
  localAddress : Bytes
  remoteAddress : Bytes
  remotePort : Nat

/-- RFC 6056 3.3.3 and 3.3.4: a keyed hash of the destination (F or G);
which hash is a choice ("a cryptographic hash function like MD5"). -/
abbrev PortHash := Bytes → Destination → Nat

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
  let i ← uniform G r.count
  pure (scanUp r suitable r.count (r.low + i))

/-- RFC 6056 3.3.2, Algorithm 2: a random port for each of up to `count`
tries. -/
noncomputable def alg2 (r : PortRange) (suitable : Nat → Bool) : Nat → Draw (Option Nat)
  | 0 => pure none
  | c + 1 => do
    let i ← uniform G r.count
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

/-- RFC 6056 3.3.4: "table[i] = random() % 65536" for each entry, at
creation. -/
def alg4Table (tableLength : Nat) : Draw (List Nat) :=
  (List.range tableLength).mapM fun _ => do
    let b ← take G 2
    pure (leNat b)

/-- RFC 6056 3.3.5, Algorithm 5: next_ephemeral grows by a random increment
in 1..N on each try. -/
noncomputable def alg5 (r : PortRange) (suitable : Nat → Bool) (N : Nat) :
    Nat → Nat → Draw (Option Nat × Nat)
  | 0, next => pure (none, next)
  | c + 1, next => do
    let inc ← uniform G N
    let next' := (next + inc + 1) % 2 ^ 32
    let port := r.low + next' % r.count
    if suitable port then pure (some port, next') else alg5 r suitable N c next'

/-- RFC 6056 3.3.5: "next_ephemeral = random() % 65536" at creation. -/
def alg5Start : Draw Nat := do
  let b ← take G 2
  pure (leNat b)

end

/-- RFC 6056 3.3: the five algorithms, with their parameters. -/
inductive PortAlgorithm where
  /-- Algorithm 1, simple port randomization. -/
  | simple
  /-- Algorithm 2, another simple port randomization. -/
  | redraw
  /-- Algorithm 3, simple hash-based selection: F and its key. -/
  | hashed (F : PortHash) (key : Bytes)
  /-- Algorithm 4, double-hash selection: F, G, their keys, TABLE_LENGTH. -/
  | doubleHashed (F H : PortHash) (key₁ key₂ : Bytes) (tableLength : Nat)
  /-- Algorithm 5, random increments: N. -/
  | randomIncrements (N : Nat)

/-- RFC 6056 5: "Systems that support numerous applications resulting in
large lists of unavailable ports, or that use the IANA Registered Ports
without modification, MUST NOT use Algorithm 1." Whether a list is large is
not decidable from a configuration, so Algorithm 1 is never chosen;
Algorithm 2 replaces it without its bias. Algorithm 4 needs a table and
Algorithm 5 a positive N. -/
def PortAlgorithm.Allowed : PortAlgorithm → Prop
  | .simple => False
  | .redraw => True
  | .hashed _ _ => True
  | .doubleHashed _ _ _ _ tableLength => 0 < tableLength
  | .randomIncrements N => 0 < N

/-- The engine-wide state of port selection: next_ephemeral (Algorithms 3
and 5) and table[] (Algorithm 4). -/
structure PortState where
  next : Nat
  table : List Nat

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
  | .hashed F key, some d =>
    pure ((alg3 r suitable (F key d) r.count st.next).1,
      { st with next := (alg3 r suitable (F key d) r.count st.next).2 })
  | .doubleHashed F H key₁ key₂ tableLength, some d =>
    let index := H key₂ d % tableLength
    let result := alg4 r suitable (F key₁ d) r.count (st.table.getD index 0)
    pure (result.1, { st with table := st.table.set index result.2 })
  | .randomIncrements N, _ => do
    let result ← alg5 G r suitable N r.count st.next
    pure (result.1, { st with next := result.2 })
  | .hashed _ _, none => do
    let p ← alg2 G r suitable r.count
    pure (p, st)
  | .doubleHashed _ _ _ _ _, none => do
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
    (h : uniform G r.count s = some (i, s')) : r.low ≤ r.low + i ∧ r.low + i ≤ r.high := by
  have := below_lt G s r.count i s' r.count_pos h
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

/-- RFC 6056 2.2: a selected port passed check_suitable_port (so its
five-tuple is unique) and lies in the configured range. -/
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
  | hashed F key =>
    cases d with
    | none => exact h2 s s' h
    | some d =>
      simp only [selectPort, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨hp, -⟩, -⟩ := h
      exact alg3_sound r suitable _ _ _ p _ (Prod.ext hp rfl)
  | doubleHashed F H key₁ key₂ tableLength =>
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

/-- RFC 9000 19.15 and 17.2: an issued connection ID is 1 to 20 bytes. -/
def CidLength (len : Nat) : Prop := 1 ≤ len ∧ len ≤ 20

/-- RFC 9000 7.2: a client's first Destination Connection ID: "an
unpredictable value. This Destination Connection ID MUST be at least 8 bytes
in length." -/
def initialDestinationId (len : Nat) : Draw Bytes := take G len

/-- RFC 9000 7.2 and 17.2: the first Destination Connection ID is 8 to 20
bytes. -/
def InitialDcidLength (len : Nat) : Prop := 8 ≤ len ∧ len ≤ 20

/-- RFC 9000 8.2.1: "The endpoint MUST use unpredictable data in every
PATH_CHALLENGE frame": 8 drawn bytes per frame. -/
def pathChallengeData : Draw Bytes := take G 8

/-- RFC 9000 8.1.4: "An address validation token MUST be difficult to guess.
Including a random value with at least 128 bits of entropy in the token
would be sufficient": the token's random part. -/
def tokenNonce (len : Nat) : Draw Bytes := take G len

/-- RFC 9000 8.1.4: the random part is at least 16 bytes. -/
def TokenNonceLength (len : Nat) : Prop := 16 ≤ len

/-- RFC 9000 10.3: the Unpredictable Bits of a Stateless Reset, which
"SHOULD be indistinguishable from random". -/
def resetFiller (len : Nat) : Draw Bytes := take G len

/-- RFC 9000 10.3.2: how stateless reset tokens are made, a choice: a random
token per connection ID, or a pseudorandom function of a static key and the
connection ID. -/
inductive ResetTokens where
  | random
  | keyed (prf : Bytes → Bytes → Bytes) (key : Bytes)

/-- RFC 9000 10.3.2: a keyed function gives 16-byte tokens. -/
def ResetTokens.Valid : ResetTokens → Prop
  | .random => True
  | .keyed prf key => ∀ cid, (prf key cid).length = 16

/-- RFC 9000 10.3 and 10.3.2: "The stateless reset token MUST be difficult to
guess"; "a 16-byte value". -/
def resetToken (src : ResetTokens) (cid : Bytes) : Draw Bytes :=
  match src with
  | .random => take G 16
  | .keyed prf key => pure (prf key cid)

/-- RFC 9000 17.4: disable the spin bit "for a random selection of at least
one in every 16 network paths, or for one in every 16 connection IDs": the
denominator is at most 16. -/
def SpinDenominator (d : Nat) : Prop := 1 ≤ d ∧ d ≤ 16

/-- RFC 9000 17.4: disabled with probability 1/d for this path or
connection ID. -/
noncomputable def spinDisabled (d : Nat) : Draw Bool := do
  let v ← uniform G d
  pure (v = 0)

/-- RFC 9000 17.4: "It is RECOMMENDED that endpoints set the spin bit to a
random value": the low bit of one drawn byte. -/
def spinValue : Draw Bool := do
  let b ← take G 1
  pure ((b.headD (byte 0)).val % 2 = 1)

end

/-! ## TLS 1.3 (RFC 8446) -/

section
variable (G : Generator)

/-- RFC 8446 4.1.2: "random: 32 bytes generated by a secure random number
generator". -/
def clientRandom : Draw Bytes := take G 32

/-- RFC 8446 4.1.2: in compatibility mode "a client not offering a pre-TLS 1.3
session MUST generate a new 32-byte value", which "SHOULD be unpredictable". -/
def legacySessionId : Draw Bytes := take G 32

/-- RFC 8446 4.1.3: ServerHello.random is 32 drawn bytes, from the server's
own stream, so "generated independently of the ClientHello.random". When
negotiating TLS 1.2 or below, "the last 8 bytes MUST be overwritten" with
`sentinel` (the TLS spec's value); "the remaining bytes MUST be random". -/
def serverRandom (sentinel : Option Bytes) : Draw Bytes := do
  let r ← take G 32
  pure (match sentinel with
    | none => r
    | some s => r.take 24 ++ s)

/-- RFC 8446 4.1.3: only the last 8 bytes are overwritten; the first 24 are
always the drawn bytes. -/
theorem serverRandom_prefix (sentinel : Option Bytes) (s : Stream) (r : Bytes) (s' : Stream)
    (h : serverRandom G sentinel s = some (r, s')) :
    r.take 24 = (fill G s 32).1.take 24 ∧ s' = s.skip 32 := by
  simp only [serverRandom, take, bind, StateT.bind, Option.bind_eq_some_iff, pure,
    StateT.pure] at h
  obtain ⟨⟨b, t⟩, hb, he⟩ := h
  simp only [Option.some.injEq] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨?_, rfl⟩
  cases sentinel with
  | none => rfl
  | some x => simp [fill]

/-- RFC 8446 4.6.1: "ticket_age_add: A securely generated, random 32-bit
value ... The server MUST generate a fresh value for each ticket". -/
def ticketAgeAdd : Draw Nat := do
  let b ← take G 4
  pure (leNat b)

/-- RFC 8446 4.3.2: a certificate_request_context for post-handshake
authentication: "MUST be unique within the scope of this connection" and
"SHOULD make the context unpredictable"; `used` holds the contexts of the
connection so far. -/
noncomputable def requestContext (used : List Bytes) (len : Nat) : Draw Bytes :=
  drawFresh G used len

end

/-! ## RFC test vectors and examples -/

/-- RFC 8439 2.1.1: the quarter round test vector. -/
example : quarter [0x11111111, 0x01020304, 0x9b8d6f43, 0x01234567] 0 1 2 3 =
    [0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb] := by
  decide +kernel

/-- RFC 8439 2.3.2: the block function test vector (key 00..1f, block count
1, nonce 00:00:00:09:00:00:00:4a:00:00:00:00). -/
example : chachaBlock (List.range 32) 1 0x09000000 0x4a000000 0 =
    [0x10, 0xf1, 0xe7, 0xe4, 0xd1, 0x3b, 0x59, 0x15, 0x50, 0x0f, 0xdd, 0x1f, 0xa3, 0x20, 0x71, 0xc4,
     0xc7, 0xd1, 0xf4, 0xc7, 0x33, 0xc0, 0x68, 0x03, 0x04, 0x22, 0xaa, 0x9a, 0xc3, 0xd4, 0x6c, 0x4e,
     0xd2, 0x82, 0x64, 0x46, 0x07, 0x9f, 0xaa, 0x09, 0x14, 0xc2, 0xd7, 0x05, 0xd9, 0x8b, 0x02, 0xa2,
     0xb5, 0x12, 0x9c, 0xd1, 0xde, 0x16, 0x4e, 0xb9, 0xcb, 0xd0, 0x83, 0xe8, 0xa2, 0x50, 0x3c, 0x4e] := by
  decide +kernel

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
example : (fill chacha20 (Stream.new zeroSeed) 4).1.map (·.val) = vector1.take 4 := by
  decide +kernel

/-- Bytes 62 to 65 cross from block 0 (test vector 1) into block 1 (test
vector 2). -/
example : (fill chacha20 ((Stream.new zeroSeed).skip 62) 4).1.map (·.val) =
    vector1.drop 62 ++ vector2.take 2 := by
  decide +kernel

/-- A fork's child is seeded with the parent's first 32 bytes, and the parent
then gives bytes 32 onward. -/
example : ((fork chacha20 (Stream.new zeroSeed)).1.seed.bytes.take 2).map (·.val) =
    vector1.take 2 := by
  decide +kernel
example : (fill chacha20 (fork chacha20 (Stream.new zeroSeed)).2 2).1.map (·.val) =
    (vector1.drop 32).take 2 := by
  decide +kernel

/-- `random_u64` on the zero seed reads 76 b8 e0 ad a0 f1 3d 90 little-endian. -/
example : (word64 chacha20 (Stream.new zeroSeed)).1 = 0x903df1a0ade0b876 := by
  decide +kernel

/-- RFC 5452 9.2: the first query ID from the zero seed is bytes 76 b8,
little-endian. -/
example : (queryId chacha20 (Stream.new zeroSeed)).map Prod.fst = some 0xb876 := by
  simp only [queryId, take, bind, StateT.bind, Option.bind, pure, StateT.pure, Option.map]
  decide +kernel

/-- A query ID made by incrementing a counter is not the spec's ID: the
second ID from the zero seed is bytes e0 ad, not 0xb876 + 1. -/
example : (fill chacha20 ((Stream.new zeroSeed).skip 2) 2).1.map (·.val) ≠ [0x77, 0xb8] := by
  decide +kernel

/-- RFC 9293 3.4.1: a 4-microsecond clock on a 1-microsecond world tick reads
250 at 1000 ticks, and wraps after 2^32 periods. -/
example : (⟨4, by decide⟩ : IsnClock).value 1000 = 250 := by decide
example : (⟨4, by decide⟩ : IsnClock).value (4 * 2 ^ 32 + 8) = 2 := by decide

/-- RFC 9293 3.4.1: with F giving `2^32 - 1` for a pair, the ISN at clock
value 250 wraps to 249. -/
example (key : Bytes) (p : SocketPair) :
    isn ⟨4, by decide⟩ (fun _ _ => 2 ^ 32 - 1) key 1000 p = 249 := by
  simp [isn, IsnClock.value]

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

/-- RFC 6056 5: Algorithm 1 is never an allowed choice. -/
example : ¬ PortAlgorithm.Allowed .simple := fun h => h

/-- RFC 9000 7.2: a 4-byte first Destination Connection ID is too short. -/
example : ¬ InitialDcidLength 4 := by unfold InitialDcidLength; decide

/-- RFC 9000 17.4: disabling for one in 32 paths is not enough. -/
example : ¬ SpinDenominator 32 := by unfold SpinDenominator; decide

/-- RFC 8446 4.1.3: negotiating TLS 1.2, the last 8 bytes of the server
random are 44 4F 57 4E 47 52 44 01 ("DOWNGRD" and 01); the first bytes are
the drawn ones. -/
example : (serverRandom chacha20 (some ([0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x01].map byte))
    (Stream.new zeroSeed)).map (fun r => (r.1.drop 24).map (·.val)) =
      some [0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x01] := by
  simp only [serverRandom, take, bind, StateT.bind, Option.bind, pure, StateT.pure, Option.map]
  decide +kernel
example : (serverRandom chacha20 (some ([0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x01].map byte))
    (Stream.new zeroSeed)).map (fun r => (r.1.take 2).map (·.val)) = some (vector1.take 2) := by
  simp only [serverRandom, take, bind, StateT.bind, Option.bind, pure, StateT.pure, Option.map]
  decide +kernel

/-! ## Obligations of core's stream -/

/-- Core's stream, as an implementation presents it: its states, the stream
each state stands for (`view`, a conversion), and the Rust API. Results are
`none` when the call does not return. -/
structure Implementation where
  Machine : Type
  view : Machine → Stream
  new : Seed → Machine
  clone : Machine → Machine
  fill : Machine → Nat → Option (Bytes × Machine)
  word32 : Machine → Option (Nat × Machine)
  word64 : Machine → Option (Nat × Machine)
  unit : Machine → Option (Nat × Machine)
  below : Machine → Nat → Option (Nat × Machine)
  fork : Machine → Option (Machine × Machine)
  eq : Machine → Machine → Bool

/-- The states reachable through the API from `new`. -/
inductive Implementation.Reached (i : Implementation) : i.Machine → Prop
  | new (seed : Seed) : Reached i (i.new seed)
  | clone {m : i.Machine} : Reached i m → Reached i (i.clone m)
  | fill {m m' : i.Machine} {n : Nat} {b : Bytes} :
      Reached i m → i.fill m n = some (b, m') → Reached i m'
  | word32 {m m' : i.Machine} {v : Nat} : Reached i m → i.word32 m = some (v, m') → Reached i m'
  | word64 {m m' : i.Machine} {v : Nat} : Reached i m → i.word64 m = some (v, m') → Reached i m'
  | unit {m m' : i.Machine} {v : Nat} : Reached i m → i.unit m = some (v, m') → Reached i m'
  | uniform {m m' : i.Machine} {bound v : Nat} :
      Reached i m → i.below m bound = some (v, m') → Reached i m'
  | forkChild {m c m' : i.Machine} : Reached i m → i.fork m = some (c, m') → Reached i c
  | forkParent {m c m' : i.Machine} : Reached i m → i.fork m = some (c, m') → Reached i m'

/-- What core's stream must prove, for every generator it is given (the
generator is a parameter of the Rust type, proved over any implementation
of it). Each field is one obligation, about reachable states. -/
structure Obligations (G : Generator) (i : Implementation) : Prop where
  /-- `Stream::new` is the stream at position zero of the seed. -/
  new_view : ∀ seed, i.view (i.new seed) = Stream.new seed
  /-- `clone` is the same stream. -/
  clone_view : ∀ m, i.Reached m → i.view (i.clone m) = i.view m
  /-- `fill` (and `fill_bytes`) draws `fill G`, for every length a slice can
  have here. -/
  fill_spec : ∀ n, n < 2 ^ 32 →
    ∀ m, i.Reached m → ∃ m', i.fill m n = some ((fill G (i.view m) n).1, m') ∧
      i.view m' = (fill G (i.view m) n).2
  /-- `next_u32`. -/
  word32_spec : ∀ m, i.Reached m → ∃ m', i.word32 m = some ((word32 G (i.view m)).1, m') ∧
    i.view m' = (word32 G (i.view m)).2
  /-- `random_u64` and `next_u64`. -/
  word64_spec : ∀ m, i.Reached m → ∃ m', i.word64 m = some ((word64 G (i.view m)).1, m') ∧
    i.view m' = (word64 G (i.view m)).2
  /-- `random_f64`, as its bits. -/
  unit_spec : ∀ m, i.Reached m → ∃ m', i.unit m = some ((unitDraw G (i.view m)).1, m') ∧
    i.view m' = (unitDraw G (i.view m)).2
  /-- `random_below`, for every 64-bit bound: the spec's value when the loop
  ends, and no return when it does not. -/
  below_spec : ∀ bound, bound < 2 ^ 64 → ∀ m, i.Reached m →
    match below G (i.view m) bound with
    | some (v, s') => ∃ m', i.below m bound = some (v, m') ∧ i.view m' = s'
    | none => i.below m bound = none
  /-- `Stream::fork`. -/
  fork_spec : ∀ m, i.Reached m → ∃ c m', i.fork m = some (c, m') ∧
    i.view c = (fork G (i.view m)).1 ∧ i.view m' = (fork G (i.view m)).2
  /-- Equal streams have the same bytes left to draw. -/
  eq_sound : ∀ m n, i.Reached m → i.Reached n → i.eq m n = true →
    Same G (i.view m) (i.view n)
  /-- A stream equals any state that stands for the same stream. -/
  eq_complete : ∀ m n, i.Reached m → i.Reached n → i.view m = i.view n → i.eq m n = true

/-! ## Obligations of engines that draw -/

/-- RFC 9293 3.4.1 and RFC 6528 3: a TCP engine's ISNs. `drawKey` is the
step of engine creation that draws the key from the engine's stream `view`;
`iss key t p` is the engine's initial send sequence number. -/
structure IsnImplementation where
  Engine : Type
  view : Engine → Stream
  clock : IsnClock
  F : IsnFunction
  keyLength : Nat
  drawKey : Engine → Option (Bytes × Engine)
  iss : Bytes → Nat → SocketPair → Nat

/-- What a TCP engine proves about its ISNs, for the generator `G`. -/
structure IsnObligations (G : Generator) (i : IsnImplementation) : Prop where
  /-- RFC 6528 3: a key of at least 128 bits. -/
  key_length : 16 ≤ i.keyLength
  /-- RFC 9293 3.4.1 (MUST-9): the key is drawn from the engine's stream. -/
  key_drawn : Realizes i.view i.drawKey (fun _ => isnKey G i.keyLength)
  /-- RFC 9293 3.4.1 (MUST-8, SHLD-1): ISN = M + F(pair, key). -/
  iss_eq : ∀ key t p, i.iss key t p = isn i.clock i.F key t p

/-- RFC 5452 9.2 and RFC 6056: a resolver's or transport's source ports.
`select e d` picks a port for destination `d` from engine state `e`, whose
stream is `view`, whose check_suitable_port is `suitable e` and whose
port-selection state is `portState e`. -/
structure PortImplementation where
  Engine : Type
  view : Engine → Stream
  algorithm : PortAlgorithm
  range : PortRange
  suitable : Engine → Nat → Bool
  portState : Engine → PortState
  select : Engine → Option Destination → Option (Option Nat × Engine)

/-- What an engine proves about its source ports. -/
structure PortObligations (G : Generator) (i : PortImplementation) : Prop where
  /-- RFC 6056 5 and 3.3: an allowed algorithm. -/
  allowed : i.algorithm.Allowed
  /-- RFC 6056 3.3: the port and the new selection state are those of the
  algorithm. -/
  select_spec : ∀ d, Realizes i.view
    (fun e => (i.select e d).map fun r => ((r.1, i.portState r.2), r.2))
    (fun e => selectPort G i.algorithm i.range (i.suitable e) d (i.portState e))

/-- The other draws of the table, each by the stream of the connection that
makes it. An engine that makes one of these values gives the function that
makes it; `none` there means the engine never makes that value. -/
structure DrawImplementation where
  Row : Type
  view : Row → Stream
  queryId : Option (Row → Option (Nat × Row))
  issued : Row → List Bytes
  cidLength : Nat
  issueConnectionId : Option (Row → Option (Bytes × Row))
  initialDcidLength : Nat
  initialDestinationId : Option (Row → Option (Bytes × Row))
  pathChallengeData : Option (Row → Option (Bytes × Row))
  tokenNonceLength : Nat
  tokenNonce : Option (Row → Option (Bytes × Row))
  resetTokens : ResetTokens
  resetToken : Option (Row → Bytes → Option (Bytes × Row))
  spinDenominator : Nat
  spinDisabled : Option (Row → Option (Bool × Row))
  clientRandom : Option (Row → Option (Bytes × Row))
  legacySessionId : Option (Row → Option (Bytes × Row))
  serverRandom : Option (Row → Option Bytes → Option (Bytes × Row))
  ticketAgeAdd : Option (Row → Option (Nat × Row))
  usedContexts : Row → List Bytes
  contextLength : Nat
  requestContext : Option (Row → Option (Bytes × Row))

/-- What an engine proves about the values it draws. -/
structure DrawObligations (G : Generator) (i : DrawImplementation) : Prop where
  /-- RFC 5452 9.2. -/
  queryId : ∀ f, i.queryId = some f → Realizes i.view f (fun _ => Entropy.queryId G)
  /-- RFC 9000 5.1: fresh among the IDs issued on the connection. -/
  cid_length : i.issueConnectionId.isSome → CidLength i.cidLength
  issueConnectionId : ∀ f, i.issueConnectionId = some f →
    Realizes i.view f (fun r => Entropy.issueConnectionId G (i.issued r) i.cidLength)
  /-- RFC 9000 5.1: an issued ID is remembered for the rest of the
  connection. -/
  issued_kept : ∀ f r c r', i.issueConnectionId = some f → f r = some (c, r') →
    i.issued r' = i.issued r ++ [c]
  /-- RFC 9000 7.2. -/
  initial_length : i.initialDestinationId.isSome → InitialDcidLength i.initialDcidLength
  initialDestinationId : ∀ f, i.initialDestinationId = some f →
    Realizes i.view f (fun _ => Entropy.initialDestinationId G i.initialDcidLength)
  /-- RFC 9000 8.2.1. -/
  pathChallengeData : ∀ f, i.pathChallengeData = some f →
    Realizes i.view f (fun _ => Entropy.pathChallengeData G)
  /-- RFC 9000 8.1.4. -/
  token_length : i.tokenNonce.isSome → TokenNonceLength i.tokenNonceLength
  tokenNonce : ∀ f, i.tokenNonce = some f →
    Realizes i.view f (fun _ => Entropy.tokenNonce G i.tokenNonceLength)
  /-- RFC 9000 10.3.2. -/
  reset_valid : i.resetToken.isSome → i.resetTokens.Valid
  resetToken : ∀ f cid, i.resetToken = some f →
    Realizes i.view (fun r => f r cid) (fun _ => Entropy.resetToken G i.resetTokens cid)
  /-- RFC 9000 17.4. -/
  spin_denominator : i.spinDisabled.isSome → SpinDenominator i.spinDenominator
  spinDisabled : ∀ f, i.spinDisabled = some f →
    Realizes i.view f (fun _ => Entropy.spinDisabled G i.spinDenominator)
  /-- RFC 8446 4.1.2. -/
  clientRandom : ∀ f, i.clientRandom = some f → Realizes i.view f (fun _ => Entropy.clientRandom G)
  legacySessionId : ∀ f, i.legacySessionId = some f →
    Realizes i.view f (fun _ => Entropy.legacySessionId G)
  /-- RFC 8446 4.1.3. -/
  serverRandom : ∀ f sentinel, i.serverRandom = some f →
    Realizes i.view (fun r => f r sentinel) (fun _ => Entropy.serverRandom G sentinel)
  /-- RFC 8446 4.6.1. -/
  ticketAgeAdd : ∀ f, i.ticketAgeAdd = some f → Realizes i.view f (fun _ => Entropy.ticketAgeAdd G)
  /-- RFC 8446 4.3.2. -/
  requestContext : ∀ f, i.requestContext = some f →
    Realizes i.view f (fun r => Entropy.requestContext G (i.usedContexts r) i.contextLength)
  /-- RFC 8446 4.3.2: a context is remembered for the rest of the
  connection. -/
  contexts_kept : ∀ f r c r', i.requestContext = some f → f r = some (c, r') →
    i.usedContexts r' = i.usedContexts r ++ [c]

end Entropy
