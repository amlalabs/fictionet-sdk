module

public import EntropySpec.Protocols
public meta import EntropySpec.Protocols
public meta import WirePrelude
public meta import CryptoSpec.ChaChaPoly

@[expose] public section

namespace EntropySpec

open Wire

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
