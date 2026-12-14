module

public import EntropySpec.Streams
public meta import WirePrelude
public meta import CryptoSpec.ChaChaPoly

@[expose] public section

namespace EntropySpec

open Wire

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


end EntropySpec
