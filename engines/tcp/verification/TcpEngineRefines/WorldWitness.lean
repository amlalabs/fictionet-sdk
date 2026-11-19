import TcpEngineRefines.Rel
import EntropySatisfiable

/-! # A world the engine can run in, for every ISS source and connection

Fable's round-10 finding 1: no theorem built a `World`, so every theorem
over `Rel` rested on a premise with no known inhabitant. Fable's round-11
finding 2: the first witness fixed a source whose F() is the constant 0
and a pair with both ends at 0.0.0.0:0, so no world met the spec's
`IssSource.Keyed` (RFC 6528, required by `Conforms` and `HostConforms`).

`plainWorld src pair` is a world for any ISS source and any connection,
with every law of `World` proved: the buffers are byte slices that are
their own view and are cloned as themselves; the services keep no state,
draw the ISS that `src` gives `pair` at the caller's time (RFC 9293 section
3.4.1, `TcpSpec.IssSource.at`), hand out zero-filled buffers of the asked
length, and charge no IP option octets. `world_for` states that every
source and pair has a world. `keyed_world` exhibits a family of sources
meeting `IssSource.Keyed` over core's entropy engine (F() is ChaCha20's keyed
hash of the pair under the key that engine draws from the seed) and gives
each of its sources a world for every pair.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-- A byte slice is its own view. -/
def sliceRef : core.convert.AsRef (Slice U8) (Slice U8) := { as_ref := fun b => ok b }

def sliceMut : core.convert.AsMut (Slice U8) (Slice U8) := { as_mut := fun b => ok (b, fun x => x) }

def sliceClone : core.clone.Clone (Slice U8) := { clone := fun b => ok b }

/-- `n` zero octets. -/
def zeros (n : Usize) : Slice U8 :=
  Slice.from (List.replicate n.val 0#u8) (by simp only [List.length_replicate]; scalar_tac)

/-- The ISS `src` gives `pair` at `now`, as the 32-bit word on the wire. -/
def wireIss (src : TcpSpec.IssSource) (pair : TcpSpec.SocketPair) (now : U64) : U32 :=
  ⟨BitVec.ofNat 32 (TcpSpec.wireSeq ((src.forPair pair).at now.val)).toNat⟩

theorem wireIss_seq (src : TcpSpec.IssSource) (pair : TcpSpec.SocketPair) (now : U64) :
    seq (wireIss src pair now) = TcpSpec.wireSeq ((src.forPair pair).at now.val) := by
  apply UInt32.toNat_inj.mp
  show (UInt32.ofNat (BitVec.ofNat 32
    (TcpSpec.wireSeq ((src.forPair pair).at now.val)).toNat).toNat).toNat = _
  rw [BitVec.toNat_ofNat, UInt32.toNat_ofNat', Nat.mod_mod]
  exact Nat.mod_eq_of_lt (UInt32.toNat_lt _)

/-- Stateless services over byte slices that draw from `src` for `pair`. -/
def plainServices (src : TcpSpec.IssSource) (pair : TcpSpec.SocketPair) :
    types.Services Unit (Slice U8) where
  iss := fun st now => ok (wireIss src pair now, st)
  buffer := fun st len => ok (zeros len, st)
  option_octets := fun _ _ => ok 0#u32

/-- The world of a connection `pair` drawing its ISS from `src`: every law
holds. -/
def plainWorld (src : TcpSpec.IssSource) (pair : TcpSpec.SocketPair) : World (Slice U8) Unit where
  asRef := sliceRef
  asMut := sliceMut
  clone := sliceClone
  services := plainServices src pair
  view := id
  viewed := fun _ => rfl
  cloned := fun b => ⟨b, rfl, rfl⟩
  Writable := fun _ => True
  writeView := fun _ _ => ⟨id, rfl, fun _ _ => ⟨rfl, trivial⟩⟩
  pair := pair
  source := src
  Serves := fun _ => True
  iss := fun st now _ => ⟨wireIss src pair now, st, rfl, wireIss_seq src pair now, trivial⟩
  buffer := fun st len _ => ⟨zeros len, st, rfl, by simp only [zeros, id, Slice.from_val, List.length_replicate], trivial, trivial⟩
  optionOctets := fun _ => 0
  options := fun st r _ => ⟨0#u32, rfl, rfl⟩

/-- Every ISS source and every connection has a world. -/
theorem world_for (src : TcpSpec.IssSource) (pair : TcpSpec.SocketPair) :
    ∃ W : World (Slice U8) Unit, W.source = src ∧ W.pair = pair :=
  ⟨plainWorld src pair, rfl, rfl⟩

/-! ## A keyed ISS family (RFC 6528 section 3)

Fable's round-12 finding 4: `world_for` holds for every source, but no
theorem exhibited a family meeting `IssSource.Keyed`, the premise of
`Conforms` and `HostConforms`. Fable's round-13 finding 1: the first
witness used an entropy model that made no draw but the ISN key, so its
`Separate` half held because there was nothing to separate from.

The entropy model here is core's: `EntropySpec.Satisfiable.engine`, the one
engine that meets every obligation of the entropy spec at once (ISN, ports,
resolver, QUIC and TLS draws; `EntropySpec.Satisfiable.satisfiable`). Its
`Separate` is core's `separate`, over every draw it makes. Its ISN key is the
32 bytes of the seed's keystream at `Secret.isnKey`'s window (position 0,
`secretWindow`), so `IsnKeyDrawn` holds with the key `keyAt isnGenerator
seed 0` (`engine_drawn`). For every seed, `keyedSource seed` has F() the
entropy spec's ChaCha20 keyed hash of the socket pair under that key; the
source receives the pair as `SocketPair.key`, so F() reads the pair back from
it (`pair_key_inj`: the key is injective, RFC 9293 section 3.4.1 asks for a
function of the whole 4-tuple). `keyedSource_iss` shows F() is the keyed
part of the engine's own ISN (`EntropySpec.Satisfiable.iss`) in every state
it reaches from that seed. -/

/-- The key core's entropy engine draws for the ISN from `seed`: its
keystream at position 0. -/
def drawnKey (seed : EntropySpec.Seed) : EntropySpec.Seed :=
  EntropySpec.keyAt TcpProtoSpec.isnGenerator seed 0

/-- Core's entropy engine draws `drawnKey seed` as the ISN key, in a window
apart from every other draw it makes (`EntropySpec.Satisfiable.separate`). -/
theorem engine_drawn (alg : EntropySpec.PortAlgorithm) (rs : EntropySpec.ResetTokenSource)
    (hfit : EntropySpec.Satisfiable.rootStart alg ≤ EntropySpec.keystreamLength)
    (seed : EntropySpec.Seed) :
    TcpProtoSpec.IsnKeyDrawn (EntropySpec.Satisfiable.engine TcpProtoSpec.isnGenerator alg rs) seed
      (drawnKey seed) :=
  ⟨EntropySpec.Satisfiable.separate _ alg rs hfit, fun _ _ => ⟨0, rfl, rfl⟩⟩

theorem split_mul_add {x y x' y' m : Nat} (hy : y < m) (hy' : y' < m)
    (h : x * m + y = x' * m + y') : x = x' ∧ y = y' := by
  have hm : 0 < m := by omega
  have d : ∀ a b, b < m → (a * m + b) / m = a := fun a b hb => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hb, Nat.zero_add]
  have r : ∀ a b, b < m → (a * m + b) % m = b := fun a b hb => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  exact ⟨by rw [← d x y hy, h, d x' y' hy'], by rw [← r x y hy, h, r x' y' hy']⟩

theorem address_key_lt (a : TcpSpec.Address) : a.key < 2 ^ 129 := by
  cases a with
  | v4 v => have := v.toNat_lt; simp only [TcpSpec.Address.key]; omega
  | v6 v => have := v.isLt; simp only [TcpSpec.Address.key]; omega

theorem address_key_inj {a b : TcpSpec.Address} (h : a.key = b.key) : a = b := by
  cases a with
  | v4 v =>
    cases b with
    | v4 w => simp only [TcpSpec.Address.key] at h; congr 1; exact UInt32.toNat_inj.mp (by omega)
    | v6 w => simp only [TcpSpec.Address.key] at h; omega
  | v6 v =>
    cases b with
    | v4 w => simp only [TcpSpec.Address.key] at h; omega
    | v6 w => simp only [TcpSpec.Address.key] at h; congr 1; exact Fin.ext (by omega)

theorem socket_key_inj {a b : TcpSpec.Address} {p q : UInt16}
    (h : a.key * 65536 + p.toNat = b.key * 65536 + q.toNat) : a = b ∧ p = q := by
  obtain ⟨h1, h2⟩ := split_mul_add p.toNat_lt q.toNat_lt h
  exact ⟨address_key_inj h1, UInt16.toNat_inj.mp h2⟩

/-- RFC 9293 section 3.4.1: the key of a socket pair names the pair. -/
theorem pair_key_inj {p q : TcpSpec.SocketPair} (h : p.key = q.key) : p = q := by
  rcases p with ⟨⟨a, pa⟩, ⟨b, pb⟩⟩
  rcases q with ⟨⟨c, pc⟩, ⟨d, pd⟩⟩
  simp only [TcpSpec.SocketPair.key] at h
  have lt : ∀ (x : TcpSpec.Address) (y : UInt16), x.key * 65536 + y.toNat < 2 ^ 129 * 65536 :=
    fun x y => by have := address_key_lt x; have := y.toNat_lt; omega
  rw [Nat.add_assoc, Nat.add_assoc] at h
  obtain ⟨h1, h2⟩ := split_mul_add (lt b pb) (lt d pd) h
  obtain ⟨rfl, rfl⟩ := socket_key_inj h1
  obtain ⟨rfl, rfl⟩ := socket_key_inj h2
  rfl

open Classical in
/-- F() for the engine created from `seed`: the keyed hash of the pair the
key names, under the key drawn from `seed`. -/
noncomputable def keyedSource (seed : EntropySpec.Seed) : TcpSpec.IssSource where
  key := 0
  pair := 0
  keyed _ k := if h : ∃ p : TcpSpec.SocketPair, p.key = k then
      EntropySpec.isnHash TcpProtoSpec.isnGenerator (drawnKey seed) (Classical.choose h).isnInput
    else 0

/-- F() of `keyedSource seed` for a pair is the keyed hash of that pair. -/
theorem keyedSource_pair (seed : EntropySpec.Seed) (k : Nat) (pair : TcpSpec.SocketPair) :
    (keyedSource seed).keyed k pair.key =
      EntropySpec.isnHash TcpProtoSpec.isnGenerator (drawnKey seed) pair.isnInput := by
  simp only [keyedSource]
  split
  · next h => rw [pair_key_inj (Classical.choose_spec h)]
  · next h => exact absurd ⟨pair, rfl⟩ h

/-- `keyedSource` meets the spec's `IssSource.Keyed` over core's entropy
engine, for every port algorithm whose secrets fit the keystream and both
reset token designs. -/
theorem keyedSource_keyed (alg : EntropySpec.PortAlgorithm) (rs : EntropySpec.ResetTokenSource)
    (hfit : EntropySpec.Satisfiable.rootStart alg ≤ EntropySpec.keystreamLength) :
    TcpSpec.IssSource.Keyed (EntropySpec.Satisfiable.engine TcpProtoSpec.isnGenerator alg rs)
      keyedSource :=
  fun seed => ⟨drawnKey seed, engine_drawn alg rs hfit seed,
    fun pair => keyedSource_pair seed _ pair⟩

/-- F() of `keyedSource seed` is the keyed part of the ISN core's entropy
engine computes (`EntropySpec.Satisfiable.iss`) in every state it reaches
from `seed`: the hash under the key at its root stream's position 0. -/
theorem keyedSource_iss (alg : EntropySpec.PortAlgorithm) (rs : EntropySpec.ResetTokenSource)
    (hfit : EntropySpec.Satisfiable.rootStart alg ≤ EntropySpec.keystreamLength)
    {seed : EntropySpec.Seed}
    {e : (EntropySpec.Satisfiable.engine TcpProtoSpec.isnGenerator alg rs).State}
    (h : (EntropySpec.Satisfiable.engine TcpProtoSpec.isnGenerator alg rs).Reachable seed e)
    (k : Nat) (pair : TcpSpec.SocketPair) :
    (keyedSource seed).keyed k pair.key =
      EntropySpec.isnHash TcpProtoSpec.isnGenerator
        (EntropySpec.keyAt TcpProtoSpec.isnGenerator e.root.seed 0) pair.isnInput := by
  rw [keyedSource_pair, drawnKey,
    (EntropySpec.Satisfiable.reachable_inv TcpProtoSpec.isnGenerator alg rs hfit h).root_seed]

/-- Algorithm 1 (RFC 6056 section 3.3.1) keeps no table, so the secrets fit
the keystream. -/
theorem simple_fits :
    EntropySpec.Satisfiable.rootStart .simple ≤ EntropySpec.keystreamLength := by
  simp only [EntropySpec.Satisfiable.rootStart, EntropySpec.Satisfiable.resetPos,
    EntropySpec.Satisfiable.startPos, EntropySpec.Satisfiable.tableLen, EntropySpec.keystreamLength]
  omega

/-- A family of ISS sources meeting `IssSource.Keyed` (RFC 6528 section 3)
over core's entropy engine exists, and every source of it, with every socket
pair, has a world. -/
theorem keyed_world : ∃ srcOf : EntropySpec.Seed → TcpSpec.IssSource,
    TcpSpec.IssSource.Keyed
        (EntropySpec.Satisfiable.engine TcpProtoSpec.isnGenerator .simple .keyed) srcOf ∧
      ∀ seed pair, ∃ W : World (Slice U8) Unit, W.source = srcOf seed ∧ W.pair = pair :=
  ⟨keyedSource, keyedSource_keyed .simple .keyed simple_fits,
    fun seed pair => world_for (keyedSource seed) pair⟩

#print axioms keyed_world

end TcpEngineRefines
