import TcpEngineRefines.Rel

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
meeting `IssSource.Keyed` (F() is ChaCha20's keyed hash of the pair under a
key drawn from the seed) and gives each of its sources a world for every
pair.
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
  cloned := fun _ => rfl
  pair := pair
  source := src
  Serves := fun _ => True
  iss := fun st now _ => ⟨wireIss src pair now, st, rfl, wireIss_seq src pair now, trivial⟩
  buffer := fun st len _ => ⟨zeros len, st, rfl, by simp only [zeros, id, Slice.from_val, List.length_replicate], trivial⟩
  optionOctets := fun _ => 0
  options := fun st r _ => ⟨0#u32, rfl, rfl⟩

/-- Every ISS source and every connection has a world. -/
theorem world_for (src : TcpSpec.IssSource) (pair : TcpSpec.SocketPair) :
    ∃ W : World (Slice U8) Unit, W.source = src ∧ W.pair = pair :=
  ⟨plainWorld src pair, rfl, rfl⟩

/-! ## A keyed ISS family (RFC 6528 section 3)

Fable's round-12 finding 4: `world_for` holds for every source, but no
theorem exhibited a family meeting `IssSource.Keyed`, the premise of
`Conforms` and `HostConforms`. `keyed_world` does: an entropy model that
draws the ISN key at creation (`keyEngine`, meeting `EntropySpec.Separate`)
and, for every seed, a source whose F() is the entropy spec's ChaCha20 keyed
hash of the socket pair under the key drawn from that seed. The source
receives the pair as `SocketPair.key`, so F() reads the pair back from it:
`pair_key_inj` proves `SocketPair.key` is injective (RFC 9293 section
3.4.1 asks for a function of the whole 4-tuple). -/

/-- An entropy model that draws only the ISN key: its state is the seed it
was created with, it never moves, its stream stands after the 32 octets it
drew at creation, and its one window is `Secret.isnKey` at position 0. -/
def keyEngine : EntropySpec.Engine where
  State := EntropySpec.Seed
  Key := Unit
  create := id
  Next _ _ := False
  stream s := ⟨s, 32⟩
  row _ _ := none
  window _ u := match u with
    | .secret .isnKey => some 0
    | _ => none

theorem keyEngine_separate (G : EntropySpec.Generator) : EntropySpec.Separate G keyEngine where
  create_stream _ := rfl
  stream_bounded _ _ _ := by
    show 32 ≤ EntropySpec.keystreamLength
    unfold EntropySpec.keystreamLength
    omega
  row_bounded _ _ _ _ _ h := by simp [keyEngine] at h
  stream_forward _ _ _ _ hn := (hn : False).elim
  row_fork _ _ _ _ _ h := by simp [keyEngine] at h
  window_none_of_row_none _ _ _ _ _ := rfl
  behind _ _ u p _ h := by
    rcases u with _ | (_ | _ | _ | _ | _ | _) <;> simp [keyEngine] at h
    subst h
    show 0 + 32 ≤ 32
    omega
  apart _ _ u v p q _ huv hu hv := by
    exfalso
    apply huv
    rcases u with _ | (_ | _ | _ | _ | _ | _) <;> simp [keyEngine] at hu
    rcases v with _ | (_ | _ | _ | _ | _ | _) <;> simp [keyEngine] at hv
    rfl
  window_fresh _ _ _ _ _ _ hn _ := (hn : False).elim
  row_forward _ _ _ _ _ _ _ hn _ _ _ := (hn : False).elim

/-- The key `keyEngine` draws from `seed`: its keystream at position 0. -/
def drawnKey (seed : EntropySpec.Seed) : EntropySpec.Seed :=
  EntropySpec.keyAt TcpProtoSpec.isnGenerator seed 0

theorem keyEngine_drawn (seed : EntropySpec.Seed) :
    TcpProtoSpec.IsnKeyDrawn keyEngine seed (drawnKey seed) :=
  ⟨keyEngine_separate _, fun _ _ => ⟨0, rfl, rfl⟩⟩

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

/-- `keyedSource` meets the spec's `IssSource.Keyed` over `keyEngine`. -/
theorem keyedSource_keyed : TcpSpec.IssSource.Keyed keyEngine keyedSource := by
  intro seed
  refine ⟨drawnKey seed, keyEngine_drawn seed, fun pair => ?_⟩
  simp only [keyedSource]
  split
  · next h => rw [pair_key_inj (Classical.choose_spec h)]
  · next h => exact absurd ⟨pair, rfl⟩ h

/-- A family of ISS sources meeting `IssSource.Keyed` (RFC 6528 section 3)
exists, and every source of it, with every socket pair, has a world. -/
theorem keyed_world : ∃ (E : EntropySpec.Engine) (srcOf : EntropySpec.Seed → TcpSpec.IssSource),
    TcpSpec.IssSource.Keyed E srcOf ∧
      ∀ seed pair, ∃ W : World (Slice U8) Unit, W.source = srcOf seed ∧ W.pair = pair :=
  ⟨keyEngine, keyedSource, keyedSource_keyed, fun seed pair => world_for (keyedSource seed) pair⟩

#print axioms keyed_world

end TcpEngineRefines
