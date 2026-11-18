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
source and pair, so every `Keyed` family and every real pair, has a world.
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

/-- Every ISS source and every connection has a world: in particular every
source that meets `IssSource.Keyed` (RFC 6528) and every real socket pair. -/
theorem world_for (src : TcpSpec.IssSource) (pair : TcpSpec.SocketPair) :
    ∃ W : World (Slice U8) Unit, W.source = src ∧ W.pair = pair :=
  ⟨plainWorld src pair, rfl, rfl⟩

end TcpEngineRefines
