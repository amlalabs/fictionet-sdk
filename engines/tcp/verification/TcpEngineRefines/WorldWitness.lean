import TcpEngineRefines.Rel

/-! # A world the engine can run in

Fable's round-10 finding 1: no theorem built a `World`, so every theorem
over `Rel` rested on a premise with no known inhabitant. `plainWorld` is
one, with every law of `World` proved: the buffers are byte slices that
are their own view and are cloned as themselves; the services keep no
state, draw the ISS from a clock-driven source (`TcpSpec.IssSource.at`,
RFC 9293 section 3.4.1), hand out zero-filled buffers of the asked length,
and charge no IP option octets.

The source is not keyed (its F() is the constant 0), so it does not meet
`IssSource.Keyed` (RFC 6528); `World` does not ask for it, and this world
exists to show `World` is inhabited, not to model a deployment.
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

/-- A clock-driven ISS source whose keyed part is 0. -/
def plainSource : TcpSpec.IssSource := { key := 0, pair := 0, keyed := fun _ _ => 0 }

/-- The ISS the source gives at `now`, as the 32-bit word on the wire. -/
def plainIss (now : U64) : U32 := ⟨BitVec.ofNat 32 (now.val * 250)⟩

/-- Stateless services over byte slices. -/
def plainServices : types.Services Unit (Slice U8) where
  iss := fun st now => ok (plainIss now, st)
  buffer := fun st len => ok (zeros len, st)
  option_octets := fun _ _ => ok 0#u32

/-- Some connection: both ends at the IPv4 address 0, port 0. -/
def plainPair : TcpSpec.SocketPair := ⟨⟨.v4 0, 0⟩, ⟨.v4 0, 0⟩⟩

theorem plainIss_seq (now : U64) :
    seq (plainIss now) = TcpSpec.wireSeq ((plainSource.forPair plainPair).at now.val) := by
  apply UInt32.toNat_inj.mp
  have h1 : (seq (plainIss now)).toNat = (now.val * 250) % 2 ^ 32 := by
    show (UInt32.ofNat (BitVec.ofNat 32 (now.val * 250)).toNat).toNat = _
    rw [BitVec.toNat_ofNat, UInt32.toNat_ofNat', Nat.mod_mod]
  rw [h1, TcpSpec.wireSeq_toNat]
  simp [TcpSpec.IssSource.at, TcpSpec.IssSource.forPair, plainSource]
  omega

/-- The world: every law holds. -/
def plainWorld : World (Slice U8) Unit where
  asRef := sliceRef
  asMut := sliceMut
  clone := sliceClone
  services := plainServices
  view := id
  viewed := fun _ => rfl
  cloned := fun _ => rfl
  pair := plainPair
  source := plainSource
  Serves := fun _ => True
  iss := fun st now _ => ⟨plainIss now, st, rfl, plainIss_seq now, trivial⟩
  buffer := fun st len _ => ⟨zeros len, st, rfl, by simp only [zeros, id, Slice.from_val, List.length_replicate], trivial⟩
  optionOctets := fun _ => 0
  options := fun st r _ => ⟨0#u32, rfl, rfl⟩

/-- `World` is inhabited. -/
theorem world_inhabited : Nonempty (World (Slice U8) Unit) := ⟨plainWorld⟩

end TcpEngineRefines
