import Ip.Spec.Identification6

/-! # Sources that `Ipv6IdentificationCounted` refuses and accepts -/

namespace FictionetSpec.Ip

/-- A source that uses one Identification twice in a row is refused. -/
theorem Ipv6IdentificationCounted.repeated_refused (lifetime t : Nat) (source destination : BitVec 128)
    (identification : BitVec 32) (p q : Bytes) :
    ¬ Ipv6IdentificationCounted lifetime
      [(t, source, destination, identification, p), (t, source, destination, identification, q)] := by
  intro ⟨alive, apart⟩
  have := apart 0 1 t t source destination identification p q (by omega) rfl rfl (by omega)
  omega

/-- One counter for all packets, with an offset for each source and destination, is accepted in every run. -/
theorem Ipv6IdentificationCounted.counter {lifetime : Nat} (alive : 0 < lifetime)
    (offset : BitVec 128 → BitVec 128 → BitVec 32) {sent : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)}
    (counts : ∀ (place t : Nat) source destination identification p,
      sent[place]? = some (t, source, destination, identification, p) →
      identification = offset source destination + BitVec.ofNat 32 place) :
    Ipv6IdentificationCounted lifetime sent := by
  refine ⟨alive, fun a b t1 t2 source destination _ p1 p2 lt first second _ => ?_⟩
  have same := (counts _ _ _ _ _ _ first).symm.trans (counts _ _ _ _ _ _ second)
  have same := congrArg BitVec.toNat (BitVec.add_right_inj _ |>.mp same)
  simp only [BitVec.toNat_ofNat] at same
  omega

end FictionetSpec.Ip
