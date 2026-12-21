import Ip.Spec.ProtoSpec

/-! `Ipv4IdentificationUnique` read pair by pair, as it was stated before the
lifetime moved into each entry (`Ipv4IdentificationUniqueEach`). -/

namespace FictionetSpec.Ip

theorem Ipv4IdentificationUnique.iff_pairs {lifetime : Nat} {sent : List (Nat × Ipv4Datagram)} :
    Ipv4IdentificationUnique lifetime sent ↔
      lifetime > 0 ∧ ∀ (i j t1 t2 : Nat) (d1 d2 : Ipv4Datagram), i ≠ j →
        sent[i]? = some (t1, d1) → sent[j]? = some (t2, d2) →
        ¬ Ipv4Atomic d1 → ¬ Ipv4Atomic d2 → t1 ≤ t2 → t2 < t1 + lifetime →
        ¬ SameIpv4Datagram d1 d2 := by
  unfold Ipv4IdentificationUnique Ipv4IdentificationUniqueEach
  constructor
  · rintro ⟨pos, -, pairs⟩
    refine ⟨pos, fun i j t1 t2 d1 d2 ne hi hj => pairs i j t1 t2 lifetime lifetime d1 d2 ne ?_ ?_⟩
    · simp [List.getElem?_map, hi]
    · simp [List.getElem?_map, hj]
  · rintro ⟨pos, pairs⟩
    refine ⟨pos, ?_, ?_⟩
    · intro t l d mem
      obtain ⟨⟨_, _⟩, _, eq⟩ := List.mem_map.mp mem
      simp only [Prod.mk.injEq] at eq
      omega
    · intro i j t1 t2 l1 l2 d1 d2 ne hi hj
      simp only [List.getElem?_map, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hi hj
      obtain ⟨_, _, hi, rfl, rfl, rfl⟩ := hi
      obtain ⟨_, _, hj, rfl, rfl, rfl⟩ := hj
      exact pairs i j _ _ _ _ ne hi hj

/-- One datagram sent repeats no Identification. -/
theorem Ipv4IdentificationUniqueEach.single {t l : Nat} {d : Ipv4Datagram} (alive : 0 < l) :
    Ipv4IdentificationUniqueEach [(t, l, d)] := by
  refine ⟨fun _ _ _ mem => ?_, fun i j _ _ _ _ _ _ ne hi hj => ?_⟩
  · simp only [List.mem_singleton, Prod.mk.injEq] at mem
    rw [mem.2.1]
    exact alive
  · have i0 : i = 0 := by
      have := (List.getElem?_eq_some_iff.mp hi).choose
      simp at this
      omega
    have j0 : j = 0 := by
      have := (List.getElem?_eq_some_iff.mp hj).choose
      simp at this
      omega
    exact absurd (i0.trans j0.symm) ne

end FictionetSpec.Ip
