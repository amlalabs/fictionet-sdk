import FictionetEngines
import Spec

open Aeneas Aeneas.Std Result

namespace IpProofs

-- This theorem is about the translated Rust function, for all machine words.
theorem overlap_exact (a b : fictionet_engines.ip.reassembly.Range) :
    fictionet_engines.ip.reassembly.overlaps a b =
      ok (decide (a.start.val < b.end.val ∧ b.start.val < a.end.val)) := by
  unfold fictionet_engines.ip.reassembly.overlaps
  split <;> simp_all

theorem overlap_symmetric (a b : fictionet_engines.ip.reassembly.Range) :
    fictionet_engines.ip.reassembly.overlaps a b = fictionet_engines.ip.reassembly.overlaps b a := by
  rw [overlap_exact, overlap_exact]
  simp only [and_comm]

theorem touching_is_disjoint (a b : fictionet_engines.ip.reassembly.Range)
    (touching : a.end = b.start) :
    fictionet_engines.ip.reassembly.overlaps a b = ok false := by
  rw [overlap_exact]
  simp [touching]

-- The following theorems are about the RFC relation, independently of Rust.
theorem discarding_cannot_deliver (maximum capacity timeout now : Nat)
    (key : IpSpec.Key) (deadline : Nat) (f : IpSpec.Fragment)
    (after : IpSpec.State) (output : Option IpSpec.Output)
    (step : IpSpec.Step maximum capacity timeout now (.discarding key deadline) key f after output) :
    after = .discarding key deadline ∧ output = some .overlap := by
  cases step
  exact ⟨rfl, rfl⟩

theorem commands_preserve_assemblies (s : IpSpec.Machine) (value : UInt8) :
    ({ s with hopLimit := value } : IpSpec.Machine).slots = s.slots := by
  rfl

theorem reassembly_preserves_original (original output : List UInt8)
    (fragments : List IpSpec.Fragment)
    (agreement : ∀ f ∈ fragments, IpSpec.Agrees original f)
    (coverage : IpSpec.Covers original fragments)
    (reassembly : IpSpec.Reassembles fragments output) : output = original := by
  apply List.ext_getElem?
  intro position
  cases hout : output[position]? with
  | none =>
      cases horiginal : original[position]? with
      | none => rfl
      | some byte =>
          obtain ⟨f, member, present⟩ := coverage position byte horiginal
          have contrary := (reassembly position byte).mpr ⟨f, member, present⟩
          simp [hout] at contrary
  | some byte =>
      obtain ⟨f, member, present⟩ := (reassembly position byte).mp hout
      exact (agreement f member position byte present).symm

theorem reassembly_is_order_independent (original first second : List UInt8)
    (fragments reordered : List IpSpec.Fragment)
    (agreement : ∀ f ∈ fragments, IpSpec.Agrees original f)
    (coverage : IpSpec.Covers original fragments)
    (a : IpSpec.Reassembles fragments first)
    (b : IpSpec.Reassembles reordered second)
    (permutation : fragments.Perm reordered) : first = second := by
  have reordered_reassembly : IpSpec.Reassembles fragments second := by
    intro position byte
    constructor
    · intro present
      obtain ⟨f, member, found⟩ := (b position byte).mp present
      exact ⟨f, permutation.mem_iff.mpr member, found⟩
    · rintro ⟨f, member, found⟩
      exact (b position byte).mpr ⟨f, permutation.mem_iff.mp member, found⟩
  exact (reassembly_preserves_original original first fragments agreement coverage a).trans
    (reassembly_preserves_original original second fragments agreement coverage reordered_reassembly).symm

end IpProofs
