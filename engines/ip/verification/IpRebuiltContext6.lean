import IpSavedPrefix6
import IpParsedSemantics6
import IpRebuiltPrefix6

namespace IpSpec.Interface

open FictionetSpec.Ip

theorem ParsedPrefix6.field_at_40 {cfg : Config} {p : Bytes}
    {limit position field : Nat} {first : Bool}
    (parsed : ParsedPrefix6 cfg p limit position field first) (atRoot : position = 40) :
    field = 6 := by
  cases parsed with
  | root => rfl
  | resumedRoot => rfl
  | routing earlier => have long := earlier.bounds.1; omega
  | options earlier => have long := earlier.bounds.1; omega
  | atomic earlier => have long := earlier.bounds.1; omega

/-- Reassembly resumes the exact validated prefix saved from fragment zero,
with its new Payload Length and the removed Fragment header's successor. -/
theorem savedPrefix6_rebuilt_context {cfg : Config} {z : Zero}
    (saved : SavedPrefix6 cfg z) (out : Bytes) (code : Nat)
    (small : z.header.length - 40 + out.length ≤ 65535) :
    let q := rebuildEcn6 z out code
    WellFormed6 q ∧ z.header.length + out.length = 40 + payloadLength6 q ∧
    payloadLength6 q ≤ 65535 ∧
    ¬ (v6PayloadLength q = 0 ∧ byteAt q 6 = 0 ∧ validJumbo6 q = none) ∧
    byteAt q z.nextHeaderField = z.nextHeader ∧
    ParsedPrefix6 cfg q (z.header.length + out.length) z.header.length z.nextHeaderField false := by
  obtain ⟨p, limit, fp, field, lm, first, rfl, parsed, wellFormed, declared,
    named, room, ordinary, offset, more, next, queueable⟩ := saved
  have bounds := parsed.bounds
  have low := parsed.field_lower
  have inside : fp ≤ p.length := by omega
  have headerLength := zero6of_header_length cfg p limit fp field lm inside
  rw [headerLength] at small ⊢
  let q := rebuildEcn6 (zero6of cfg p limit fp field lm) out code
  have length : q.length = fp + out.length := by
    rw [Reassembly6.rebuildEcn6_length, headerLength]
  have base : v6PayloadLength q = fp - 40 + out.length :=
    rebuild_base_payload6 cfg p out limit fp field code lm bounds.1 inside small
  have payload : payloadLength6 q = fp - 40 + out.length :=
    rebuild_payload6 cfg p out limit fp field code lm bounds.1 inside small
  have nextField : byteAt q field = fragNext p fp :=
    rebuild_next_field6 cfg p out limit fp field code lm bounds.1 inside low bounds.2.1
  have nonzero : byteAt q field ≠ 0 := fun bad => next (nextField.symm.trans bad)
  have normal : ¬ (v6PayloadLength q = 0 ∧ byteAt q 6 = 0 ∧ validJumbo6 q = none) := by
    rintro ⟨empty, hop, _⟩
    have atRoot : fp = 40 := by omega
    have rootField := parsed.field_at_40 atRoot
    rw [rootField] at nonzero
    exact nonzero hop
  have transplanted := parsed.transplant q (fp + out.length) (by omega) (by omega)
    (rebuild_prefix_bytes6 cfg p out limit fp field code lm bounds.1 inside)
    (fun beyond => ⟨parsed.fragment_base_nonzero named room declared ordinary, by omega⟩)
    (Or.inr nonzero)
  change WellFormed6 q ∧ fp + out.length = 40 + payloadLength6 q ∧
    payloadLength6 q ≤ 65535 ∧
    ¬ (v6PayloadLength q = 0 ∧ byteAt q 6 = 0 ∧ validJumbo6 q = none) ∧
    byteAt q field = fragNext p fp ∧ ParsedPrefix6 cfg q (fp + out.length) fp field false
  refine ⟨rebuild_wellFormed6 cfg p out limit fp field code lm bounds.1 inside low
    wellFormed.2.1 small, by omega, by omega, normal, nextField, ?_⟩
  exact transplanted.resume nonzero

#print axioms savedPrefix6_rebuilt_context

end IpSpec.Interface
