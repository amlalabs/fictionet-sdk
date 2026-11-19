import IpReassemblyPrefix6
import IpJumboPrefix

namespace IpSpec.Interface
open FictionetSpec.Ip

abbrev chainAt6 (cfg : Config) (p : Bytes) (limit position field : Nat) (first : Bool) :=
  walkChain (protocolConfig6 cfg) (payloadLength6 p) (byteAt p field) field first position
    (slice p position (limit - position)) (v6PayloadLength p)

set_option linter.unusedSimpArgs false in
theorem ParsedPrefix6.includes {cfg : Config} {p : Bytes} {limit position field : Nat} {first : Bool}
    (parsed : ParsedPrefix6 cfg p limit position field first)
    (ordinary : payloadLength6 p ≤ 65535) :
    ChainIncludes (chainAt6 cfg p limit 40 6 true) (chainAt6 cfg p limit position field first) := by
  induction parsed with
  | root => exact .refl _
  | resumedRoot bounded long notHopByHop =>
    have same : chainAt6 cfg p limit 40 6 true = chainAt6 cfg p limit 40 6 false := by
      unfold chainAt6
      conv_lhs => rw [walkChain.eq_def]
      conv_rhs => rw [walkChain.eq_def]
      simp [nhHopByHop, notHopByHop]
    rw [same]
    exact .refl _
  | @routing position field first earlier kind room segments ih =>
    obtain ⟨long, before, ordered, bounded, _⟩ := earlier.bounds
    let size := 8 + 8 * byteAt p (position + 1)
    have tailLength := slice_length p position limit bounded ordered
    have tailEnough : ¬ (slice p position (limit - position)).length < 2 := by rw [tailLength]; omega
    have tailHead : byteAt (slice p position (limit - position)) 0 = byteAt p position := by
      simpa using byteAt_slice p position (limit - position) 0 (by omega)
    have tailLen := byteAt_slice p position (limit - position) 1 (by omega)
    have payloadRoom : 8 + 8 * byteAt p (position + 1) ≤ (slice p position (limit-position)).length := by
      rw [tailLength]; omega
    have content := slice_slice p position (limit-position) 2 (size-2) (by dsimp [size]; omega)
    have rest := slice_drop p position limit size
    have segmentByte : byteAt (slice (slice p position (limit-position)) 2 (size-2)) 1 =
        byteAt p (position+3) := by
      rw [content, byteAt_slice p (position+2) (size-2) 1 (by dsimp [size]; omega)]
    apply ih.trans
    apply chainIncludes_of_fields
    · unfold chainAt6
      rw [walkChain.eq_def]
      simp [kind, nhNoNext, nhHopByHop, nhDestination, nhRouting, tailEnough,
        tailLen, payloadRoom, tailHead, segmentByte, segments, size, ← rest]
    · intro e member
      unfold chainAt6 at member ⊢
      rw [walkChain.eq_def]
      simpa [kind, nhNoNext, nhHopByHop, nhDestination, nhRouting, tailEnough,
        tailLen, payloadRoom, tailHead, segmentByte, segments, size, ← rest] using member
    · intro e member
      unfold chainAt6 at member ⊢
      rw [walkChain.eq_def]
      simp [kind, nhNoNext, nhHopByHop, nhDestination, nhRouting, tailEnough,
        tailLen, payloadRoom, tailHead, segmentByte, segments, size, ← rest]
      right
      simpa only [size, ← rest] using member
  | @options position field first earlier kind room normal valid ih =>
    obtain ⟨long, before, ordered, bounded, _⟩ := earlier.bounds
    let size := 8 + 8 * byteAt p (position + 1)
    have tailLength := slice_length p position limit bounded ordered
    have tailEnough : ¬ (slice p position (limit-position)).length < 2 := by rw [tailLength]; omega
    have tailHead : byteAt (slice p position (limit-position)) 0 = byteAt p position := by
      simpa using byteAt_slice p position (limit-position) 0 (by omega)
    have tailLen := byteAt_slice p position (limit-position) 1 (by omega)
    have payloadRoom : 8 + 8 * byteAt p (position+1) ≤ (slice p position (limit-position)).length := by
      rw [tailLength]; omega
    have content := slice_slice p position (limit-position) 2 (size-2) (by dsimp [size]; omega)
    have rest := slice_drop p position limit size
    have notNo : byteAt p field ≠ 59 := by rcases kind with h|h <;> omega
    have notRoute : byteAt p field ≠ 43 := by rcases kind with h|h <;> omega
    have notMisplaced : ¬ (byteAt p field = 0 ∧ first = false) := by
      rcases kind with h|h <;> simp_all
    have isOptions : byteAt p field = 0 ∨ byteAt p field = 60 := kind.elim (fun h => Or.inl h.1) Or.inr
    have stopped : (walkOptions (protocolConfig6 cfg) (byteAt p field == 0) position
        (v6PayloadLength p) (position+2) (slice p (position+2) (size-2))).stop = none := by
      have sized : size - 2 = 6 + 8 * byteAt p (position+1) := by dsimp [size]; omega
      rwa [sized]
    apply ih.trans
    apply chainIncludes_of_fields
    · unfold chainAt6
      rw [walkChain.eq_def]
      simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, notNo, notRoute, notMisplaced,
        isOptions, tailEnough, tailLen, payloadRoom, tailHead, size, content, ← rest]
      erw [stopped]
    · intro e member
      unfold chainAt6 at member ⊢
      rw [walkChain.eq_def]
      simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, notNo, notRoute, notMisplaced,
        isOptions, tailEnough, tailLen, payloadRoom, tailHead, size, content, ← rest]
      erw [stopped]
      apply List.mem_append_right
      simpa only [size, ← rest] using member
    · intro e member
      unfold chainAt6 at member ⊢
      rw [walkChain.eq_def]
      simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, notNo, notRoute, notMisplaced,
        isOptions, tailEnough, tailLen, payloadRoom, tailHead, size, content, ← rest]
      erw [stopped]
      apply List.mem_cons_of_mem
      simpa only [size, ← rest] using member
  | @atomic position field first earlier kind room whole notHopByHop ih =>
    obtain ⟨long, before, ordered, bounded, _⟩ := earlier.bounds
    have tailLength := slice_length p position limit bounded ordered
    have tailEnough : ¬ (slice p position (limit-position)).length < 8 := by rw [tailLength]; omega
    have tailHead : byteAt (slice p position (limit-position)) 0 = byteAt p position := by
      simpa using byteAt_slice p position (limit-position) 0 (by omega)
    have tailWord := be16_slice_of_room p position (limit-position) 2 (by omega)
    have offset : be16 (slice p position (limit-position)) 2 / 8 = 0 := by
      rw [tailWord]; exact whole.1
    have more : ¬ be16 (slice p position (limit-position)) 2 % 2 = 1 := by
      rw [tailWord]
      simpa [fragMore] using whole.2
    have next : byteAt p position ≠ 0 := notHopByHop
    have rest := slice_drop p position limit 8
    apply ih.trans
    apply chainIncludes_of_fields
    · unfold chainAt6
      rw [walkChain.eq_def]
      simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, kind, ordinary,
        show ¬ payloadLength6 p > 65535 by omega, tailEnough, tailHead, offset, more, next, ← rest]
    · intro e member
      unfold chainAt6 at member ⊢
      rw [walkChain.eq_def]
      simpa [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, kind, ordinary,
        show ¬ payloadLength6 p > 65535 by omega, tailEnough, tailHead, offset, more, next, ← rest] using member
    · intro e member
      unfold chainAt6 at member ⊢
      rw [walkChain.eq_def]
      simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, kind, ordinary,
        show ¬ payloadLength6 p > 65535 by omega, tailEnough, tailHead, offset, more, next, ← rest]
      right
      simpa only [← rest] using member

theorem ParsedPrefix6.hop_validation {cfg : Config} {p : Bytes} {limit position field : Nat} {first : Bool}
    (parsed : ParsedPrefix6 cfg p limit position field first) (hop : byteAt p 6 = 0) :
    (position = 40 ∧ field = 6) ∨
    (48 + 8 * byteAt p 41 ≤ limit ∧
      ¬ (v6PayloadLength p = 0 ∧ validJumbo6 p = none) ∧
      (walkOptions (protocolConfig6 cfg) true 40 (v6PayloadLength p) 42
        (slice p 42 (6 + 8 * byteAt p 41))).stop = none) := by
  induction parsed with
  | root => exact Or.inl ⟨rfl, rfl⟩
  | resumedRoot bounded long no => exact False.elim (no hop)
  | routing earlier kind room segments ih =>
    rcases ih with ⟨pos, fld⟩ | ready
    · subst pos fld
      omega
    · exact Or.inr ready
  | @options position field flag earlier kind room normal valid ih =>
    rcases ih with ⟨pos, fld⟩ | ready
    · subst pos fld
      have flagTrue : flag = true := by
        rcases kind with h | h
        · exact h.2
        · omega
      simp only [Nat.reduceAdd] at room
      refine Or.inr ⟨by omega, ?_, ?_⟩
      · intro missing
        exact normal ⟨flagTrue, hop, missing⟩
      · simpa only [hop, Nat.reduceAdd, beq_self_eq_true] using valid
    · exact Or.inr ready
  | atomic earlier kind room whole no ih =>
    rcases ih with ⟨pos, fld⟩ | ready
    · subst pos fld
      omega
    · exact Or.inr ready

theorem ParsedPrefix6.fragment_base_nonzero {cfg : Config} {p : Bytes}
    {limit position field : Nat} {first : Bool}
    (parsed : ParsedPrefix6 cfg p limit position field first)
    (named : byteAt p field = 44) (room : position + 8 ≤ limit)
    (declared : limit = 40 + payloadLength6 p) (ordinary : payloadLength6 p ≤ 65535) :
    v6PayloadLength p ≠ 0 := by
  intro zero
  by_cases hop : byteAt p 6 = 0
  · obtain atRoot | ⟨fits, normal, valid⟩ := parsed.hop_validation hop
    · obtain ⟨pos, fld⟩ := atRoot
      subst pos fld
      omega
    · have received := parsed.bounds.2.2.2.1
      have nonempty : validJumbo6 p ≠ none := fun h => normal ⟨zero, h⟩
      have lookup : v6JumboField p ≠ none := by
        intro none
        apply nonempty
        simp [validJumbo6, v6ValidJumboField, none]
      cases found : v6JumboField p with
      | none => exact lookup found
      | some pair =>
        obtain ⟨offset, value⟩ := pair
        have found' : findJumboPayload 42 (slice p 42 (6 + 8 * byteAt p 41)) = some (offset, value) := by
          simpa only [v6JumboField, v6NextHeader, hop, show p.length ≥ 48 + 8 * byteAt p 41 by omega,
            and_self, ite_true] using found
        have large := validated_jumbo_large (protocolConfig6 cfg) 40 42
          (slice p 42 (6 + 8 * byteAt p 41)) offset value (by simpa only [zero] using valid) found'
        have length : payloadLength6 p = value := by simp [payloadLength6, v6PacketPayloadLength, zero, found]
        omega
  · have absent : v6JumboField p = none := by simp [v6JumboField, v6NextHeader, hop]
    have length : payloadLength6 p = 0 := by simp [payloadLength6, v6PacketPayloadLength, zero, absent]
    have long := parsed.bounds.1
    omega

#print axioms ParsedPrefix6.includes
#print axioms ParsedPrefix6.fragment_base_nonzero
end IpSpec.Interface
