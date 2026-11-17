import IpErrorPrefix6

namespace IpSpec.Interface

open FictionetSpec.Ip

set_option linter.unusedSimpArgs false in
theorem firstHeaderEnd_of_protocol (cfg : Config) (p : Bytes) (limit fuel nh position n : Nat)
    (bounded : limit ≤ p.length) (ordered : position ≤ limit) (enough : limit - position < fuel)
    (sized : chainHeaderSize (protocolConfig6 cfg) nh (slice p position (limit - position)) = some n) :
    firstHeaderEnd cfg p limit fuel nh position = some (position + n) := by
  induction fuel generalizing nh position n with
  | zero => omega
  | succ fuel ih =>
    have tailLength := slice_length p position limit bounded ordered
    have notPast : ¬ position > limit := by omega
    rw [chainHeaderSize.eq_def] at sized
    dsimp only [nhNoNext, nhHopByHop, nhRouting, nhDestination, nhFragment, nhAuth] at sized
    by_cases noNext : nh = 59
    · simp only [nhNoNext, noNext, ite_true] at sized
      cases sized
      simp [firstHeaderEnd, notPast, noNext]
    · simp only [nhNoNext, noNext, ite_false] at sized
      by_cases extension : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 44 ∨ nh = 51
      · simp only [nhHopByHop, nhRouting, nhDestination, nhFragment, nhAuth, extension, ite_true] at sized
        by_cases truncated : (slice p position (limit - position)).length < 2
        · simp [truncated] at sized
        · simp only [truncated, ite_false] at sized
          have tailLen : byteAt (slice p position (limit - position)) 1 = byteAt p (position + 1) :=
            byteAt_slice p position (limit - position) 1 (by rw [tailLength] at truncated; omega)
          have tailHead : byteAt (slice p position (limit - position)) 0 = byteAt p position := by
            simpa using byteAt_slice p position (limit - position) 0 (by rw [tailLength] at truncated; omega)
          let size := extSize nh (byteAt p (position + 1))
          have positive : 0 < size := extSize_pos nh _
          have rawSize : size =
              if nh = 44 then 8 else if nh = 51 then 4 * (byteAt p (position + 1) + 2)
                else 8 * (byteAt p (position + 1) + 1) := by
            by_cases fragment : nh = 44
            · simp [size, extSize, nhFragment, nhAuth, fragment]
            · by_cases auth : nh = 51
              · simp [size, extSize, nhFragment, nhAuth, fragment, auth, Nat.mul_comm]
              · simp [size, extSize, nhFragment, nhAuth, fragment, auth, Nat.mul_add, Nat.add_comm]
          rw [tailLen] at sized
          by_cases badAh : nh = 51 ∧ (size < 12 ∨ size % 8 ≠ 0)
          · have malformed : nh = 51 ∧ (extSize nh (byteAt p (position + 1)) < 12 ∨
                extSize nh (byteAt p (position + 1)) % 8 ≠ 0) := badAh
            erw [ite_eq_left malformed] at sized
            cases sized
          · simp only [nhAuth, show ¬ (nh = 51 ∧
                (extSize nh (byteAt p (position + 1)) < 12 ∨ extSize nh (byteAt p (position + 1)) % 8 ≠ 0)) from badAh,
              ite_false] at sized
            by_cases fits : size ≤ (slice p position (limit - position)).length
            · simp only [show extSize nh (byteAt p (position + 1)) ≤
                  (slice p position (limit - position)).length from fits, dite_true] at sized
              have suffix : (slice p position (limit - position)).drop size =
                  slice p (position + size) (limit - (position + size)) := slice_drop p position limit size
              cases child : chainHeaderSize (protocolConfig6 cfg)
                  (byteAt (slice p position (limit - position)) 0)
                  ((slice p position (limit - position)).drop size) with
              | none => rw [child] at sized; cases sized
              | some k =>
                rw [child] at sized
                simp only [Option.map_some] at sized
                have total : size + k = n := Option.some.inj sized
                have child' : chainHeaderSize (protocolConfig6 cfg) (byteAt p position)
                    (slice p (position + size) (limit - (position + size))) = some k := by
                  simpa only [tailHead, suffix] using child
                have next := ih (byteAt p position) (position + size) k (by rw [tailLength] at fits; omega)
                  (by rw [tailLength] at fits; omega) child'
                have room : ¬ (position + 2 > limit ∨ position + size > limit) := by
                  rw [tailLength] at fits truncated
                  omega
                have source : firstHeaderEnd cfg p limit (fuel + 1) nh position =
                    firstHeaderEnd cfg p limit fuel (byteAt p position) (position + size) := by
                  rw [firstHeaderEnd]
                  simp [notPast, noNext, extension, ← rawSize, room, badAh]
                rw [source, next, ← total]
                congr 1
                omega
            · have noFit : ¬ extSize nh (byteAt p (position + 1)) ≤
                  (slice p position (limit - position)).length := fits
              simp only [noFit, dite_false] at sized
              cases sized
      · simp only [nhHopByHop, nhRouting, nhDestination, nhFragment, nhAuth, extension, ite_false] at sized
        by_cases fits : upperHeaderSize (protocolConfig6 cfg) nh (slice p position (limit - position)) ≤
            (slice p position (limit - position)).length
        · simp only [fits, ite_true] at sized
          cases sized
          have room : position + upperHeaderSize (protocolConfig6 cfg) nh
              (slice p position (limit - position)) ≤ limit := by rw [tailLength] at fits; omega
          simp only [firstHeaderEnd, notPast, ite_false, noNext, extension, room, ite_true]
        · simp [fits] at sized

theorem headersIncluded_of_protocol (cfg : Config) (p : Bytes) (limit position : Nat)
    (bounded : limit ≤ p.length) (inside : position + 8 ≤ limit)
    (complete : chainComplete (protocolConfig6 cfg) (fragNext p position)
      (slice p (position + 8) (limit - (position + 8))) = true) :
    headersIncluded cfg p limit position = true := by
  cases found : chainHeaderSize (protocolConfig6 cfg) (fragNext p position)
      (slice p (position + 8) (limit - (position + 8))) with
  | none => simp [chainComplete, found] at complete
  | some n =>
    have result := firstHeaderEnd_of_protocol cfg p limit (limit + 1) (fragNext p position)
      (position + 8) n bounded inside (by omega) found
    simp only [headersIncluded, result, Option.isSome_some]

theorem headless_not_complete (cfg : Config) (p : Bytes) (limit position : Nat)
    (bounded : limit ≤ p.length) (inside : position + 8 ≤ limit)
    (headless : headersIncluded cfg p limit position = false) :
    chainComplete (protocolConfig6 cfg) (fragNext p position)
      (slice p (position + 8) (limit - (position + 8))) = false := by
  cases complete : chainComplete (protocolConfig6 cfg) (fragNext p position)
      (slice p (position + 8) (limit - (position + 8))) with
  | false => rfl
  | true => rw [headersIncluded_of_protocol cfg p limit position bounded inside complete] at headless; cases headless

theorem fragment_tail_facts (p : Bytes) (limit position : Nat)
    (bounded : limit ≤ p.length) (inside : position + 8 ≤ limit) :
    (slice p position (limit - position)).length = limit - position ∧
    be16 (slice p position (limit - position)) 2 = be16 p (position + 2) ∧
    (piece6 p limit position).bytes.length = limit - position - 8 := by
  refine ⟨slice_length p position limit bounded (by omega),
    be16_slice_of_room p position (limit - position) 2 (by omega), ?_⟩
  change (slice p (position + 8) (limit - (position + 8))).length = _
  rw [slice_length p (position + 8) limit bounded inside]
  omega

set_option linter.unusedSimpArgs false in
theorem fragment_misaligned_error (cfg : Config) (p : Bytes) (limit position field : Nat)
    (bounded : limit ≤ p.length) (inside : position + 8 ≤ limit)
    (ordinary : payloadLength6 p ≤ 65535)
    (guard : ¬ (fragOffset p position = 0 ∧ fragNext p position = 0))
    (bad : ¬ Aligned (piece6 p limit position)) :
    ChainHasError (walkChain (protocolConfig6 cfg) (payloadLength6 p) 44 field false position
      (slice p position (limit - position)) (v6PayloadLength p)) .fragmentMisaligned := by
  obtain ⟨tailLength, offset, dataLength⟩ := fragment_tail_facts p limit position bounded inside
  have enough : ¬ limit - position < 8 := by omega
  have head : byteAt (slice p position (limit - position)) 0 = byteAt p position := by
    simpa using byteAt_slice p position (limit - position) 0 (by omega)
  have guard' : ¬ (be16 p (position + 2) < 8 ∧ byteAt p position = 0) := by
    intro whole
    exact guard ⟨by change be16 p (position + 2) / 8 = 0; omega, whole.2⟩
  have more : fragMore p position = true := by
    by_contra no
    exact bad (fun h => False.elim (no h))
  have flag : be16 p (position + 2) % 2 = 1 := by simpa only [fragMore, beq_iff_eq] using more
  have odd : (limit - position - 8) % 8 ≠ 0 := by
    intro aligned
    apply bad
    intro _
    rw [dataLength]
    exact aligned
  let extra : List Ipv6Error :=
    if (if be16 p (position + 2) / 8 = 0 then position - 40 else 0) +
        8 * (be16 p (position + 2) / 8) + (limit - position - 8) > 65535 then
      [.fragmentTooLong (position + 2)] else []
  refine Or.inr ⟨.fragmentMisaligned :: extra, ?_, by simp⟩
  rw [walkChain.eq_def]
  simp [nhNoNext, nhHopByHop, nhRouting, nhDestination, nhFragment, tailLength, offset,
    ordinary, show ¬ 65535 < payloadLength6 p from by omega, enough, head, guard', flag, odd, extra]

set_option linter.unusedSimpArgs false in
theorem fragment_tooLong_error (cfg : Config) (p : Bytes) (limit position field : Nat)
    (bounded : limit ≤ p.length) (inside : position + 8 ≤ limit)
    (ordinary : payloadLength6 p ≤ 65535) (aligned : Aligned (piece6 p limit position))
    (guard : ¬ (fragOffset p position = 0 ∧ fragNext p position = 0))
    (notAtomic : ¬ (fragOffset p position = 0 ∧ fragMore p position = false))
    (long : 65535 < (if fragOffset p position = 0 then position - 40 else 0) +
      (piece6 p limit position).finish) :
    ChainHasError (walkChain (protocolConfig6 cfg) (payloadLength6 p) 44 field false position
      (slice p position (limit - position)) (v6PayloadLength p)) (.fragmentTooLong (position + 2)) := by
  obtain ⟨tailLength, offset, dataLength⟩ := fragment_tail_facts p limit position bounded inside
  have enough : ¬ limit - position < 8 := by omega
  have head : byteAt (slice p position (limit - position)) 0 = byteAt p position := by
    simpa using byteAt_slice p position (limit - position) 0 (by omega)
  have guard' : ¬ (be16 p (position + 2) < 8 ∧ byteAt p position = 0) := by
    intro whole
    exact guard ⟨by change be16 p (position + 2) / 8 = 0; omega, whole.2⟩
  have noAtomic : ¬ (be16 p (position + 2) / 8 = 0 ∧ ¬ be16 p (position + 2) % 2 = 1) := by
    intro whole
    apply notAtomic
    refine ⟨whole.1, ?_⟩
    simp only [fragMore, Bool.beq_eq_decide_eq, whole.2, decide_false]
  have aligned' : be16 p (position + 2) % 2 = 1 → (limit - position - 8) % 8 = 0 := by
    intro flag
    have result := aligned (by simp [piece6, fragMore, flag])
    rwa [dataLength] at result
  have long' : 65535 < (if be16 p (position + 2) / 8 = 0 then position - 40 else 0) +
      8 * (be16 p (position + 2) / 8) + (limit - position - 8) := by
    have finish : (piece6 p limit position).finish =
        8 * (be16 p (position + 2) / 8) + (limit - position - 8) := by
      change 8 * fragOffset p position + (piece6 p limit position).bytes.length = _
      rw [dataLength]
      rfl
    have location : (if fragOffset p position = 0 then position - 40 else 0) =
        (if be16 p (position + 2) / 8 = 0 then position - 40 else 0) := rfl
    rw [location, finish] at long
    simpa only [Nat.add_assoc] using long
  have zeros : be16 p (position + 2) / 8 = 0 ↔ be16 p (position + 2) < 8 := by omega
  simp only [zeros] at long'
  have noAtomic' : ¬ (be16 p (position + 2) < 8 ∧ be16 p (position + 2) % 2 = 0) := by
    intro whole
    apply noAtomic
    exact ⟨by omega, by omega⟩
  refine Or.inr ⟨[.fragmentTooLong (position + 2)], ?_, by simp⟩
  rw [walkChain.eq_def]
  simp [nhNoNext, nhHopByHop, nhRouting, nhDestination, nhFragment, tailLength, offset,
    ordinary, show ¬ 65535 < payloadLength6 p from by omega, enough, head, guard',
    noAtomic, noAtomic', aligned', long']
  exact aligned'

set_option linter.unusedSimpArgs false in
theorem fragment_headless_error (cfg : Config) (p : Bytes) (limit position field : Nat)
    (bounded : limit ≤ p.length) (inside : position + 8 ≤ limit)
    (ordinary : payloadLength6 p ≤ 65535)
    (guard : ¬ (fragOffset p position = 0 ∧ fragNext p position = 0))
    (initial : fragOffset p position = 0) (more : fragMore p position = true)
    (headless : headersIncluded cfg p limit position = false) :
    ChainHasError (walkChain (protocolConfig6 cfg) (payloadLength6 p) 44 field false position
      (slice p position (limit - position)) (v6PayloadLength p)) .firstFragmentIncomplete := by
  obtain ⟨tailLength, offset, dataLength⟩ := fragment_tail_facts p limit position bounded inside
  have enough : ¬ limit - position < 8 := by omega
  have nextNonzero : fragNext p position ≠ 0 := fun h => guard ⟨initial, h⟩
  have incomplete := headless_not_complete cfg p limit position bounded inside headless
  have flag : be16 p (position + 2) % 2 = 1 := by simpa only [fragMore, beq_iff_eq] using more
  have first : be16 p (position + 2) / 8 = 0 := initial
  have next : byteAt (slice p position (limit - position)) 0 = fragNext p position := by
    simpa only [Nat.add_zero, fragNext] using byteAt_slice p position (limit - position) 0 (by omega)
  have rest : (slice p position (limit - position)).drop 8 =
      slice p (position + 8) (limit - (position + 8)) := slice_drop p position limit 8
  left
  rw [walkChain.eq_def]
  simp [nhNoNext, nhHopByHop, nhRouting, nhDestination, nhFragment, tailLength, offset,
    ordinary, show ¬ 65535 < payloadLength6 p from by omega, enough, flag, first, next, nextNonzero, rest, incomplete]
  split <;> simp

namespace FragmentPlacementExamples

def packet : Bytes :=
  [0x60, 0, 0, 0, 0, 16, 44, 64] ++ natBytes 16 2 ++ RfcExamples.local6 ++
    [0, 0, 0, 1, 0, 0, 0, 1] ++ [59, 0, 0, 0, 0, 0, 0, 0]

/-- Structural header completeness alone does not validate header placement. -/
theorem structurally_complete : Queueable RfcExamples.config packet 56 40 := by
  refine ⟨?_, by decide +kernel, ?_, by decide +kernel⟩
  · intro _; decide +kernel
  · intro _; decide +kernel

theorem rejected_at_original_field :
    walkFrom RfcExamples.config packet 56 44 40 6 true = .problem 1 40 false := by decide +kernel

theorem error_for_original_packet :
    Icmp6ErrorFor (protocolConfig6 RfcExamples.config) packet
      (.headerError (.hopByHopMisplaced 40)) (.parameterProblem 1 40 []) := by
  refine ⟨?_, [], rfl⟩
  refine ⟨by decide +kernel, by decide +kernel, Or.inr ⟨[.hopByHopMisplaced 40], ?_, by simp⟩⟩
  decide +kernel

theorem rejected_before_reassembly (s : Machine) :
    Receive6 RfcExamples.config s packet 56 44 40 6 true false false
      { s with errors := s.errors ++ [problem6 packet 56 1 40] } := by
  have allowed : mayReport6 RfcExamples.config packet 56 false false = true := by decide +kernel
  simpa only [Machine.report, allowed, ite_true, Machine.drop] using
    (Receive6.problem s packet 56 44 40 6 true false false 1 40 false rejected_at_original_field)

end FragmentPlacementExamples

#print axioms FragmentPlacementExamples.rejected_before_reassembly
#print axioms FragmentPlacementExamples.error_for_original_packet
#print axioms firstHeaderEnd_of_protocol
#print axioms headless_not_complete
#print axioms fragment_misaligned_error
#print axioms fragment_tooLong_error
#print axioms fragment_headless_error

end IpSpec.Interface
