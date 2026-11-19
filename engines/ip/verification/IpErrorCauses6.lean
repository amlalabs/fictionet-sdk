import IpIcmpResponder

namespace IpSpec.Interface

open FictionetSpec.Ip

theorem byteAt_slice (p : Bytes) (position count i : Nat) (inside : i < count) :
    byteAt (slice p position count) i = byteAt p (position + i) := by
  simp only [slice, byteAt, List.getElem?_take, inside, ite_true, List.getElem?_drop]

theorem be16_slice_of_room (p : Bytes) (position count i : Nat) (room : i + 2 ≤ count) :
    be16 (slice p position count) i = be16 p (position + i) := by
  rw [be16_eq, be16_eq, byteAt_slice p position count i (by omega),
    byteAt_slice p position count (i + 1) (by omega)]
  simp only [Nat.add_assoc]

theorem slice_length (p : Bytes) (position finish : Nat) (bounded : finish ≤ p.length)
    (ordered : position ≤ finish) : (slice p position (finish - position)).length = finish - position := by
  simp only [slice, List.length_take, List.length_drop]
  omega

theorem slice_drop (p : Bytes) (position finish count : Nat) :
    (slice p position (finish - position)).drop count =
      slice p (position + count) (finish - (position + count)) := by
  simp only [slice, List.drop_take, List.drop_drop, Nat.sub_sub]

/-- The protocol identifies the same stopping error that the engine reports.
Discard-only decisions do not originate an error. -/
def OptionReportSound (result : OptionWalk) (stopped : Option Ipv6Error) : Prop :=
  match result with
  | .ok => stopped = none
  | .discard => True
  | .problem pointer _ => ∃ e, stopped = some e ∧ e.report = .parameterProblem 2 pointer
  | .malformed pointer => ∃ e, stopped = some e ∧ e.report = .parameterProblem 0 pointer

set_option linter.unusedSimpArgs false in
theorem options_report_sound (cfg : Config) (p : Bytes) (mc hop : Bool) (fuel : Nat)
    (position finish headerStart : Nat) (bounded : finish ≤ p.length) (ordered : position ≤ finish) :
    OptionReportSound (options cfg p mc hop fuel position finish)
      (walkOptions (protocolConfig6 cfg) hop headerStart (v6PayloadLength p) position
        (slice p position (finish - position))).stop := by
  induction fuel generalizing position with
  | zero =>
    by_cases ended : finish ≤ position
    · have same : finish = position := by omega
      simp [options, ended, same, slice, OptionReportSound, walkOptions]
    · simp [options, ended, OptionReportSound]
  | succ fuel ih =>
    have length := slice_length p position finish bounded ordered
    cases area : slice p position (finish - position) with
    | nil =>
      have ended : finish ≤ position := by rw [area] at length; simp only [List.length_nil] at length; omega
      simp [options, ended, area, walkOptions, OptionReportSound]
    | cons t rest =>
      have nonempty : position < finish := by rw [area] at length; simp only [List.length_cons] at length; omega
      have head : byteAt p position = t.toNat := by
        have same := byteAt_slice p position (finish - position) 0 (by omega)
        simpa [area, byteAt] using same.symm
      have notEnd : ¬ finish ≤ position := by omega
      by_cases pad : t.toNat = 0
      · have tail : rest = slice p (position + 1) (finish - (position + 1)) := by
          have dropped := slice_drop p position finish 1
          simpa [area] using dropped
        have next := ih (position + 1) (by omega)
        rw [walkOptions.eq_def]
        simpa [options, notEnd, ite_false, head, pad, ite_true,
          tail] using next
      · cases restEq : rest with
        | nil =>
          have one : finish = position + 1 := by rw [area, restEq] at length; simp only [List.length_cons, List.length_nil] at length; omega
          have over : finish < position + 2 + byteAt p (position + 1) := by omega
          simp [options, notEnd, head, pad, over, area, restEq, walkOptions, OptionReportSound]
        | cons len data =>
          have lenEq : byteAt p (position + 1) = len.toNat := by
            have same := byteAt_slice p position (finish - position) 1 (by rw [area, restEq] at length; simp only [List.length_cons] at length; omega)
            simpa [area, restEq, byteAt] using same.symm
          have lengthData : finish - position = data.length + 2 := by
            rw [area, restEq] at length
            simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using length.symm
          by_cases over : len.toNat > data.length
          · have engineOver : finish < position + 2 + len.toNat := by omega
            simp [options, notEnd, head, pad, engineOver, lenEq, area, restEq, walkOptions, over, OptionReportSound]
          · have engineFits : ¬ finish < position + 2 + len.toNat := by omega
            have nextPos : position + 2 + len.toNat ≤ finish := by omega
            have remaining : data.drop len.toNat =
                slice p (position + 2 + len.toNat) (finish - (position + 2 + len.toNat)) := by
              have dropped := slice_drop p position finish (2 + len.toNat)
              simpa [area, restEq, Nat.add_assoc] using dropped
            have next := ih (position + 2 + len.toNat) nextPos
            by_cases router : t.toNat = 5 ∧ hop = true
            · by_cases badLen : len.toNat ≠ 2
              · simp [options, notEnd, head, pad, engineFits, lenEq, router, badLen,
                  area, restEq, walkOptions, over, OptionReportSound, Ipv6Error.report]
              · have sameLen : len.toNat = 2 := by omega
                simp only [sameLen] at next remaining engineFits over
                simpa [options, notEnd, ite_false, head, pad, engineFits, lenEq,
                  router, ite_true, sameLen, ne_eq, not_true_eq_false, area, restEq,
                  walkOptions, over, remaining] using next
            · by_cases jumbo : t.toNat = 194
              · by_cases hbh : hop = true
                · by_cases badLen : len.toNat ≠ 4
                  · simp [options, notEnd, head, pad, engineFits, lenEq, router, jumbo, hbh,
                      badLen, area, restEq, walkOptions, over, OptionReportSound, Ipv6Error.report]
                  · by_cases base : v6PayloadLength p ≠ 0
                    · simp [options, notEnd, head, pad, engineFits, lenEq, router, jumbo, hbh,
                        badLen, base, area, restEq, walkOptions, over, OptionReportSound, Ipv6Error.report]
                    · have value : be32 (data.take len.toNat) 0 = be32 p (position + 2) := by
                        have count : 4 ≤ len.toNat := by omega
                        have body : data = slice p (position + 2) (finish - (position + 2)) := by
                          have dropped := slice_drop p position finish 2
                          simpa [area, restEq] using dropped
                        have each (i : Nat) (smallIndex : i < 4) :
                            byteAt (data.take len.toNat) i = byteAt p (position + 2 + i) := by
                          rw [byteAt_take data len.toNat i (by omega), body]
                          exact byteAt_slice p (position + 2) (finish - (position + 2)) i (by omega)
                        rw [be32_eq, be32_eq]
                        simp only [Nat.zero_add]
                        rw [each 0 (by omega), each 1 (by omega), each 2 (by omega), each 3 (by omega)]
                      by_cases small : be32 p (position + 2) ≤ 65535
                      · simp [options, notEnd, head, pad, engineFits, lenEq, router, jumbo, hbh,
                          badLen, base, small, area, restEq, walkOptions, over, value, OptionReportSound, Ipv6Error.report]
                      · simpa [options, notEnd, head, pad, engineFits, lenEq, router, jumbo, hbh,
                          badLen, base, small, area, restEq, walkOptions, over, value, remaining] using next
                · cases multicast : mc with
                  | true => simp [options, notEnd, head, pad, engineFits, lenEq, router, jumbo, hbh,
                      area, restEq, walkOptions, over, multicast, OptionReportSound]
                  | false => simp [options, notEnd, head, pad, engineFits, lenEq, router, jumbo, hbh,
                      area, restEq, walkOptions, over, multicast, OptionReportSound, Ipv6Error.report]
              · by_cases known : t.toNat = 1 ∨ cfg.knownOption6 t.toNat = true
                · by_cases padN : t.toNat = 1
                  · simpa [options, notEnd, head, pad, engineFits, lenEq, router, jumbo,
                      area, restEq, walkOptions, over, known, padN, remaining, protocolConfig6] using next
                  · have recognized : cfg.knownOption6 t.toNat = true := known.resolve_left padN
                    simpa [options, notEnd, head, pad, engineFits, lenEq, router, jumbo,
                      area, restEq, walkOptions, over, known, padN, recognized, remaining,
                      protocolConfig6] using next
                · have notPadN : t.toNat ≠ 1 := fun h => known (Or.inl h)
                  have unknown : cfg.knownOption6 t.toNat = false := by
                    cases result : cfg.knownOption6 t.toNat
                    · rfl
                    · exact False.elim (known (Or.inr result))
                  by_cases actionZero : t.toNat / 64 = 0
                  · simpa [options, notEnd, head, pad, engineFits, lenEq, router, jumbo,
                      area, restEq, walkOptions, over, known, notPadN, unknown, actionZero, remaining,
                      protocolConfig6, optionAction] using next
                  · by_cases actionOne : t.toNat / 64 = 1
                    · simp [options, notEnd, head, pad, engineFits, lenEq, router, jumbo,
                        known, actionZero, actionOne, OptionReportSound]
                    · have actionLarge : 2 ≤ t.toNat / 64 := by omega
                      by_cases actionTwo : t.toNat / 64 = 2
                      all_goals cases mc <;>
                        simp [options, notEnd, head, pad, engineFits, lenEq, router, jumbo,
                          area, restEq, walkOptions, over, known, notPadN, unknown, actionZero,
                          actionOne, actionTwo, protocolConfig6, optionAction, OptionReportSound,
                          Ipv6Error.report, actionLarge]

theorem slice_slice (p : Bytes) (position count offset size : Nat)
    (room : offset + size ≤ count) :
    slice (slice p position count) offset size = slice p (position + offset) size := by
  simp only [slice, List.drop_take, List.take_take, List.drop_drop]
  congr 1
  omega

def ChainHasError (w : ChainWalk) (e : Ipv6Error) : Prop :=
  e ∈ w.soft ∨ ∃ errors, w.result = .error errors ∧ e ∈ errors

theorem chainHasError_lift {before after : ChainWalk} {e : Ipv6Error}
    (result : after.result = before.result)
    (soft : ∀ e ∈ before.soft, e ∈ after.soft) (has : ChainHasError before e) :
    ChainHasError after e := by
  rcases has with member | ⟨errors, stopped, member⟩
  · exact Or.inl (soft e member)
  · exact Or.inr ⟨errors, result.trans stopped, member⟩

set_option linter.unusedSimpArgs false in
theorem walk_problem_sound (cfg : Config) (p : Bytes) (limit : Nat) (mc : Bool)
    (fuel nh position field : Nat) (first : Bool) (bounded : limit ≤ p.length)
    (ordered : position ≤ limit)
    (normal : ¬ (first = true ∧ nh = 0 ∧ v6PayloadLength p = 0 ∧ validJumbo6 p = none))
    (code pointer : Nat) (exempt : Bool)
    (walked : walk cfg p limit mc fuel nh position field first = .problem code pointer exempt) :
    ∃ e, ChainHasError
      (walkChain (protocolConfig6 cfg) (payloadLength6 p) nh field first position
        (slice p position (limit - position)) (v6PayloadLength p)) e ∧
      e.report = .parameterProblem code pointer := by
  induction fuel generalizing nh position field first code pointer exempt with
  | zero => cases walked
  | succ fuel ih =>
    simp only [walk] at walked
    by_cases noNext : nh = 59
    · simp [noNext] at walked
    · simp only [noNext, ite_false] at walked
      by_cases misplaced : nh = 0 ∧ first = false
      · simp only [misplaced, ite_true] at walked
        cases walked
        refine ⟨.hopByHopMisplaced field, Or.inr ⟨[.hopByHopMisplaced field], ?_, by simp⟩, rfl⟩
        rw [walkChain.eq_def]
        simp [nhNoNext, nhHopByHop, noNext, misplaced]
      · simp only [misplaced, ite_false] at walked
        by_cases fragment : nh = 44
        · simp only [fragment, ite_true] at walked
          by_cases jumbo : payloadLength6 p > 65535
          · simp only [jumbo, ite_true] at walked
            cases walked
            refine ⟨.jumboMalformed position, Or.inr ⟨[.jumboMalformed position], ?_, by simp⟩, rfl⟩
            rw [walkChain.eq_def]
            simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, fragment, jumbo]
          · simp only [jumbo, ite_false] at walked
            by_cases over : limit < position + 8
            · simp [over] at walked
            · simp only [over, ite_false] at walked
              by_cases misplacedFragment : be16 p (position + 2) / 8 = 0 ∧ byteAt p position = 0
              · simp only [misplacedFragment, ite_true] at walked
                cases walked
                have length := slice_length p position limit bounded ordered
                have head : byteAt (slice p position (limit - position)) 0 = byteAt p position := by
                  simpa using byteAt_slice p position (limit - position) 0 (by omega)
                have offset := be16_slice_of_room p position (limit - position) 2 (by omega)
                have complete : ¬ (slice p position (limit - position)).length < 8 := by omega
                refine ⟨.hopByHopMisplaced position, Or.inr ⟨[.hopByHopMisplaced position], ?_, by simp⟩, rfl⟩
                rw [walkChain.eq_def]
                simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, fragment, jumbo,
                  complete, head, offset, misplacedFragment]
              · simp only [misplacedFragment, ite_false] at walked
                cases walked
        · simp only [fragment, ite_false] at walked
          by_cases extension : nh = 0 ∨ nh = 60 ∨ nh = 43
          · simp only [extension, ite_true] at walked
            have missing : (first && nh == 0 && v6PayloadLength p == 0 && (validJumbo6 p).isNone) = false := by
              apply Bool.eq_false_iff.mpr
              simpa [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] using normal
            simp only [missing, Bool.false_eq_true, ite_false] at walked
            let size := 8 + 8 * byteAt p (position + 1)
            by_cases over : limit < position + size
            · simp [size, over] at walked
            · have sized : position + size ≤ limit := by omega
              have tailLength := slice_length p position limit bounded ordered
              have tailEnough : ¬ (slice p position (limit - position)).length < 2 := by
                rw [tailLength]; dsimp [size] at sized; omega
              have tailHead : byteAt (slice p position (limit - position)) 0 = byteAt p position := by
                simpa using byteAt_slice p position (limit - position) 0 (by dsimp [size] at sized; omega)
              have tailLen : byteAt (slice p position (limit - position)) 1 = byteAt p (position + 1) :=
                byteAt_slice p position (limit - position) 1 (by dsimp [size] at sized; omega)
              have payloadRoom : 8 + 8 * byteAt (slice p position (limit - position)) 1 ≤
                  (slice p position (limit - position)).length := by rw [tailLen, tailLength]; dsimp [size] at sized; omega
              rw [tailLen] at payloadRoom
              have content : slice (slice p position (limit - position)) 2 (size - 2) =
                  slice p (position + 2) (size - 2) :=
                slice_slice p position (limit - position) 2 (size - 2) (by dsimp [size] at sized ⊢; omega)
              have rest : (slice p position (limit - position)).drop size =
                  slice p (position + size) (limit - (position + size)) := slice_drop p position limit size
              have contentRest : slice p (position + 2) (size - 2) =
                  slice p (position + 2) (position + size - (position + 2)) := by congr 1; omega
              dsimp only [size] at content rest contentRest
              simp only [show ¬ limit < position + (8 + 8 * byteAt p (position + 1)) from over,
                ite_false] at walked
              by_cases routing : nh = 43
              · simp only [routing, ite_true] at walked
                have segments : byteAt (slice (slice p position (limit - position)) 2 (size - 2)) 1 =
                    byteAt p (position + 3) := by
                  rw [content, byteAt_slice p (position + 2) (size - 2) 1 (by dsimp [size]; omega)]
                dsimp only [size] at segments
                by_cases zero : byteAt p (position + 3) = 0
                · simp only [zero, ite_true] at walked
                  obtain ⟨e, has, report⟩ := ih (byteAt p position) (position + size) position false
                    sized (by simp) code pointer exempt walked
                  refine ⟨e, chainHasError_lift ?_ ?_ has, report⟩
                  · rw [walkChain.eq_def]
                    simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, routing, tailEnough,
                      tailLen, payloadRoom, show size = 8 + 8 * byteAt p (position + 1) from rfl,
                      tailHead, segments, zero, ← rest]
                  · intro error member
                    rw [walkChain.eq_def]
                    simpa [nhNoNext, nhHopByHop, nhDestination, nhRouting, routing, tailEnough,
                      tailLen, payloadRoom, show size = 8 + 8 * byteAt p (position + 1) from rfl,
                      tailHead, segments, zero, ← rest] using member
                · simp only [zero, ite_false] at walked
                  cases walked
                  refine ⟨.routingUnrecognized (position + 2), Or.inr ⟨[.routingUnrecognized (position + 2)], ?_, by simp⟩, rfl⟩
                  rw [walkChain.eq_def]
                  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, routing, tailEnough,
                    tailLen, payloadRoom, show size = 8 + 8 * byteAt p (position + 1) from rfl,
                    segments, zero]
              · simp only [routing, ite_false] at walked
                have optionsKind : nh = 0 ∨ nh = 60 := by
                  rcases extension with h | h | h
                  · exact Or.inl h
                  · exact Or.inr h
                  · exact False.elim (routing h)
                have opts := options_report_sound cfg p mc (nh == 0) (size - 2) (position + 2)
                  (position + size) position (by omega) (by dsimp [size]; omega)
                rw [← contentRest] at opts
                cases optionResult : options cfg p mc (nh == 0) (size - 2) (position + 2) (position + size) with
                | discard => simp [size, optionResult] at walked
                | ok =>
                  have stopped : (walkOptions (protocolConfig6 cfg) (nh == 0) position
                      (v6PayloadLength p) (position + 2) (slice p (position + 2) (size - 2))).stop = none := by
                    simpa [optionResult, OptionReportSound] using opts
                  simp only [Bool.beq_eq_decide_eq] at stopped
                  dsimp only [size] at stopped
                  have continued : walk cfg p limit mc fuel (byteAt p position) (position + size) position false =
                      .problem code pointer exempt := by simpa [size, optionResult, missing] using walked
                  obtain ⟨e, has, report⟩ := ih (byteAt p position) (position + size) position false
                    sized (by simp) code pointer exempt continued
                  refine ⟨e, chainHasError_lift ?_ ?_ has, report⟩
                  · rw [walkChain.eq_def]
                    simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, noNext, misplaced,
                      extension, optionsKind, routing, tailEnough, tailLen, payloadRoom, tailHead, ← rest,
                      show size = 8 + 8 * byteAt p (position + 1) from rfl, content, stopped]
                    erw [stopped]
                  · intro error member
                    rw [walkChain.eq_def]
                    simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, noNext, misplaced,
                      extension, optionsKind, routing, tailEnough, tailLen, payloadRoom, tailHead, ← rest,
                      show size = 8 + 8 * byteAt p (position + 1) from rfl, content, stopped]
                    erw [stopped]
                    apply List.mem_append_right
                    simpa only [show size = 8 + 8 * byteAt p (position + 1) from rfl, ← rest] using member
                | problem ptr exception =>
                  have simple : Walk.problem 2 ptr exception = .problem code pointer exempt := by
                    simpa [size, optionResult] using walked
                  cases simple
                  obtain ⟨e, stopped, report⟩ := by simpa [optionResult, OptionReportSound] using opts
                  simp only [Bool.beq_eq_decide_eq] at stopped
                  refine ⟨e, Or.inr ⟨[e], ?_, by simp⟩, report⟩
                  rw [walkChain.eq_def]
                  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, noNext, misplaced,
                    extension, optionsKind, routing, tailEnough, tailLen, payloadRoom, tailHead,
                    show size = 8 + 8 * byteAt p (position + 1) from rfl, content, stopped]
                  erw [stopped]
                | malformed ptr =>
                  have simple : Walk.problem 0 ptr false = .problem code pointer exempt := by
                    simpa [size, optionResult] using walked
                  cases simple
                  obtain ⟨e, stopped, report⟩ := by simpa [optionResult, OptionReportSound] using opts
                  simp only [Bool.beq_eq_decide_eq] at stopped
                  refine ⟨e, Or.inr ⟨[e], ?_, by simp⟩, report⟩
                  rw [walkChain.eq_def]
                  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, noNext, misplaced,
                    extension, optionsKind, routing, tailEnough, tailLen, payloadRoom, tailHead,
                    show size = 8 + 8 * byteAt p (position + 1) from rfl, content, stopped]
                  erw [stopped]
          · simp only [extension, ite_false] at walked
            by_cases known : nh = 50 ∨ nh = 51 ∨ nh = 58 ∨ cfg.upper6 nh = true
            · simp [known] at walked
            · simp only [known, ite_false] at walked
              cases walked
              have notAh : nh ≠ 51 := fun h => known (Or.inr (Or.inl h))
              have notEsp : nh ≠ 50 := fun h => known (Or.inl h)
              have notUpper : ¬ (nh = 58 ∨ cfg.upper6 nh = true) :=
                fun h => known (Or.inr (Or.inr h))
              refine ⟨.nextHeaderUnrecognized field, Or.inr ⟨[.nextHeaderUnrecognized field], ?_, by simp⟩, rfl⟩
              rw [walkChain.eq_def]
              simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth,
                nhIcmpv6, noNext, misplaced, extension, fragment, known, protocolConfig6,
                notAh, notEsp, notUpper]

namespace JumboDiagnosticExamples

def packet (kind : UInt8) : Bytes :=
  [0x60, 0, 0, 0, 0, 0, 0, 64] ++ natBytes 16 2 ++ RfcExamples.local6 ++
    [58, 0, 128, 0, 0, 0, 0, 0] ++ [kind, 0, 0, 0, 0, 0, 0, 0]

theorem problem_preserves_invoking :
    (problem6 (packet 128) 40 2 42).invoking = packet 128 := by decide +kernel

theorem option_problem_has_cause :
    Icmp6ErrorFor (protocolConfig6 RfcExamples.config) (packet 128)
      (.headerError (.optionUnrecognized 42 2)) (.parameterProblem 2 42 []) := by
  refine ⟨?_, [], rfl⟩
  refine ⟨by decide +kernel, by decide +kernel, Or.inr ⟨[.optionUnrecognized 42 2], ?_, by simp⟩⟩
  decide +kernel

theorem option_problem_queued (s : Machine) :
    Receive6 RfcExamples.config s (packet 128) 40 0 40 6 true false false
      { s with errors := s.errors ++ [problem6 (packet 128) 40 2 42] } := by
  have walked : walkFrom RfcExamples.config (packet 128) 40 0 40 6 true =
      .problem 2 42 true := by decide +kernel
  have allowed : mayReport6 RfcExamples.config (packet 128) 40 false true = true := by decide +kernel
  simpa only [Machine.report, allowed, ite_true, Machine.drop] using
    (Receive6.problem s (packet 128) 40 0 40 6 true false false 2 42 true walked)

/-- An unknown option does not permit an error about an ICMPv6 error hidden
after that option, even when the bad Jumbo length field supplies no bound. -/
theorem hidden_error_suppressed :
    mayReport6 RfcExamples.config (packet 1) 40 false true = false := by decide +kernel

theorem hidden_error_not_queued (s : Machine) :
    Receive6 RfcExamples.config s (packet 1) 40 0 40 6 true false false s := by
  have walked : walkFrom RfcExamples.config (packet 1) 40 0 40 6 true =
      .problem 2 42 true := by decide +kernel
  simpa only [Machine.report, hidden_error_suppressed, Bool.false_eq_true, ite_false, Machine.drop] using
    (Receive6.problem s (packet 1) 40 0 40 6 true false false 2 42 true walked)

end JumboDiagnosticExamples

#print axioms JumboDiagnosticExamples.option_problem_has_cause
#print axioms JumboDiagnosticExamples.option_problem_queued
#print axioms JumboDiagnosticExamples.hidden_error_not_queued
#print axioms options_report_sound
#print axioms walk_problem_sound

end IpSpec.Interface
