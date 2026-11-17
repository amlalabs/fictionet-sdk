import IpErrorCauses6
import IpPacketPrefix

namespace IpSpec.Interface

open FictionetSpec.Ip

/-- A processed extension prefix retains the errors and fragment entries of
the remaining header chain. -/
structure ChainIncludes (outer inner : ChainWalk) : Prop where
  errors : ∀ e, ChainHasError inner e → ChainHasError outer e
  fragments : ∀ e ∈ inner.exts, e ∈ outer.exts

theorem ChainIncludes.refl (w : ChainWalk) : ChainIncludes w w :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem ChainIncludes.trans {a b c : ChainWalk} (ab : ChainIncludes a b)
    (bc : ChainIncludes b c) : ChainIncludes a c :=
  ⟨fun e h => ab.errors e (bc.errors e h), fun e h => ab.fragments e (bc.fragments e h)⟩

theorem chainIncludes_of_fields {outer inner : ChainWalk}
    (result : outer.result = inner.result)
    (soft : ∀ e ∈ inner.soft, e ∈ outer.soft)
    (exts : ∀ e ∈ inner.exts, e ∈ outer.exts) : ChainIncludes outer inner :=
  ⟨fun _ has => chainHasError_lift result soft has, exts⟩

theorem walk_fragment_checks (cfg : Config) (p : Bytes) (limit : Nat) (mc : Bool) {fp ff : Nat} :
    ∀ fuel nh position field first,
    walk cfg p limit mc fuel nh position field first = .fragment fp ff →
    payloadLength6 p ≤ 65535 ∧ ¬ (fragOffset p fp = 0 ∧ fragNext p fp = 0) := by
  intro fuel
  induction fuel with
  | zero => intro nh position field first walked; cases walked
  | succ fuel ih =>
    intro nh position field first walked
    simp only [walk] at walked
    repeat' split at walked
    all_goals first
      | (cases walked; done)
      | (injection walked with samePosition sameField
         subst samePosition sameField
         exact ⟨by omega, by assumption⟩)
      | (exact ih _ _ _ _ walked)

set_option linter.unusedSimpArgs false in
theorem walk_fragment_prefix (cfg : Config) (p : Bytes) (limit : Nat) (mc : Bool)
    (fuel nh position field : Nat) (first : Bool) (bounded : limit ≤ p.length)
    (ordered : position ≤ limit)
    (normal : ¬ (first = true ∧ nh = 0 ∧ v6PayloadLength p = 0 ∧ jumboField6 p = none))
    (fp ff : Nat) (walked : walk cfg p limit mc fuel nh position field first = .fragment fp ff) :
    ChainIncludes
      (walkChain (protocolConfig6 cfg) (payloadLength6 p) nh field first position
        (slice p position (limit - position)) (v6PayloadLength p))
      (walkChain (protocolConfig6 cfg) (payloadLength6 p) 44 ff false fp
        (slice p fp (limit - fp)) (v6PayloadLength p)) := by
  induction fuel generalizing nh position field first fp ff with
  | zero => cases walked
  | succ fuel ih =>
    simp only [walk] at walked
    by_cases noNext : nh = 59
    · simp [noNext] at walked
    · simp only [noNext, ite_false] at walked
      by_cases misplaced : nh = 0 ∧ first = false
      · simp [misplaced] at walked
      · simp only [misplaced, ite_false] at walked
        by_cases fragment : nh = 44
        · simp only [fragment, ite_true] at walked
          by_cases jumbo : payloadLength6 p > 65535
          · simp [jumbo] at walked
          · simp only [jumbo, ite_false] at walked
            by_cases over : limit < position + 8
            · simp [over] at walked
            · simp only [over, ite_false] at walked
              by_cases misplacedFragment : be16 p (position + 2) / 8 = 0 ∧ byteAt p position = 0
              · simp [misplacedFragment] at walked
              · simp only [misplacedFragment, ite_false] at walked
                cases walked
                have same :
                    walkChain (protocolConfig6 cfg) (payloadLength6 p) 44 field first position
                        (slice p position (limit - position)) (v6PayloadLength p) =
                      walkChain (protocolConfig6 cfg) (payloadLength6 p) 44 field false position
                        (slice p position (limit - position)) (v6PayloadLength p) := by
                  conv_lhs => rw [walkChain.eq_def]
                  conv_rhs => rw [walkChain.eq_def]
                  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment]
                rw [fragment, same]
                exact .refl _
        · simp only [fragment, ite_false] at walked
          by_cases extension : nh = 0 ∨ nh = 60 ∨ nh = 43
          · simp only [extension, ite_true] at walked
            have missing : (first && nh == 0 && v6PayloadLength p == 0 && (jumboField6 p).isNone) = false := by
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
              have payloadRoom : 8 + 8 * byteAt p (position + 1) ≤
                  (slice p position (limit - position)).length := by rw [tailLength]; dsimp [size] at sized; omega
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
                  have suffix := ih (byteAt p position) (position + size) position false
                    sized (by simp) fp ff walked
                  apply ChainIncludes.trans (b := _) _ suffix
                  apply chainIncludes_of_fields
                  · rw [walkChain.eq_def]
                    simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, routing, tailEnough,
                      tailLen, payloadRoom, show size = 8 + 8 * byteAt p (position + 1) from rfl,
                      tailHead, segments, zero, ← rest]
                  · intro error member
                    rw [walkChain.eq_def]
                    simpa [nhNoNext, nhHopByHop, nhDestination, nhRouting, routing, tailEnough,
                      tailLen, payloadRoom, show size = 8 + 8 * byteAt p (position + 1) from rfl,
                      tailHead, segments, zero, ← rest] using member
                  · intro entry member
                    rw [walkChain.eq_def]
                    simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, routing, tailEnough,
                      tailLen, payloadRoom, show size = 8 + 8 * byteAt p (position + 1) from rfl,
                      tailHead, segments, zero, ← rest]
                    right
                    simpa only [show size = 8 + 8 * byteAt p (position + 1) from rfl, ← rest] using member
                · simp [zero] at walked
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
                | problem ptr exception => simp [size, optionResult] at walked
                | malformed ptr => simp [size, optionResult] at walked
                | ok =>
                  have stopped : (walkOptions (protocolConfig6 cfg) (nh == 0) position
                      (v6PayloadLength p) (position + 2) (slice p (position + 2) (size - 2))).stop = none := by
                    simpa [optionResult, OptionReportSound] using opts
                  simp only [Bool.beq_eq_decide_eq] at stopped
                  dsimp only [size] at stopped
                  have continued : walk cfg p limit mc fuel (byteAt p position) (position + size) position false =
                      .fragment fp ff := by simpa [size, optionResult, missing] using walked
                  have suffix := ih (byteAt p position) (position + size) position false
                    sized (by simp) fp ff continued
                  apply ChainIncludes.trans (b := _) _ suffix
                  apply chainIncludes_of_fields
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
                  · intro entry member
                    rw [walkChain.eq_def]
                    simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, noNext, misplaced,
                      extension, optionsKind, routing, tailEnough, tailLen, payloadRoom, tailHead, ← rest,
                      show size = 8 + 8 * byteAt p (position + 1) from rfl, content, stopped]
                    erw [stopped]
                    simp only [List.mem_cons]
                    right
                    simpa only [show size = 8 + 8 * byteAt p (position + 1) from rfl, ← rest] using member
          · simp only [extension, ite_false] at walked
            split at walked <;> cases walked

theorem reported_chain_has_error (cfg : Ipv6Config) (p : Bytes) (e : Ipv6Error)
    (bounded : 40 + v6PacketPayloadLength p ≤ p.length) (version : v6Version p = 6)
    (code pointer : Nat) (report : e.report = .parameterProblem code pointer)
    (has : ChainHasError (ipv6Walk cfg p) e) : Ipv6HasError cfg p e := by
  cases e <;> first | exact ⟨bounded, version, has⟩ | cases report

set_option linter.unusedSimpArgs false in
theorem missing_jumbo_problem (cfg : Config) (p : Bytes) (ok : WellFormed6 p)
    (base : v6PayloadLength p = 0) (nextHeader : byteAt p 6 = 0)
    (jumbo : jumboField6 p = none) (code pointer : Nat) (exempt : Bool)
    (walked : walkFrom cfg p (40 + payloadLength6 p) (byteAt p 6) 40 6 true =
      .problem code pointer exempt) :
    ∃ e, Ipv6HasError (protocolConfig6 cfg) p e ∧ e.report = .parameterProblem code pointer := by
  have missing : v6JumboField p = none := by
    cases found : v6JumboField p with
    | none => rfl
    | some value => simp [jumboField6, found] at jumbo
  have length : payloadLength6 p = 0 := by simp [payloadLength6, v6PacketPayloadLength, base, missing]
  have condition : v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6JumboField p = none :=
    ⟨base, nextHeader, missing⟩
  have good : 40 + v6PacketPayloadLength p ≤ p.length := ok.2.2
  have version : v6Version p = 6 := ok.2.1
  simp [walkFrom, walk, length, nextHeader, base, jumbo] at walked
  have sizeEq : 8 + 8 * byteAt p 41 - 2 = 6 + 8 * byteAt p 41 := by omega
  have finishEq : 40 + (8 + 8 * byteAt p 41) = 48 + 8 * byteAt p 41 := by omega
  rw [sizeEq, finishEq] at walked
  by_cases header : 48 + 8 * byteAt p 41 ≤ p.length
  · have opts := options_report_sound cfg p (multicast6 (destination6 p)) true
      (6 + 8 * byteAt p 41) 42 (48 + 8 * byteAt p 41) 40 header (by omega)
    have area : 48 + 8 * byteAt p 41 - 42 = 6 + 8 * byteAt p 41 := by omega
    rw [area] at opts
    have noOver : ¬ p.length < 48 + 8 * byteAt p 41 := by omega
    simp only [noOver, ite_false] at walked
    cases result : options cfg p (multicast6 (destination6 p)) true
        (6 + 8 * byteAt p 41) 42 (48 + 8 * byteAt p 41) with
    | discard => simp [result, Nat.add_assoc] at walked
    | ok =>
      have simple : Walk.problem 0 4 false = .problem code pointer exempt := by
        simpa [result, Nat.add_assoc] using walked
      cases simple
      have stopped : (walkOptions (protocolConfig6 cfg) true 40 0 42
          (slice p 42 (6 + 8 * byteAt p 41))).stop = none := by
        simpa [result, OptionReportSound, base] using opts
      refine ⟨.jumboMalformed 4, reported_chain_has_error _ p _ good version 0 4 rfl
        (Or.inr ⟨[.jumboMalformed 4], ?_, by simp⟩), rfl⟩
      simp only [ipv6Walk, condition, ite_true, header, stopped]
      rfl
    | problem ptr special =>
      have simple : Walk.problem 2 ptr special = .problem code pointer exempt := by
        simpa [result, Nat.add_assoc] using walked
      cases simple
      obtain ⟨e, stopped, report⟩ := by simpa [result, OptionReportSound, base] using opts
      refine ⟨e, reported_chain_has_error _ p e good version _ _ report
        (Or.inr ⟨[e], ?_, by simp⟩), report⟩
      simp only [ipv6Walk, condition, ite_true, header, stopped]
      rfl
    | malformed ptr =>
      have simple : Walk.problem 0 ptr false = .problem code pointer exempt := by
        simpa [result, Nat.add_assoc] using walked
      cases simple
      obtain ⟨e, stopped, report⟩ := by simpa [result, OptionReportSound, base] using opts
      refine ⟨e, reported_chain_has_error _ p e good version _ _ report
        (Or.inr ⟨[e], ?_, by simp⟩), report⟩
      simp only [ipv6Walk, condition, ite_true, header, stopped]
      rfl
  · have over : p.length < 48 + 8 * byteAt p 41 := by omega
    simp only [over, ite_true] at walked
    cases walked
    refine ⟨.jumboMalformed 4, reported_chain_has_error _ p _ good version 0 4 rfl
      (Or.inr ⟨[.jumboMalformed 4], ?_, by simp⟩), rfl⟩
    simp only [ipv6Walk, condition, ite_true, header, ite_false]
    rfl

theorem root_problem_header_fits (cfg : Config) (p : Bytes) (code pointer : Nat) (exempt : Bool)
    (next : byteAt p 6 = 0)
    (normal : ¬ (v6PayloadLength p = 0 ∧ byteAt p 6 = 0 ∧ jumboField6 p = none))
    (walked : walkFrom cfg p (40 + payloadLength6 p) (byteAt p 6) 40 6 true =
      .problem code pointer exempt) :
    48 + 8 * byteAt p 41 ≤ 40 + payloadLength6 p := by
  have missing : ¬ (v6PayloadLength p = 0 ∧ jumboField6 p = none) :=
    fun h => normal ⟨h.1, next, h.2⟩
  have flag : (v6PayloadLength p == 0 && (jumboField6 p).isNone) = false := by
    apply Bool.eq_false_iff.mpr
    simpa [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] using missing
  by_contra no
  have over : 40 + payloadLength6 p < 40 + (8 + 8 * byteAt p 41) := by omega
  simp [walkFrom, walk, next, flag, over] at walked

theorem initial_problem_has_error (cfg : Config) (p : Bytes) (ok : WellFormed6 p)
    (code pointer : Nat) (exempt : Bool)
    (walked : walkFrom cfg p (40 + payloadLength6 p) (byteAt p 6) 40 6 true =
      .problem code pointer exempt) :
    ∃ e, Ipv6HasError (protocolConfig6 cfg)
      (problem6 p (40 + payloadLength6 p) code pointer).invoking e ∧
      e.report = .parameterProblem code pointer := by
  classical
  by_cases missing : v6PayloadLength p = 0 ∧ byteAt p 6 = 0 ∧ jumboField6 p = none
  · obtain ⟨e, has, report⟩ := missing_jumbo_problem cfg p ok missing.1 missing.2.1 missing.2.2
      code pointer exempt walked
    exact ⟨e, by simpa [problem6, errorLimit6, missing] using has, report⟩
  · have normal : ¬ (true = true ∧ byteAt p 6 = 0 ∧ v6PayloadLength p = 0 ∧ jumboField6 p = none) := by
      rintro ⟨_, next, base, jumbo⟩
      exact missing ⟨base, next, jumbo⟩
    obtain ⟨e, has, report⟩ := walk_problem_sound cfg p (40 + payloadLength6 p)
      (multicast6 (destination6 p)) (40 + payloadLength6 p + 1) (byteAt p 6) 40 6 true
      ok.2.2 (by omega) normal code pointer exempt walked
    have notSpecial : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6JumboField p = none) := by
      rintro ⟨base, next, field⟩
      exact missing ⟨base, next, by simp only [jumboField6, field, Option.map_none]⟩
    simp only [v6NextHeader] at notSpecial
    have rootWalk : ipv6Walk (protocolConfig6 cfg) p =
        walkChain (protocolConfig6 cfg) (payloadLength6 p) (byteAt p 6) 6 true 40
          (slice p 40 (40 + payloadLength6 p - 40)) (v6PayloadLength p) := by
      simp only [ipv6Walk, notSpecial, ite_false, v6NextHeader, v6Payload,
        Nat.add_sub_cancel_left]
      rfl
    have rawHas := reported_chain_has_error (protocolConfig6 cfg) p e ok.2.2 ok.2.1 code pointer report
      (by rw [rootWalk]; exact has)
    have header : v6NextHeader p ≠ 0 ∨ 48 + 8 * byteAt p 41 ≤ 40 + payloadLength6 p := by
      by_cases next : byteAt p 6 = 0
      · exact Or.inr (root_problem_header_fits cfg p code pointer exempt next missing walked)
      · exact Or.inl next
    have taken := (ipv6HasError_take_prefix (protocolConfig6 cfg) p (40 + payloadLength6 p)
      (Nat.le_add_right 40 _) header (Nat.le_refl _) e).mpr rawHas
    refine ⟨e, ?_, report⟩
    simpa only [problem6, errorLimit6, missing, ite_false] using taken

theorem initial_problem_action_errorFor (cfg : Config) (s : Machine) (p : Bytes) (ok : WellFormed6 p)
    (code pointer : Nat) (exempt : Bool)
    (walked : walkFrom cfg p (40 + payloadLength6 p) (byteAt p 6) 40 6 true =
      .problem code pointer exempt) {effect : IcmpEffect}
    (action : ErrorAction cfg s (problem6 p (40 + payloadLength6 p) code pointer) effect) :
    ∀ o ∈ effect.outgoing, ∃ e message, o.message = .v6 message ∧
      Icmp6ErrorFor (protocolConfig6 cfg)
        (problem6 p (40 + payloadLength6 p) code pointer).invoking (.headerError e) message := by
  obtain ⟨e, has, report⟩ := initial_problem_has_error cfg p ok code pointer exempt walked
  cases action with
  | send source quote sourceValid enabled credit quoted bounded =>
    intro o member
    simp only [List.mem_singleton] at member
    subst member
    refine ⟨e, .parameterProblem (BitVec.ofNat 8 code) (BitVec.ofNat 32 pointer) quote, rfl, has, ?_⟩
    rw [report]
    exact ⟨quote, rfl⟩
  | limited => intro o member; cases member
  | disabled => intro o member; cases member
  | noSource => intro o member; cases member

#print axioms walk_fragment_prefix
#print axioms missing_jumbo_problem
#print axioms initial_problem_has_error
#print axioms initial_problem_action_errorFor

end IpSpec.Interface
