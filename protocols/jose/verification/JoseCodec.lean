module

public import FictionetProtoJose.Groups.compact_Compact_split
public import JoseProtoFacts
import all Aeneas.Std.Scalar.Ops.Add

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose

namespace JoseCodec

/-- The delimiter scan either finds the first period in the suffix or
returns the length as its sentinel. -/
def FirstDot (wire : Bytes) (start stop : Nat) : Prop :=
  start ≤ stop ∧ stop ≤ wire.length ∧
  (∀ i, start ≤ i → i < stop → wire[i]? ≠ some JoseProtoSpec.dot) ∧
  (stop < wire.length → wire[stop]? = some JoseProtoSpec.dot)

theorem firstDot_unique {wire : Bytes} {start a b : Nat}
    (ha : FirstDot wire start a) (hb : FirstDot wire start b) : a = b := by
  obtain ⟨la, ua, na, da⟩ := ha
  obtain ⟨lb, ub, nb, db⟩ := hb
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with ab | ba
  · exact nb a la ab (da (by omega))
  · exact na b lb ba (db (by omega))

/-- A finite execution of the translated loop, counting exactly one
condition check for each visited position, including termination. -/
inductive DotRun (wire : Slice U8) : Usize → Usize → Nat → Prop where
  | endOfSlice {start : Usize} (h : wire.length ≤ start.val) :
      DotRun wire start (Slice.len wire) 1
  | found {start : Usize} (h : start.val < wire.length)
      (dot : wire.val[start.val]? = some JoseProtoSpec.dot) : DotRun wire start start 1
  | advance {start next stop : Usize} {steps : Nat}
      (h : start.val < wire.length) (letter : wire.val[start.val]? ≠ some JoseProtoSpec.dot)
      (nextStep : start + 1#usize = ok next) (tail : DotRun wire next stop steps) :
      DotRun wire start stop (steps + 1)

theorem DotRun.realizes {wire : Slice U8} {start stop : Usize} {steps : Nat}
    (run : DotRun wire start stop steps) : compact.find_dot wire start = ok stop := by
  induction run with
  | @endOfSlice start h =>
    unfold compact.find_dot
    rw [compact.find_dot_loop]
    have h' : ¬ start < Slice.len wire := by scalar_tac
    simp [h']
  | @found start h atDot =>
    unfold compact.find_dot
    rw [compact.find_dot_loop]
    have h' : start < Slice.len wire := by scalar_tac
    have rd : wire.index_usize start = ok JoseProtoSpec.dot := by
      simp [Slice.index_usize, atDot]
    simp [h', rd, JoseProtoSpec.dot]
  | @advance start next stop steps h letter nextStep tail ih =>
    unfold compact.find_dot at ih ⊢
    rw [compact.find_dot_loop]
    have h' : start < Slice.len wire := by scalar_tac
    have rd : wire.index_usize start = ok wire.val[start.val] := by
      rw [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]
      rfl
    have ne : wire.val[start.val] ≠ 46#u8 := by
      intro same
      apply letter
      exact (List.getElem?_eq_getElem h).trans (congrArg some same)
    simp [h', rd, ne, nextStep, ih]

private theorem next_index (wire : Slice U8) (start : Usize) (h : start.val < wire.length) :
    ∃ next : Usize, start + 1#usize = ok next ∧ next.val = start.val + 1 := by
  have b : start.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
    have hn := Slice.length_ineq wire
    rw [← UScalar.max_USize_eq, UScalar.max] at hn
    change start.val < wire.val.length at h
    omega
  let next : Usize := UScalar.ofNatCore (start.val + 1) b
  refine ⟨next, ?_, by simp [next]⟩
  show UScalar.add start 1#usize = ok next
  have hCheck : start.val + 1 < 2 ^ System.Platform.numBits := b
  simp [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, hCheck, next]

theorem dot_run_progress (wire : Slice U8) (start : Usize)
    (fits : start.val ≤ wire.length) :
    ∃ stop steps, DotRun wire start stop steps ∧ FirstDot wire.val start.val stop.val ∧
      steps = stop.val - start.val + 1 := by
  by_cases inBounds : start.val < wire.length
  · by_cases atDot : wire.val[start.val]? = some JoseProtoSpec.dot
    · exact ⟨start, 1, .found inBounds atDot, ⟨le_rfl, fits, by omega, fun _ => atDot⟩, by simp⟩
    · obtain ⟨next, executes, nextVal⟩ := next_index wire start inBounds
      have nextFits : next.val ≤ wire.length := by omega
      obtain ⟨stop, steps, trace, ⟨lo, hi, before, last⟩, count⟩ :=
        dot_run_progress wire next nextFits
      change stop.val ≤ wire.length at hi
      refine ⟨stop, steps + 1, .advance inBounds atDot executes trace,
        ⟨by omega, hi, ?_, last⟩, by omega⟩
      intro i a b
      by_cases same : i = start.val
      · simpa [same] using atDot
      · exact before i (by omega) b
  · have same : start.val = wire.length := by omega
    have len : (Slice.len wire).val = wire.length := rfl
    refine ⟨Slice.len wire, 1, .endOfSlice (by omega), ?_, ?_⟩
    · rw [len, same]
      exact ⟨le_rfl, le_rfl, fun _ lo hi => False.elim (Nat.not_lt_of_ge lo hi),
        fun ill => False.elim (Nat.lt_irrefl _ ill)⟩
    · rw [len, same]; simp
termination_by wire.length - start.val
decreasing_by omega

theorem translated_find_dot (wire : Slice U8) (start : Usize)
    (fits : start.val ≤ wire.length) :
    ∃ stop steps, compact.find_dot wire start = ok stop ∧
      DotRun wire start stop steps ∧ FirstDot wire.val start.val stop.val ∧
      steps ≤ wire.length - start.val + 1 := by
  obtain ⟨stop, steps, trace, whereDot, stepsEq⟩ := dot_run_progress wire start fits
  have stopFits : stop.val ≤ wire.length := whereDot.2.1
  exact ⟨stop, steps, trace.realizes, trace, whereDot, by omega⟩

/-- Exactly two periods, expressed through the order of their positions. -/
def Framing (wire : Bytes) (first second : Nat) : Prop :=
  FirstDot wire 0 first ∧ FirstDot wire (first + 1) second ∧
  second < wire.length ∧ FirstDot wire (second + 1) wire.length

theorem framing_unique {wire : Bytes} {a b c d : Nat}
    (ab : Framing wire a b) (cd : Framing wire c d) : a = c ∧ b = d := by
  have ac := firstDot_unique ab.1 cd.1
  subst c
  exact ⟨rfl, firstDot_unique ab.2.1 cd.2.1⟩

/-- The translated framing returns successfully exactly for the two-dot
grammar. The two positions it returns are the unique delimiter positions. -/
theorem translated_split (wire : Slice U8) :
    ∃ outcome, compact.Compact.split wire = ok outcome ∧
      ∀ first second : Usize, outcome = .Ok ⟨first, second⟩ ↔
        Framing wire.val first.val second.val := by
  obtain ⟨f, _, readFirst, _, firstDot, _⟩ := translated_find_dot wire 0#usize (by simp)
  change FirstDot wire.val 0 f.val at firstDot
  have fFits : f.val ≤ wire.length := firstDot.2.1
  by_cases fEnd : f = Slice.len wire
  · refine ⟨.Err .Compact, by simp [compact.Compact.split, readFirst, fEnd], ?_⟩
    intro first second
    constructor
    · intro h; cases h
    · intro grammar
      have fEq := firstDot_unique firstDot grammar.1
      have h1 := grammar.2.1.1
      have h2 : second.val < wire.length := grammar.2.2.1
      rw [fEnd, Slice.len_val] at fEq
      omega
  · have fIn : f.val < wire.length := by
      by_contra h
      apply fEnd
      apply UScalar.eq_of_val_eq
      rw [Slice.len_val]
      omega
    obtain ⟨fNext, advanceFirst, fNextVal⟩ := next_index wire f fIn
    obtain ⟨s, _, readSecond, _, secondDot, _⟩ :=
      translated_find_dot wire fNext (by omega)
    rw [fNextVal] at secondDot
    have sFits : s.val ≤ wire.length := secondDot.2.1
    by_cases sEnd : s = Slice.len wire
    · refine ⟨.Err .Compact, by simp [compact.Compact.split, readFirst, fEnd, advanceFirst, readSecond, sEnd], ?_⟩
      intro first second
      constructor
      · intro h; cases h
      · intro grammar
        have fEq := firstDot_unique firstDot grammar.1
        have sEq := firstDot_unique secondDot (fEq.symm ▸ grammar.2.1)
        have h2 : second.val < wire.length := grammar.2.2.1
        rw [sEnd, Slice.len_val] at sEq
        omega
    · have sIn : s.val < wire.length := by
        by_contra h
        apply sEnd
        apply UScalar.eq_of_val_eq
        rw [Slice.len_val]
        omega
      obtain ⟨sNext, advanceSecond, sNextVal⟩ := next_index wire s sIn
      obtain ⟨last, _, readLast, _, lastDot, _⟩ := translated_find_dot wire sNext (by omega)
      rw [sNextVal] at lastDot
      by_cases lastEnd : last = Slice.len wire
      · have grammar : Framing wire.val f.val s.val := by
          rw [lastEnd, Slice.len_val] at lastDot
          exact ⟨firstDot, secondDot, sIn, lastDot⟩
        refine ⟨.Ok ⟨f, s⟩, by simp [compact.Compact.split, readFirst, fEnd,
          advanceFirst, readSecond, sEnd, advanceSecond, readLast, lastEnd], ?_⟩
        intro first second
        constructor
        · rintro ⟨⟩; exact grammar
        · intro expected
          obtain ⟨fe, se⟩ := framing_unique grammar expected
          cases UScalar.eq_of_val_eq fe
          cases UScalar.eq_of_val_eq se
          rfl
      · have lastValNe : last.val ≠ wire.val.length :=
          fun h => lastEnd (UScalar.eq_of_val_eq (h.trans (Slice.len_val wire).symm))
        refine ⟨.Err .Compact, by simp [compact.Compact.split, readFirst, fEnd,
          advanceFirst, readSecond, sEnd, advanceSecond, readLast, lastValNe], ?_⟩
        intro first second
        constructor
        · intro h; cases h
        · intro grammar
          have fEq := firstDot_unique firstDot grammar.1
          have sEq := firstDot_unique secondDot (fEq.symm ▸ grammar.2.1)
          have lEq := firstDot_unique lastDot (sEq.symm ▸ grammar.2.2.2)
          exact (lastEnd (UScalar.eq_of_val_eq (by simpa using lEq))).elim

theorem translated_split_iff (wire : Slice U8) (first second : Usize) :
    compact.Compact.split wire = ok (.Ok ⟨first, second⟩) ↔
      Framing wire.val first.val second.val := by
  obtain ⟨outcome, runs, accepts⟩ := translated_split wire
  rw [runs]
  exact ⟨fun h => (accepts _ _).mp (Result.ok_injective h), fun h => congrArg ok ((accepts _ _).mpr h)⟩

/-- The splitter runs each delimiter scan only when the preceding scan
found a period. The third scan stops at either the slice end or an extra
period. Each constructor counts the scans that were actually entered. -/
inductive FramingWork (wire : Slice U8) : Nat → Prop where
  | firstEnd (scan : DotRun wire 0#usize (Slice.len wire) a) : FramingWork wire a
  | secondEnd (first : DotRun wire 0#usize f a) (inside : f.val < wire.length)
      (advance : f + 1#usize = ok next) (second : DotRun wire next (Slice.len wire) b) :
      FramingWork wire (a + b)
  | third (first : DotRun wire 0#usize f a) (firstInside : f.val < wire.length)
      (firstAdvance : f + 1#usize = ok next) (second : DotRun wire next s b)
      (secondInside : s.val < wire.length) (secondAdvance : s + 1#usize = ok lastStart)
      (third : DotRun wire lastStart last c) : FramingWork wire (a + b + c)

/-- The translated splitter returns an ordinary Rust result on all wire
inputs. Its scans make at most one check per byte plus the end check,
including when the input has too few or too many periods. -/
theorem translated_split_work (wire : Slice U8) :
    compact.Compact.split wire ⦃ _ => ∃ checks, FramingWork wire checks ∧
      checks ≤ wire.val.length + 1 ⦄ := by
  obtain ⟨f, a, first, foundFirst, aEq⟩ := dot_run_progress wire 0#usize (by simp)
  have firstFits : f.val ≤ wire.val.length := foundFirst.2.1
  change a = f.val - 0 + 1 at aEq
  by_cases firstEnd : f = Slice.len wire
  · subst f
    simp only [compact.Compact.split, first.realizes, bind_ok, ↓reduceIte, WP.spec_ok]
    exact ⟨a, .firstEnd first, by simp [aEq]⟩
  have firstInside : f.val < wire.val.length := by
    by_contra outside
    exact firstEnd (UScalar.eq_of_val_eq (show f.val = wire.val.length by omega))
  obtain ⟨next, firstAdvance, nextVal⟩ := next_index wire f firstInside
  obtain ⟨s, b, second, foundSecond, bEq⟩ := dot_run_progress wire next (by
    change next.val ≤ wire.val.length
    omega)
  have secondFits : s.val ≤ wire.val.length := foundSecond.2.1
  have secondAfter : next.val ≤ s.val := foundSecond.1
  by_cases secondEnd : s = Slice.len wire
  · subst s
    simp only [compact.Compact.split, first.realizes, bind_ok, ite_eq_right firstEnd,
      firstAdvance, second.realizes, ↓reduceIte, WP.spec_ok]
    change b = wire.val.length - next.val + 1 at bEq
    exact ⟨a + b, .secondEnd first firstInside firstAdvance second, by omega⟩
  have secondInside : s.val < wire.val.length := by
    by_contra outside
    exact secondEnd (UScalar.eq_of_val_eq (show s.val = wire.val.length by omega))
  obtain ⟨lastStart, secondAdvance, lastStartVal⟩ := next_index wire s secondInside
  obtain ⟨last, c, third, foundThird, cEq⟩ := dot_run_progress wire lastStart (by
    change lastStart.val ≤ wire.val.length
    omega)
  have lastFits : last.val ≤ wire.val.length := foundThird.2.1
  have lastAfter : lastStart.val ≤ last.val := foundThird.1
  simp only [compact.Compact.split, first.realizes, bind_ok, ite_eq_right firstEnd,
    firstAdvance, second.realizes, ite_eq_right secondEnd, secondAdvance, third.realizes]
  split <;> simp only [WP.spec_ok] <;>
    exact ⟨a + b + c, .third first firstInside firstAdvance second secondInside secondAdvance third,
      by omega⟩

theorem translated_framing_work (wire : Slice U8) (first second : Usize)
    (accepted : Framing wire.val first.val second.val) :
    ∃ afterFirst afterSecond : Usize, ∃ a b c : Nat,
      DotRun wire 0#usize first a ∧ DotRun wire afterFirst second b ∧
      DotRun wire afterSecond (Slice.len wire) c ∧ a + b + c = wire.val.length + 1 := by
  have fIn : first.val < wire.length := by
    have advance := accepted.2.1.1
    have sIn := accepted.2.2.1
    change second.val < wire.length at sIn
    omega
  have sIn : second.val < wire.length := accepted.2.2.1
  obtain ⟨afterFirst, _, firstVal⟩ := next_index wire first fIn
  obtain ⟨afterSecond, _, secondVal⟩ := next_index wire second sIn
  obtain ⟨f, a, firstRun, firstDot, aEq⟩ := dot_run_progress wire 0#usize (by simp)
  obtain ⟨s, b, secondRun, secondDot, bEq⟩ := dot_run_progress wire afterFirst (by omega)
  obtain ⟨last, c, finalRun, lastDot, cEq⟩ := dot_run_progress wire afterSecond (by omega)
  change FirstDot wire.val 0 f.val at firstDot
  rw [firstVal] at secondDot
  rw [secondVal] at lastDot
  have fEq := UScalar.eq_of_val_eq (firstDot_unique firstDot accepted.1)
  have sEq := UScalar.eq_of_val_eq (firstDot_unique secondDot accepted.2.1)
  have lastEq : last = Slice.len wire := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val]
    exact firstDot_unique lastDot accepted.2.2.2
  subst f s last
  refine ⟨afterFirst, afterSecond, a, b, c, firstRun, secondRun, finalRun, ?_⟩
  simp only [Slice.len_val] at cEq
  change c = wire.val.length - afterSecond.val + 1 at cEq
  change a = first.val + 1 at aEq
  have nextValid := accepted.2.1.1
  have finalValid : second.val < wire.val.length := accepted.2.2.1
  omega

private theorem scan_after_prefix (before rest : Bytes) (stop : Nat)
    (h : FirstDot rest 0 stop) : FirstDot (before ++ rest) before.length (before.length + stop) := by
  obtain ⟨_, inBounds, beforeDot, atDot⟩ := h
  refine ⟨by omega, by simp [inBounds], ?_, ?_⟩
  · intro i lo hi
    rw [List.getElem?_append_right lo]
    exact beforeDot _ (by omega) (by omega)
  · intro hi
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact atDot (by simp only [List.length_append] at hi; omega)

private theorem scan_delimited (part tail : Bytes) (h : JoseProtoSpec.dot ∉ part) :
    FirstDot (part ++ JoseProtoSpec.dot :: tail) 0 part.length := by
  refine ⟨by omega, by simp, ?_, ?_⟩
  · intro i _ before atDot
    rw [List.getElem?_append_left before] at atDot
    exact h (List.mem_of_getElem? atDot)
  · intro _
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl

private theorem scan_final (part : Bytes) (h : JoseProtoSpec.dot ∉ part) :
    FirstDot part 0 part.length :=
  ⟨Nat.zero_le _, le_rfl, fun _ _ _ eq => h (List.mem_of_getElem? eq), fun hn => (Nat.lt_irrefl _ hn).elim⟩

theorem compact_framing (base64url : Bytes → Bytes)
    (noDot : ∀ raw, JoseProtoSpec.dot ∉ base64url raw) (header payload signature : Bytes) :
    Framing (JoseProtoSpec.compact base64url header payload signature)
      (base64url header).length (JoseProtoSpec.signingInput base64url header payload).length := by
  let h := base64url header
  let p := base64url payload
  let s := base64url signature
  have spell : JoseProtoSpec.compact base64url header payload signature =
      h ++ JoseProtoSpec.dot :: (p ++ JoseProtoSpec.dot :: s) := by
    simp [JoseProtoSpec.compact, JoseProtoSpec.signingInput, h, p, s, List.append_assoc]
  rw [spell]
  refine ⟨scan_delimited _ _ (noDot header), ?_, ?_, ?_⟩
  · have step := scan_after_prefix (h ++ [JoseProtoSpec.dot]) _ _
      (scan_delimited p s (noDot payload))
    simpa [JoseProtoSpec.signingInput, h, p, s, List.append_assoc, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using step
  · simp [JoseProtoSpec.signingInput, h, p]
  · have step := scan_after_prefix (JoseProtoSpec.signingInput base64url header payload ++
      [JoseProtoSpec.dot]) s _ (scan_final s (noDot signature))
    simpa [JoseProtoSpec.signingInput, h, p, s, List.append_assoc, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using step

/-- The position returned by the translated reader selects precisely the
two base64url segments and their one internal delimiter. -/
theorem translated_signing_input (base64url : Bytes → Bytes)
    (noDot : ∀ raw, JoseProtoSpec.dot ∉ base64url raw) (header payload signature : Bytes)
    (wire : Slice U8)
    (onWire : wire.val = JoseProtoSpec.compact base64url header payload signature) :
    ∃ layout, compact.Compact.split wire = ok (.Ok layout) ∧
      wire.val.take layout.second.val = base64url header ++ [JoseProtoSpec.dot] ++ base64url payload := by
  have framing := compact_framing base64url noDot header payload signature
  rw [← onWire] at framing
  have fits : wire.val.length < 2 ^ UScalarTy.Usize.numBits := by
    have budget := Slice.length_ineq wire
    rw [← UScalar.max_USize_eq, UScalar.max] at budget
    exact Nat.lt_of_le_of_lt budget (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  let first : Usize := UScalar.ofNatCore (base64url header).length (by
    have h := framing.1.2.1
    omega)
  let second : Usize := UScalar.ofNatCore
    (JoseProtoSpec.signingInput base64url header payload).length (by
      have h := framing.2.2.1
      omega)
  have firstVal : first.val = (base64url header).length := by simp [first]
  have secondVal : second.val = (JoseProtoSpec.signingInput base64url header payload).length := by simp [second]
  refine ⟨⟨first, second⟩, (translated_split_iff _ _ _).mpr ?_, ?_⟩
  · simpa only [firstVal, secondVal] using framing
  · rw [onWire, secondVal]
    exact JoseProtoSpec.compact_signing_prefix base64url header payload signature

end JoseCodec
