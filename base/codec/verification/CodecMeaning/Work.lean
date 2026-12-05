module

public import CodecMeaning.Leading
public import CodecMeaning.Pull

@[expose] public section

set_option autoImplicit false

/-! Work of scanner/driver control flow, counted at the random-access slice
and callback boundary of translated Rust. A class predicate invocation is
counted, not assigned the runtime of an arbitrary supplied implementation.
The logical lists below describe slices; list-index evaluation in Lean is
not the Rust slice-index cost model.
-/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Wire

namespace CodecMeaning.Work

/-- The actual increasing-index loop of the short ASCII scanner: one probe
at each visited index, including its final absent or nonmatching octet. -/
inductive ShortScan (pc : U8 → Bool) (bytes : List U8) : Nat → Nat → Nat → Prop where
  | stop (pos : Nat)
      (stopped : (match bytes[pos]? with | none => false | some byte => pc byte) = false) :
      ShortScan pc bytes pos pos 1
  | step {pos result cost : Nat} {byte : U8} (present : bytes[pos]? = some byte)
      (accepted : pc byte = true) (tail : ShortScan pc bytes (pos + 1) result cost) :
      ShortScan pc bytes pos result (cost + 1)

theorem shortScan_bound {pc : U8 → Bool} {bytes : List U8} {pos result cost : Nat}
    (trace : ShortScan pc bytes pos result cost) : cost ≤ bytes.length - pos + 1 := by
  induction trace with
  | stop => omega
  | @step pos result cost byte present accepted tail ih =>
    obtain ⟨valid, _⟩ := List.getElem?_eq_some_iff.mp present
    omega

theorem shortScan_consumed {pc : U8 → Bool} {bytes : List U8} {pos result cost : Nat}
    (trace : ShortScan pc bytes pos result cost) : pos ≤ result ∧ cost = result - pos + 1 := by
  induction trace with
  | stop => omega
  | step present accepted tail ih => omega

theorem shortScan_exists (pc : U8 → Bool) (bytes : List U8) (pos : Nat) :
    ∃ result cost, ShortScan pc bytes pos result cost := by
  have total : ∀ remaining, ∀ start, bytes.length - start = remaining →
      ∃ result cost, ShortScan pc bytes start result cost := by
    intro remaining
    induction remaining using Nat.strongRecOn with
    | ind remaining ih =>
      intro start size
      cases present : bytes[start]? with
      | none => exact ⟨start, 1, .stop start (by simp only [present])⟩
      | some byte =>
        by_cases accepted : pc byte = true
        · obtain ⟨valid, _⟩ := List.getElem?_eq_some_iff.mp present
          obtain ⟨result, cost, tail⟩ := ih (bytes.length - (start + 1)) (by omega) (start + 1) rfl
          exact ⟨result, cost + 1, .step present accepted tail⟩
        · exact ⟨start, 1, .stop start (by simp [present, accepted])⟩
  exact total (bytes.length - pos) pos rfl

/-- Each trace node unfolds exactly one translated scalar-loop body. The
only callback premise gives the class's result, not a bound on its runtime. -/
theorem shortScan_refines {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (classResult : ∀ byte, CI.has byte = ok (pc byte)) (bytes : Slice U8)
    {pos result cost : Nat} (trace : ShortScan pc bytes.val pos result cost)
    (index : Usize) (position : index.val = pos) :
    ∃ last, ascii.leading_loop1 CI bytes index true = ok last ∧ last.val = result := by
  induction trace generalizing index with
  | stop pos stopped =>
    refine ⟨index, ?_, position⟩
    rw [leading_loop1_body CI pc classResult]
    cases present : bytes.val[index.val]? with
    | none => exact leading_loop1_stop CI bytes index
    | some byte =>
      have outside : pc byte = false := by simpa only [← position, present] using stopped
      simp only [outside, Bool.false_eq_true, ↓reduceIte]
      exact leading_loop1_stop CI bytes index
  | @step pos result cost byte present accepted tail ih =>
    obtain ⟨valid, _⟩ := List.getElem?_eq_some_iff.mp present
    have limit : bytes.val.length ≤ Usize.max := by scalar_tac
    have nextPosition : (core.num.Usize.wrapping_add index 1#usize).val = pos + 1 := by
      rw [usize_wadd_val index 1#usize (by scalar_tac)]
      simp [position]
    obtain ⟨last, translated, value⟩ := ih _ nextPosition
    refine ⟨last, ?_, value⟩
    rw [leading_loop1_body CI pc classResult]
    simpa only [position, present, accepted, ↓reduceIte] using translated

/-- The translated short scanner has at most one probe/class invocation per
input byte plus its final probe. Membership callback runtime is external. -/
theorem leading_short_work {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (classResult : ∀ byte, CI.has byte = ok (pc byte)) (bytes : Slice U8) :
    ∃ result cost, ascii.leading_short CI bytes = ok result ∧
      ShortScan pc bytes.val 0 result.val cost ∧ cost ≤ bytes.val.length + 1 := by
  obtain ⟨last, cost, trace⟩ := shortScan_exists pc bytes.val 0
  obtain ⟨result, translated, value⟩ := shortScan_refines CI pc classResult bytes trace 0#usize rfl
  refine ⟨result, cost, ?_, ?_, ?_⟩
  · rw [short_agrees CI pc classResult bytes]
    exact translated
  · simpa only [value] using trace
  · simpa only [Nat.sub_zero] using shortScan_bound trace

theorem token_short_work (bytes : Slice U8) :
    ∃ result cost, ascii.leading_short ascii.Token.Insts.Fictionet_codecAsciiClass bytes = ok result ∧
      ShortScan tokenByte bytes.val 0 result.val cost ∧ cost ≤ bytes.val.length + 1 :=
  leading_short_work _ tokenByte token_has_spec bytes

theorem leading_short_consumed_work {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (classResult : ∀ byte, CI.has byte = ok (pc byte)) (bytes : Slice U8) :
    ∃ result cost, ascii.leading_short CI bytes = ok result ∧
      ShortScan pc bytes.val 0 result.val cost ∧ cost = result.val + 1 := by
  obtain ⟨result, cost, translated, trace, _⟩ := leading_short_work CI pc classResult bytes
  refine ⟨result, cost, translated, trace, ?_⟩
  simpa only [Nat.sub_zero] using (shortScan_consumed trace).2

def ows (byte : U8) : Bool := decide (byte.val = 32 ∨ byte.val = 9)

theorem is_ows_result (value : Option U8) :
    ascii.is_ows value = ok (match value with | none => false | some byte => ows byte) := by
  cases value with
  | none => rfl
  | some byte =>
    unfold ascii.is_ows
    repeat' split
    all_goals simp_all [ows]
    all_goals simp_all only [UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits]
    all_goals norm_num at *

theorem trimLeft_refines (bytes : Slice U8) {pos result cost : Nat}
    (trace : ShortScan ows bytes.val pos result cost) (index : Usize) (position : index.val = pos) :
    ∃ last, ascii.trim_ows_loop0 bytes index = ok last ∧ last.val = result := by
  induction trace generalizing index with
  | stop pos stopped =>
    refine ⟨index, ?_, position⟩
    rw [ascii.trim_ows_loop0, byte_at_spec]
    simp only [bind_ok, is_ows_result]
    simp only [position, stopped, Bool.false_eq_true, ↓reduceIte]
  | @step pos result cost byte present accepted tail ih =>
    obtain ⟨valid, _⟩ := List.getElem?_eq_some_iff.mp present
    have limit : bytes.val.length ≤ Usize.max := by scalar_tac
    have advanced : (core.num.Usize.saturating_add index 1#usize).val = pos + 1 := by
      rw [Library.usize_sat_add_val]
      simp only [position]
      have one : (1#usize).val = 1 := rfl
      rw [one, Nat.min_eq_right (by omega)]
    obtain ⟨last, translated, value⟩ := ih _ advanced
    refine ⟨last, ?_, value⟩
    rw [ascii.trim_ows_loop0, byte_at_spec]
    simp only [bind_ok, is_ows_result]
    simpa only [position, present, accepted, bind_ok, lift, ↓reduceIte] using translated

inductive TrimRight (pc : U8 → Bool) (bytes : List U8) (start : Nat) : Nat → Nat → Nat → Prop where
  | stop (endPos : Nat)
      (stopped : (if start < endPos then
        match bytes[endPos - 1]? with | none => false | some byte => pc byte else false) = false) :
      TrimRight pc bytes start endPos endPos 1
  | step {endPos result cost : Nat} {byte : U8} (room : start < endPos)
      (present : bytes[endPos - 1]? = some byte) (accepted : pc byte = true)
      (tail : TrimRight pc bytes start (endPos - 1) result cost) :
      TrimRight pc bytes start endPos result (cost + 1)

theorem trimRight_bound {pc : U8 → Bool} {bytes : List U8} {start endPos result cost : Nat}
    (trace : TrimRight pc bytes start endPos result cost) : cost ≤ endPos - start + 1 := by
  induction trace with
  | stop => omega
  | step room present accepted tail ih => omega

theorem trimRight_exists (pc : U8 → Bool) (bytes : List U8) (start endPos : Nat) :
    ∃ result cost, TrimRight pc bytes start endPos result cost := by
  induction endPos using Nat.strongRecOn with
  | ind endPos ih =>
    by_cases room : start < endPos
    · cases present : bytes[endPos - 1]? with
      | none => exact ⟨endPos, 1, .stop endPos (by simp only [room, ↓reduceIte, present])⟩
      | some byte =>
        by_cases accepted : pc byte = true
        · obtain ⟨result, cost, tail⟩ := ih (endPos - 1) (by omega)
          exact ⟨result, cost + 1, .step room present accepted tail⟩
        · exact ⟨endPos, 1, .stop endPos (by simp [room, present, accepted])⟩
    · exact ⟨endPos, 1, .stop endPos (by simp only [room, ↓reduceIte])⟩

theorem trimRight_refines (bytes : Slice U8) (startIndex : Usize) {endPos result cost : Nat}
    (trace : TrimRight ows bytes.val startIndex.val endPos result cost)
    (index : Usize) (position : index.val = endPos) :
    ∃ last, ascii.trim_ows_loop1 bytes startIndex index = ok last ∧ last.val = result := by
  induction trace generalizing index with
  | stop endPos stopped =>
    refine ⟨index, ?_, position⟩
    rw [ascii.trim_ows_loop1]
    by_cases room : startIndex.val < endPos
    · have comparison : index > startIndex := by scalar_tac
      simp only [comparison, ↓reduceIte, lift, byte_at_spec, is_ows_result, bind_ok]
      rw [CodecInputProofs.usize_sat_sub_val]
      have one : (1#usize).val = 1 := by scalar_tac
      simp only [position, one]
      simp only [room, ↓reduceIte] at stopped
      rw [stopped]
      rfl
    · have comparison : ¬ index > startIndex := by scalar_tac
      simp only [comparison, ↓reduceIte]
  | @step endPos result cost byte room present accepted tail ih =>
    have comparison : index > startIndex := by scalar_tac
    have previous : (core.num.Usize.saturating_sub index 1#usize).val = endPos - 1 := by
      rw [CodecInputProofs.usize_sat_sub_val]
      simp [position]
    obtain ⟨last, translated, value⟩ := ih _ previous
    refine ⟨last, ?_, value⟩
    rw [ascii.trim_ows_loop1]
    simp only [comparison, ↓reduceIte, lift, byte_at_spec, is_ows_result, bind_ok]
    simpa only [previous, present, accepted, ↓reduceIte] using translated

/-- The two trim scans consume disjoint ends. Their total probes, including
the boundary probes, are at most the input length plus two. -/
theorem trim_ows_work (bytes : Slice U8) :
    ∃ (trimmed : Slice U8) (startIndex endIndex : Usize) (leftCost rightCost : Nat),
      ascii.trim_ows bytes = ok trimmed ∧
      ShortScan ows bytes.val 0 startIndex.val leftCost ∧
      TrimRight ows bytes.val startIndex.val bytes.val.length endIndex.val rightCost ∧
      leftCost + rightCost ≤ bytes.val.length + 2 := by
  obtain ⟨start, leftCost, left⟩ := shortScan_exists ows bytes.val 0
  obtain ⟨startIndex, leftResult, startValue⟩ := trimLeft_refines bytes left 0#usize rfl
  obtain ⟨finish, rightCost, right⟩ := trimRight_exists ows bytes.val startIndex.val bytes.val.length
  obtain ⟨endIndex, rightResult, endValue⟩ := trimRight_refines bytes startIndex right (Slice.len bytes) rfl
  have leftTrace : ShortScan ows bytes.val 0 startIndex.val leftCost := by simpa only [startValue] using left
  have rightTrace : TrimRight ows bytes.val startIndex.val bytes.val.length endIndex.val rightCost := by
    simpa only [endValue] using right
  have probes : leftCost + rightCost ≤ bytes.val.length + 2 := by
    have exactLeft := shortScan_consumed leftTrace
    have leftBound := shortScan_bound leftTrace
    have rightBound := trimRight_bound rightTrace
    simp only [Nat.sub_zero] at exactLeft leftBound
    omega
  simp only [ascii.trim_ows, leftResult, rightResult, bind_ok, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeUsizeSlice.get]
  split
  all_goals
    simp only [bind_ok]
    exact ⟨_, startIndex, endIndex, leftCost, rightCost, rfl, leftTrace, rightTrace, probes⟩

/-- A wide call initializes and copies 64 octets when the window exists. Six
operations per probe charge indexing, membership invocation, increments and
loop control, plus twenty outer operations. A partial window ends the
wide phase; an unavailable window hands the suffix to the scalar phase. -/
inductive WideScan (pc : U8 → Bool) (bytes : List U8) : Nat → Nat → Bool → Nat → Prop where
  | unavailable (pos : Nat) (short : bytes.length < pos + 64) : WideScan pc bytes pos pos false 10
  | shortWindow {pos count : Nat} (fits : pos + 64 ≤ bytes.length)
      (counted : cnt pc ((bytes.drop pos).take 64) = count) (incomplete : count < 64) :
      WideScan pc bytes pos (pos + count) true (6 * count + 154)
  | whole {pos result cost : Nat} {found : Bool} (fits : pos + 64 ≤ bytes.length)
      (counted : cnt pc ((bytes.drop pos).take 64) = 64)
      (tail : WideScan pc bytes (pos + 64) result found cost) :
      WideScan pc bytes pos result found (cost + 538)

theorem wideScan_bound {pc : U8 → Bool} {bytes : List U8} {pos result cost : Nat} {found : Bool}
    (trace : WideScan pc bytes pos result found cost) : cost ≤ 9 * (bytes.length - pos) + 600 := by
  induction trace with
  | unavailable => omega
  | shortWindow fits counted incomplete => omega
  | whole fits counted tail ih => omega

/-- The wide phase also has a consumed-prefix bound. A zero-length match
costs only the fixed window overhead, independent of the following input. -/
theorem wideScan_consumed {pc : U8 → Bool} {bytes : List U8} {pos result cost : Nat} {found : Bool}
    (trace : WideScan pc bytes pos result found cost) :
    pos ≤ result ∧ cost ≤ 9 * (result - pos) + 600 := by
  induction trace with
  | unavailable => omega
  | shortWindow fits counted incomplete => omega
  | whole fits counted tail ih => omega

theorem wideScan_position {pc : U8 → Bool} {bytes : List U8} {pos result cost : Nat} {found : Bool}
    (trace : WideScan pc bytes pos result found cost) (bounded : pos ≤ bytes.length) :
    result ≤ bytes.length := by
  induction trace with
  | unavailable => exact bounded
  | shortWindow fits counted incomplete => omega
  | whole fits counted tail ih => exact ih (by omega)

theorem wideScan_exists (pc : U8 → Bool) (bytes : List U8) (pos : Nat) :
    ∃ result found cost, WideScan pc bytes pos result found cost := by
  have total : ∀ remaining, ∀ start, bytes.length - start = remaining →
      ∃ result found cost, WideScan pc bytes start result found cost := by
    intro remaining
    induction remaining using Nat.strongRecOn with
    | ind remaining ih =>
      intro start size
      by_cases fits : start + 64 ≤ bytes.length
      · have countBound : cnt pc ((bytes.drop start).take 64) ≤ 64 := by
          have := cnt_le pc ((bytes.drop start).take 64)
          simp only [List.length_take, List.length_drop] at this
          omega
        by_cases full : cnt pc ((bytes.drop start).take 64) = 64
        · obtain ⟨result, found, cost, tail⟩ :=
            ih (bytes.length - (start + 64)) (by omega) (start + 64) rfl
          exact ⟨result, found, cost + 538, .whole fits full tail⟩
        · exact ⟨_, true, _, .shortWindow fits rfl (by omega)⟩
      · exact ⟨start, false, 10, .unavailable start (by omega)⟩
  exact total (bytes.length - pos) pos rfl

theorem wideScan_refines {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (classResult : ∀ byte, CI.has byte = ok (pc byte)) (bytes : Slice U8)
    {pos result cost : Nat} {found : Bool} (trace : WideScan pc bytes.val pos result found cost)
    (index : Usize) (position : index.val = pos) :
    ∃ last, ascii.leading_loop0 CI bytes index true false = ok (last, found) ∧ last.val = result := by
  induction trace generalizing index with
  | unavailable pos short =>
    have window := wide_none CI bytes index (by omega)
    refine ⟨index, ?_, position⟩
    rw [ascii.leading_loop0]
    simpa [window] using leading_loop0_stop CI bytes index false
  | @shortWindow pos count fits counted incomplete =>
    obtain ⟨taken, window, value⟩ := wide_some CI pc classResult bytes index (by omega)
    have takenValue : taken.val = count := by simpa only [position, counted] using value
    have limit : bytes.val.length ≤ Usize.max := by scalar_tac
    have advanced : (core.num.Usize.wrapping_add index taken).val = pos + count := by
      rw [usize_wadd_val index taken (by omega), position, takenValue]
    have notFull : taken ≠ ascii.WIDE := by
      intro equal
      have same := congrArg (fun scalar : Usize => scalar.val) equal
      have width : ascii.WIDE.val = 64 := by rw [wide_const]; scalar_tac
      omega
    refine ⟨core.num.Usize.wrapping_add index taken, ?_, advanced⟩
    rw [ascii.leading_loop0]
    simpa [window, lift, notFull] using leading_loop0_stop CI bytes
      (core.num.Usize.wrapping_add index taken) true
  | @whole pos result cost found fits counted tail ih =>
    obtain ⟨taken, window, value⟩ := wide_some CI pc classResult bytes index (by omega)
    have takenValue : taken.val = 64 := by simpa only [position, counted] using value
    have width : ascii.WIDE.val = 64 := by rw [wide_const]; scalar_tac
    have full : taken = ascii.WIDE := by apply UScalar.eq_of_val_eq; omega
    have limit : bytes.val.length ≤ Usize.max := by scalar_tac
    have advanced : (core.num.Usize.wrapping_add index taken).val = pos + 64 := by
      rw [usize_wadd_val index taken (by omega), position, takenValue]
    obtain ⟨last, translated, lastValue⟩ := ih _ advanced
    refine ⟨last, ?_, lastValue⟩
    rw [ascii.leading_loop0]
    simpa [window, lift, full] using translated

inductive LeadingRun (pc : U8 → Bool) (bytes : List U8) : Nat → Nat → Prop where
  | found {result wideCost : Nat} : WideScan pc bytes 0 result true wideCost →
      LeadingRun pc bytes result (wideCost + 2)
  | suffix {middle result wideCost shortCost : Nat} : WideScan pc bytes 0 middle false wideCost →
      ShortScan pc bytes middle result shortCost → LeadingRun pc bytes result (wideCost + 6 * shortCost + 2)

theorem leadingRun_bound {pc : U8 → Bool} {bytes : List U8} {result cost : Nat}
    (trace : LeadingRun pc bytes result cost) : cost ≤ 15 * bytes.length + 608 := by
  cases trace with
  | found wide => have := wideScan_bound wide; simp only [Nat.sub_zero] at this; omega
  | suffix wide short =>
    have wideBound := wideScan_bound wide
    have shortBound := shortScan_bound short
    simp only [Nat.sub_zero] at wideBound
    omega

theorem leadingRun_consumed {pc : U8 → Bool} {bytes : List U8} {result cost : Nat}
    (trace : LeadingRun pc bytes result cost) : cost ≤ 9 * result + 608 := by
  cases trace with
  | found wide =>
    have := wideScan_consumed wide
    simp only [Nat.sub_zero] at this
    omega
  | suffix wide short =>
    have wideBound := wideScan_consumed wide
    have shortBound := shortScan_consumed short
    simp only [Nat.sub_zero] at wideBound
    omega

/-- The translated wide scanner's control work, 64-octet copies and
membership callback invocations are linear in the input slice length. -/
theorem leading_work {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (classResult : ∀ byte, CI.has byte = ok (pc byte)) (bytes : Slice U8) :
    ∃ result cost, ascii.leading CI bytes = ok result ∧
      LeadingRun pc bytes.val result.val cost ∧ cost ≤ 15 * bytes.val.length + 608 := by
  obtain ⟨middle, found, wideCost, wide⟩ := wideScan_exists pc bytes.val 0
  obtain ⟨index, translated, position⟩ := wideScan_refines CI pc classResult bytes wide 0#usize rfl
  cases found with
  | true =>
    refine ⟨index, wideCost + 2, ?_, ?_, ?_⟩
    · unfold ascii.leading
      rw [translated]
      simp only [bind_ok]
      change ascii.leading_loop1 CI bytes index false = ok index
      exact leading_loop1_stop CI bytes index
    · exact .found (by simpa only [position] using wide)
    · exact leadingRun_bound (.found (by simpa only [position] using wide))
  | false =>
    obtain ⟨last, shortCost, short⟩ := shortScan_exists pc bytes.val middle
    obtain ⟨result, scalar, value⟩ := shortScan_refines CI pc classResult bytes short index position
    have run : LeadingRun pc bytes.val result.val (wideCost + 6 * shortCost + 2) :=
      .suffix wide (by simpa only [value] using short)
    refine ⟨result, _, ?_, run, leadingRun_bound run⟩
    unfold ascii.leading
    rw [translated]
    simp only [bind_ok]
    change ascii.leading_loop1 CI bytes index true = ok result
    exact scalar

theorem token_leading_work (bytes : Slice U8) :
    ∃ result cost, ascii.leading ascii.Token.Insts.Fictionet_codecAsciiClass bytes = ok result ∧
      LeadingRun tokenByte bytes.val result.val cost ∧ cost ≤ 15 * bytes.val.length + 608 :=
  leading_work _ tokenByte token_has_spec bytes

/-- This stronger form composes with `pull`: refusing to consume a prefix
does not rescan the rest of the exposed run. The fixed overhead comes from
the existing 64-octet lookahead window, not an input-admission cap. -/
theorem leading_consumed_work {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (classResult : ∀ byte, CI.has byte = ok (pc byte)) (bytes : Slice U8) :
    ∃ result cost, ascii.leading CI bytes = ok result ∧
      LeadingRun pc bytes.val result.val cost ∧ cost ≤ 9 * result.val + 608 := by
  obtain ⟨result, cost, translated, trace, _⟩ := leading_work CI pc classResult bytes
  exact ⟨result, cost, translated, trace, leadingRun_consumed trace⟩

theorem token_leading_consumed_work (bytes : Slice U8) :
    ∃ result cost, ascii.leading ascii.Token.Insts.Fictionet_codecAsciiClass bytes = ok result ∧
      LeadingRun tokenByte bytes.val result.val cost ∧ cost ≤ 9 * result.val + 608 :=
  leading_consumed_work _ tokenByte token_has_spec bytes

theorem before_leading_consumed_work (delimiter : U8) (bytes : Slice U8) :
    ∃ result cost, ascii.leading (parse.Before.Insts.Fictionet_codecAsciiClass delimiter) bytes = ok result ∧
      LeadingRun (fun byte => byte != delimiter) bytes.val result.val cost ∧ cost ≤ 9 * result.val + 608 :=
  leading_consumed_work _ (fun byte => byte != delimiter) (fun _ => rfl) bytes

#print axioms token_short_work
#print axioms token_leading_work
#print axioms token_leading_consumed_work
#print axioms before_leading_consumed_work
#print axioms trim_ows_work

end CodecMeaning.Work
