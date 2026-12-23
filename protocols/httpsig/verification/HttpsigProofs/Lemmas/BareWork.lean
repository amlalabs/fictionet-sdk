module

public import HttpsigProofs.Lemmas.Numeric
public import HttpsigProofs.Lemmas.Boolean
public import HttpsigProofs.Lemmas.ByteSequence
public import HttpsigProofs.Lemmas.String
public import HttpsigProofs.Lemmas.DisplayString
import all HttpsigProofs.Lemmas.String

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- The selected Bare Item branch and the work of its primitive scanners.
    Each branch charges the outer dispatch. The token branch additionally
    charges its start test, and the Boolean branch charges its digit test. -/
inductive BareRunWork (input : Slice U8) (reader : sf.Reader) :
    core.result.Result sf.Bare sf.Error → sf.Reader → Nat → Prop where
  | number (run : sf.Reader.bare reader input = .ok (result, next))
      (peek : sf.Reader.peek reader input = .ok c)
      (numeric : charOf c = '-' ∨ StructuredFields.digits (charOf c) = true)
      (forward : reader.at.val ≤ next.at.val)
      (scan : NumberScanRun input reader next work) :
      BareRunWork input reader result next (work + 1)
  | date (run : sf.Reader.bare reader input = .ok (result, next))
      (peek : sf.Reader.peek reader input = .ok 64#u8)
      (forward : reader.at.val ≤ next.at.val)
      (scan : DateScanRun input reader next work) :
      BareRunWork input reader result next (work + 1)
  | string (run : sf.Reader.bare reader input = .ok (result, next))
      (peek : sf.Reader.peek reader input = .ok 34#u8)
      (forward : reader.at.val ≤ next.at.val)
      (scan : StringScanRun input reader next work) :
      BareRunWork input reader result next (work + 1)
  | display (run : sf.Reader.bare reader input = .ok (result, next))
      (peek : sf.Reader.peek reader input = .ok 37#u8)
      (forward : reader.at.val ≤ next.at.val)
      (scan : DisplayScanRun input reader next work) :
      BareRunWork input reader result next (work + 1)
  | bytes (run : sf.Reader.bare reader input = .ok (result, next))
      (peek : sf.Reader.peek reader input = .ok 58#u8)
      (forward : reader.at.val ≤ next.at.val)
      (scan : ByteSequenceScanRun input reader next work) :
      BareRunWork input reader result next (work + 1)
  | boolean (run : sf.Reader.boolean reader input = .ok (result, next))
      (forward : reader.at.val ≤ next.at.val)
      (peek : sf.Reader.peek reader input = .ok 63#u8) :
      BareRunWork input reader result next 2
  | tokenRejected (run : sf.Reader.bare reader input = .ok (.Err .Syntax, reader))
      (peek : sf.Reader.peek reader input = .ok c) (branch : TokenBranch c)
      (start : sf.token_start c = .ok false) :
      BareRunWork input reader (.Err .Syntax) reader 2
  | tokenAccepted
      (run : sf.Reader.bare reader input = .ok (.Ok (.Token ⟨reader.at, stop⟩), {reader with «at» := stop}))
      (peek : sf.Reader.peek reader input = .ok c) (branch : TokenBranch c)
      (start : sf.token_start c = .ok true)
      (forward : reader.at.val ≤ stop.val)
      (loop : sf.Reader.token_loop reader.at reader.used input = .ok stop)
      (count : prefixScanWork StructuredFields.tokenChar (input.val.drop reader.at.val) =
        stop.val - reader.at.val + 1) :
      BareRunWork input reader (.Ok (.Token ⟨reader.at, stop⟩)) {reader with «at» := stop}
        (prefixScanWork StructuredFields.tokenChar (input.val.drop reader.at.val) + 2)

/-- The charge is linear in the cursor advance, even for a rejected Bare Item. -/
theorem bare_scan_run_bound (trace : BareRunWork input reader result next work) :
    work ≤ 3 * (next.at.val - reader.at.val + 1) := by
  cases trace with
  | number _ _ _ _ scan => have := number_scan_run_bound scan; omega
  | date _ _ _ scan => have := date_scan_run_bound scan; omega
  | string _ _ _ scan => have := string_scan_run_bound scan; omega
  | display _ _ _ scan => have := display_scan_run_bound scan; omega
  | bytes _ _ _ scan => have := byte_sequence_scan_run_bound scan; omega
  | boolean => omega
  | tokenRejected => simp
  | tokenAccepted _ _ _ _ _ _ count => simp only at count ⊢; omega

theorem bare_scan_run_forward (trace : BareRunWork input reader result next work) :
    reader.at.val ≤ next.at.val := by
  cases trace <;> first | assumption | exact Nat.le_refl _

private theorem bare_token_has_work (input : Slice U8) (reader : sf.Reader) (c : U8)
    (peek : sf.Reader.peek reader input = .ok c) (branch : TokenBranch c) :
    ∃ result next work, sf.Reader.bare reader input = .ok (result, next) ∧
      BareRunWork input reader result next work := by
  have dispatch := token_dispatch input reader c peek branch
  have hdrop : (input.val.drop reader.at.val).head?.getD 0#u8 = c :=
    Result.ok_injective ((peek_from_drop reader input).symm.trans peek)
  have tref := token_refines reader input
  unfold ReadsWord at tref
  cases starts : StructuredFields.tokenStart (charOf c) with
  | false =>
    have hnone : StructuredFields.word StructuredFields.tokenStart StructuredFields.tokenChar
        ((input.val.drop reader.at.val).map charOf) = none := by
      cases hd : input.val.drop reader.at.val with
      | nil => rfl
      | cons b rest =>
        simp only [hd, List.head?_cons, Option.getD_some] at hdrop
        subst hdrop; simp [StructuredFields.word, starts]
    rw [hnone] at tref
    have run : sf.Reader.bare reader input = .ok (.Err .Syntax, reader) := by
      simp [dispatch, tref, bind_ok, branch_syntax, residual_syntax sf.Bare]
    exact ⟨_, _, _, run, .tokenRejected run peek branch (by rw [(word_classifiers c).2.2.1, starts])⟩
  | true =>
    have hne : c ≠ 0#u8 := by intro h; subst h; exact absurd starts (by decide)
    have hcons : ∃ rest, input.val.drop reader.at.val = c :: rest := by
      cases hd : input.val.drop reader.at.val with
      | nil => simp [hd] at hdrop; exact (hne hdrop.symm).elim
      | cons b rest => simp [hd] at hdrop; exact ⟨rest, hdrop ▸ rfl⟩
    obtain ⟨rest, hdropEq⟩ := hcons
    obtain ⟨stop, loop, stopValue, _, count, _⟩ := token_loop_work input reader
    have hword : StructuredFields.word StructuredFields.tokenStart StructuredFields.tokenChar
        ((input.val.drop reader.at.val).map charOf) =
        some (charOf c :: (StructuredFields.takeWhile StructuredFields.tokenChar (rest.map charOf)).1,
              (StructuredFields.takeWhile StructuredFields.tokenChar (rest.map charOf)).2) := by
      simp [hdropEq, StructuredFields.word, starts]
    rw [hword] at tref
    obtain ⟨stop', tokenRun, stopVal'⟩ := tref
    have htk : (StructuredFields.takeWhile StructuredFields.tokenChar
        ((input.val.drop reader.at.val).map charOf)).1.length =
        (StructuredFields.takeWhile StructuredFields.tokenChar (rest.map charOf)).1.length + 1 := by
      have hc' : StructuredFields.tokenChar (charOf c) = true := by
        simp only [StructuredFields.tokenStart, Bool.or_eq_true, beq_iff_eq] at starts
        rcases starts with ha | hstar
        · simp [StructuredFields.tokenChar, ha]
        · rw [hstar]; decide
      simp [hdropEq, StructuredFields.takeWhile, hc']
    have hstopEq : stop' = stop := UScalar.eq_imp _ _ (by rw [stopVal', stopValue, htk]; simp)
    subst hstopEq
    have run : sf.Reader.bare reader input =
        .ok (.Ok (.Token ⟨reader.at, stop'⟩), {reader with «at» := stop'}) := by
      simp [dispatch, tokenRun, bind_ok, branch_ok]
    exact ⟨_, _, _, run, .tokenAccepted run peek branch (by rw [(word_classifiers c).2.2.1, starts]) (by omega) loop count⟩

private theorem bare_has_work (input : Slice U8) (reader : sf.Reader) :
    ∃ result next work, sf.Reader.bare reader input = .ok (result, next) ∧
      BareRunWork input reader result next work := by
  cases opening : input.val.drop reader.at.val with
  | nil =>
    have peek : sf.Reader.peek reader input = .ok 0#u8 := by
      simp [peek_from_drop, opening]
    exact bare_token_has_work input reader 0#u8 peek (by decide)
  | cons c rest =>
    have peek : sf.Reader.peek reader input = .ok c := by
      simp [peek_from_drop, opening]
    rcases bare_branches c with token | numeric | rfl | rfl | rfl | rfl | rfl
    · exact bare_token_has_work input reader c peek token
    · obtain ⟨result, next, run, _, forward, _, ⟨work, scan⟩, _⟩ :=
        number_bare_refines_with_work reader input c rest opening numeric
      exact ⟨result, next, _, run, .number run peek numeric forward scan⟩
    · obtain ⟨result, next, run, _, forward, _, ⟨work, scan⟩, _⟩ :=
        string_refines_with_work reader input rest opening
      exact ⟨result, next, _, run, .string run peek (Nat.le_of_lt forward) scan⟩
    · obtain ⟨result, next, work, run, forward, scan⟩ := display_refines_with_work reader input rest opening
      exact ⟨result, next, _, run, .display run peek forward scan⟩
    · obtain ⟨result, next, run, _, forward, _, ⟨work, scan⟩, _⟩ :=
        byte_sequence_refines_with_work reader input rest opening
      exact ⟨result, next, _, run, .bytes run peek (Nat.le_of_lt forward) scan⟩
    · have marker : input.val[reader.at.val]? = some 63#u8 := by
        simpa [List.head?_eq_getElem?, List.getElem?_drop] using congrArg List.head? opening
      obtain ⟨result, next, run, _, readDigit⟩ := boolean_refines reader input marker
      have dispatch : sf.Reader.bare reader input = sf.Reader.boolean reader input :=
        bare_dispatch_boolean input reader peek
      have forward : reader.at.val ≤ next.at.val := by
        split at readDigit <;> obtain ⟨_, advance⟩ := readDigit <;> omega
      exact ⟨result, next, _, run, .boolean (dispatch ▸ run) forward peek⟩
    · obtain ⟨result, next, run, _, forward, _, ⟨work, scan⟩, _⟩ :=
        date_refines_with_work reader input rest opening
      exact ⟨result, next, _, run, .date run peek forward scan⟩

/-- Every translated Bare Item run has a bounded primitive scanner trace. -/
theorem bare_run_work (input : Slice U8) (reader next : sf.Reader)
    (_bound : reader.at.val ≤ input.val.length)
    (run : sf.Reader.bare reader input = .ok (result, next)) :
    ∃ work, BareRunWork input reader result next work ∧
      work ≤ 3 * (next.at.val - reader.at.val + 1) := by
  obtain ⟨actual, after, work, read, trace⟩ := bare_has_work input reader
  rw [run] at read
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
  exact ⟨work, trace, bare_scan_run_bound trace⟩

end HttpsigInterface
