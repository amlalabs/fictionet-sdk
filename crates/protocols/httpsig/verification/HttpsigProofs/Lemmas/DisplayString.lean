module

public import HttpsigProofs.Lemmas.Framing
public import HttpsigProofs.Lemmas.Lexical
public import FictionetProtoHttpsig.Groups.sf_digit
public import FictionetProtoHttpsig.Groups.sf_payload_Reader_display_loop
public import FictionetProtoHttpsig.Groups.sf_payload_display_byte
public import FictionetProtoHttpsig.Groups.sf_payload_hex_value
import all FictionetProtoHttpsig.Groups.sf_payload_Reader_display_loop
import all FictionetProtoHttpsig.Groups.sf_payload_Utf8
import all FictionetProtoHttpsig.Groups.sf_payload_Utf8_advance
import all FictionetProtoHttpsig.Groups.sf_payload_Utf8_leading
import all FictionetProtoHttpsig.Groups.sf_payload_Utf8_new
import all FictionetProtoHttpsig.Groups.sf_payload_Utf8_set_leading
import all FictionetProtoHttpsig.Groups.sf_payload_display_byte
import all FictionetProtoHttpsig.Groups.sf_payload_hex_value

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem advance_octet (input : Slice U8) (pos : Usize) (c : U8) (more : List U8)
    (suffix : input.val.drop pos.val = c :: more) :
    ∃ next : Usize, (pos + 1#usize) = Aeneas.Std.Result.ok next ∧ next.val = pos.val + 1 ∧
      input.val.drop next.val = more ∧ next.val ≤ input.val.length := by
  have inside : pos.val < input.val.length := by
    by_contra! past
    simp [List.drop_eq_nil_of_le past] at suffix
  have cap := Slice.length_ineq input
  obtain ⟨next, step, position⟩ := returns
    (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  have nextVal : next.val = pos.val + 1 := position
  refine ⟨next, step, nextVal, ?_, by omega⟩
  rw [nextVal]
  exact (List.cons.inj ((List.drop_eq_getElem_cons inside).symm.trans suffix)).2

private theorem branch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) =
      .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

private theorem branch_syntax {α : Type} :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err sf.Error.Syntax) =
      .ok (.Break (.Err sf.Error.Syntax)) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := α) sf.Error.Syntax)
  exact run

private theorem residual_syntax (α : Type) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame sf.Error) (.Err .Syntax) = .ok (.Err .Syntax) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      α (core.convert.FromSame sf.Error) .Syntax .Syntax rfl)
  exact run

def displayOctet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt

private theorem octet_val (c : U8) :
    displayOctet ⟨c.val, by scalar_tac⟩ = c := by
  apply UScalar.eq_imp
  simp [displayOctet]

private theorem display_classifiers (c : U8) :
    (charOf c = '"' ↔ c = 34#u8) ∧
    (charOf c = '%' ↔ c = 37#u8) ∧
    sf.printable c = .ok (StructuredFields.visible (charOf c)) := by
  have checked : ∀ i : Fin 256,
      (charOf (displayOctet i) = '"' ↔ displayOctet i = 34#u8) ∧
      (charOf (displayOctet i) = '%' ↔ displayOctet i = 37#u8) := by decide +kernel
  have h := checked ⟨c.val, by scalar_tac⟩
  rw [octet_val] at h
  exact ⟨h.1, h.2, printable_visible c⟩

private theorem hex_refines (c : U8) :
    match StructuredFields.hex (charOf c) with
    | none => sf.payload.hex_value c = .ok (.Err .Syntax)
    | some n => ∃ v, sf.payload.hex_value c = .ok (.Ok v) ∧ v.val = n ∧ n < 16 := by
  have predicates : ∀ i : Fin 256,
      (StructuredFields.digits (charOf (displayOctet i)) =
        ((displayOctet i >= 48#u8) && (displayOctet i <= 57#u8))) ∧
      (('a' ≤ charOf (displayOctet i) && charOf (displayOctet i) ≤ 'f') =
        ((displayOctet i >= 97#u8) && (displayOctet i <= 102#u8))) ∧
      (charOf (displayOctet i)).toNat = (displayOctet i).val := by decide +kernel
  have classification := predicates ⟨c.val, by scalar_tac⟩
  rw [octet_val] at classification
  obtain ⟨digit, lower, value⟩ := classification
  by_cases dec : ((c >= 48#u8) && (c <= 57#u8)) = true
  · obtain ⟨v, step, val⟩ := returns (U8.sub_spec (x := c) (y := 48#u8) (by scalar_tac))
    simp only [StructuredFields.hex, digit, value, sf.payload.hex_value, digit_eq, bind_ok,
      dec, ite_true]
    change ∃ w : U8, _ ∧ w.val = c.val - 48 ∧ c.val - 48 < 16
    refine ⟨v, by simp [step, bind_ok], val.1, ?_⟩
    scalar_tac
  · by_cases lo : ((c >= 97#u8) && (c <= 102#u8)) = true
    · obtain ⟨v, step, val⟩ := returns (U8.sub_spec (x := c) (y := 97#u8) (by scalar_tac))
      obtain ⟨w, add, total⟩ := returns (U8.add_spec (x := v) (y := 10#u8) (by scalar_tac))
      simp only [StructuredFields.hex, digit, lower, value, sf.payload.hex_value, digit_eq,
        bind_ok, dec, lo, ite_true, Bool.false_eq_true, ite_false]
      change ∃ w : U8, _ ∧ w.val = 10 + c.val - 97 ∧ 10 + c.val - 97 < 16
      refine ⟨w, by simp [step, add, bind_ok], ?_, ?_⟩ <;> scalar_tac
    · simp only [StructuredFields.hex, digit, lower, sf.payload.hex_value, digit_eq,
        bind_ok, dec, lo, Bool.false_eq_true, ite_false]

private def byteResult (bytes : List Char) : Option (Nat × List Char) :=
  match bytes with
  | '%' :: high :: low :: tail => do
    let x ← StructuredFields.hex high
    let y ← StructuredFields.hex low
    some (16 * x + y, tail)
  | '%' :: _ => none
  | '"' :: _ => none
  | c :: tail => if StructuredFields.visible c then some (c.toNat, tail) else none
  | [] => none

private def DisplayByteResult (input : Slice U8) (pos next : Usize)
    (result : core.result.Result U8 sf.Error) (expected : Option (Nat × List Char)) : Prop :=
  match expected with
  | none => result = .Err .Syntax
  | some (value, tail) =>
    ∃ c, result = .Ok c ∧ c.val = value ∧ pos.val < next.val ∧
      (input.val.drop next.val).map charOf = tail

private theorem display_byte_refines (input : Slice U8) (pos : Usize) (remaining : List U8)
    (suffix : input.val.drop pos.val = remaining) (inside : pos.val ≤ input.val.length) :
    ∃ result next, sf.payload.display_byte input pos = .ok (result, next) ∧
      pos.val ≤ next.val ∧ next.val ≤ input.val.length ∧
      DisplayByteResult input pos next result (byteResult (remaining.map charOf)) := by
  have peek := byte_from_drop input pos
  rw [suffix] at peek
  cases remaining with
  | nil =>
    refine ⟨.Err .Syntax, pos, ?_, Nat.le_refl _, inside, rfl⟩
    simp [sf.payload.display_byte, peek, bind_ok, printable_eq]
  | cons c rest =>
    have props := display_classifiers c
    by_cases quote : c = 34#u8
    · subst c
      refine ⟨.Err .Syntax, pos, ?_, Nat.le_refl _, inside, rfl⟩
      simp [sf.payload.display_byte, peek, bind_ok, printable_eq]
    have charQuote : charOf c ≠ '"' := fun h => quote (props.1.mp h)
    by_cases pct : c = 37#u8
    · subst c
      obtain ⟨next, inc, nextVal, dropNext, nextBound⟩ := advance_octet input pos 37#u8 rest suffix
      have nextPeek := byte_from_drop input next
      rw [dropNext] at nextPeek
      cases rest with
      | nil =>
        refine ⟨.Err .Syntax, next, ?_, by omega, nextBound, rfl⟩
        simp [sf.payload.display_byte, peek, nextPeek, inc, bind_ok, printable_eq,
          sf.payload.hex_value, digit_eq, branch_syntax, residual_syntax]
      | cons hi more =>
        have highSpec := hex_refines hi
        cases high : StructuredFields.hex (charOf hi) with
        | none =>
          rw [high] at highSpec
          refine ⟨.Err .Syntax, next, ?_, by omega, nextBound, ?_⟩
          · simp [sf.payload.display_byte, peek, nextPeek, inc, bind_ok, printable_eq,
              highSpec, branch_syntax, residual_syntax]
          · cases more <;> simp [show charOf 37#u8 = '%' from rfl, byteResult, high, DisplayByteResult]
        | some x =>
          rw [high] at highSpec
          obtain ⟨highByte, getHigh, highVal, highBound⟩ := highSpec
          obtain ⟨after, incAgain, afterVal, dropAfter, afterBound⟩ :=
            advance_octet input next hi more dropNext
          have afterPeek := byte_from_drop input after
          rw [dropAfter] at afterPeek
          cases more with
          | nil =>
            have zeroHex : sf.payload.hex_value 0#u8 = .ok (.Err .Syntax) := by simp [sf.payload.hex_value, digit_eq, bind_ok]
            refine ⟨.Err .Syntax, after, ?_, by omega, afterBound, rfl⟩
            simp [sf.payload.display_byte, peek, nextPeek, afterPeek, inc, incAgain, bind_ok,
              printable_eq, getHigh, branch_ok, zeroHex, branch_syntax,
              residual_syntax]
          | cons lo tail =>
            have lowSpec := hex_refines lo
            cases low : StructuredFields.hex (charOf lo) with
            | none =>
              rw [low] at lowSpec
              refine ⟨.Err .Syntax, after, ?_, by omega, afterBound, ?_⟩
              · simp [sf.payload.display_byte, peek, nextPeek, afterPeek, inc, incAgain, bind_ok,
                  printable_eq, getHigh, branch_ok, lowSpec, branch_syntax, residual_syntax]
              · simp [show charOf 37#u8 = '%' from rfl, byteResult, high, low, DisplayByteResult]
            | some y =>
              rw [low] at lowSpec
              obtain ⟨lowByte, getLow, lowVal, lowBound⟩ := lowSpec
              obtain ⟨stop, lastInc, stopVal, dropStop, stopBound⟩ :=
                advance_octet input after lo tail dropAfter
              obtain ⟨upper, mul, upperVal⟩ := returns
                (U8.mul_spec (x := highByte) (y := 16#u8) (by scalar_tac))
              obtain ⟨combined, add, combinedVal⟩ := returns
                (U8.add_spec (x := upper) (y := lowByte) (by scalar_tac))
              refine ⟨.Ok combined, stop, ?_, by omega, stopBound, ?_⟩
              · simp [sf.payload.display_byte, peek, nextPeek, afterPeek, inc, incAgain, lastInc,
                  bind_ok, printable_eq, getHigh, getLow, branch_ok, mul, add]
              · simp [show charOf 37#u8 = '%' from rfl, byteResult, high, low, DisplayByteResult]
                exact ⟨by scalar_tac, by omega, by simpa using congrArg (List.map charOf) dropStop⟩
    · have charPct : charOf c ≠ '%' := fun h => pct (props.2.1.mp h)
      have pctVal : c.val ≠ 37 := by
        intro h
        apply pct
        apply UScalar.eq_imp
        exact h
      have eval : ∀ ch : Char, ch ≠ '%' → ch ≠ '"' → ∀ tail,
          byteResult (ch :: tail) = if StructuredFields.visible ch then some (ch.toNat, tail) else none := by
        intro ch hpct hquote tail
        rw [byteResult.eq_4]
        · intros; simp_all
        · intros; simp_all
        · exact hquote
      cases visible : StructuredFields.visible (charOf c) with
      | false =>
        refine ⟨.Err .Syntax, pos, ?_, Nat.le_refl _, inside, ?_⟩
        · simp [sf.payload.display_byte, peek, bind_ok, props.2.2, visible]
        · simp [eval _ charPct charQuote, visible, DisplayByteResult]
      | true =>
        obtain ⟨next, inc, nextVal, dropNext, nextBound⟩ := advance_octet input pos c rest suffix
        have charVal : (charOf c).toNat = c.val := by
          have checked : ∀ i : Fin 256, (charOf (displayOctet i)).toNat = (displayOctet i).val := by decide +kernel
          simpa only [octet_val] using checked ⟨c.val, by scalar_tac⟩
        refine ⟨.Ok c, next, ?_, by omega, nextBound, ?_⟩
        · simp [sf.payload.display_byte, peek, bind_ok, props.2.2, visible, quote, pctVal, inc]
        · simp [eval _ charPct charQuote, visible, DisplayByteResult, charVal]
          exact ⟨by omega, by simpa using congrArg (List.map charOf) dropNext⟩

private theorem parse_display_step (encoded : List Char) (quote : encoded.head? ≠ some '"') :
    StructuredFields.parseDisplay encoded = (do
      let (value, tail) ← byteResult encoded
      let (body, suffix) ← StructuredFields.parseDisplay tail
      some (UInt8.ofNat value :: body, suffix)) := by
  cases encoded with
  | nil => rfl
  | cons c rest =>
    have notQuote : c ≠ '"' := by simpa using quote
    by_cases pct : c = '%'
    · subst c
      cases rest with
      | nil => rfl
      | cons hi rest =>
        cases rest with
        | nil => rfl
        | cons lo tail =>
          rw [StructuredFields.parseDisplay.eq_2, byteResult.eq_1]
          cases StructuredFields.hex hi <;> cases StructuredFields.hex lo <;> rfl
    · rw [StructuredFields.parseDisplay.eq_4, byteResult.eq_4]
      · cases StructuredFields.visible c <;> rfl
      · intros; simp_all
      · intros; simp_all
      · exact notQuote
      · exact notQuote
      · intros; simp_all
      · intros; simp_all

theorem utf8_new_eq : sf.payload.Utf8.new = .ok ⟨0#u8, 128#u8, 191#u8⟩ := by rfl

theorem utf8_finish_eq (state : sf.payload.Utf8) :
    sf.payload.Utf8.finish state = if state.remaining = 0#u8 then .ok (.Ok ()) else .ok (.Err .Syntax) := by
  unfold sf.payload.Utf8.finish
  split <;> rfl

def utf8LeadState (c : U8) : sf.payload.Utf8 :=
  match c with
  | 224#uscalar => ⟨2#u8, 160#u8, 191#u8⟩
  | 237#uscalar => ⟨2#u8, 128#u8, 159#u8⟩
  | 240#uscalar => ⟨3#u8, 144#u8, 191#u8⟩
  | 244#uscalar => ⟨3#u8, 128#u8, 143#u8⟩
  | _ =>
    let n := 1 + (decide (c ≥ 224#u8)).toNat + (decide (c ≥ 240#u8)).toNat
    ⟨displayOctet ⟨n, by
      have h₁ := Bool.toNat_le (decide (c ≥ 224#u8))
      have h₂ := Bool.toNat_le (decide (c ≥ 240#u8))
      omega⟩, 128#u8, 191#u8⟩

theorem utf8_set_leading_eq (s : sf.payload.Utf8) (c : U8) :
    s.set_leading c = .ok (utf8LeadState c) := by
  unfold sf.payload.Utf8.set_leading utf8LeadState
  split <;> rename_i he
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [lift, bind_ok]
    obtain ⟨initial, inc, value⟩ := returns
      (U8.add_spec (x := 1#u8) (y := UScalar.cast_fromBool .U8 (c >= 224#u8)) (by scalar_tac))
    obtain ⟨total, add, totalVal⟩ := returns
      (U8.add_spec (x := initial) (y := UScalar.cast_fromBool .U8 (c >= 240#u8)) (by scalar_tac))
    rw [inc, bind_ok, add, bind_ok]
    congr 2
    apply UScalar.eq_imp
    simp [displayOctet, totalVal, value]

theorem utf8_advance_idle_eq (state : sf.payload.Utf8) (h : state.remaining = 0#u8) (c : U8) :
    sf.payload.Utf8.advance state c =
      if c < 128#u8 then .ok (.Ok (), state)
      else if (c < 194#u8 || c > 244#u8) = true then .ok (.Err .Syntax, state)
      else .ok (.Ok (), utf8LeadState c) := by
  rw [sf.payload.Utf8.advance, ite_eq_left h]
  unfold sf.payload.Utf8.leading
  split
  · rfl
  · split
    · rfl
    · rw [utf8_set_leading_eq, bind_ok]

theorem utf8_advance_cont_ok (state : sf.payload.Utf8) (c smaller : U8)
    (h : state.remaining ≠ 0#u8) (hb : state.first.val ≤ c.val ∧ c.val ≤ state.last.val)
    (hsub : (state.remaining - 1#u8) = Result.ok smaller) :
    sf.payload.Utf8.advance state c = .ok (.Ok (), ⟨smaller, 128#u8, 191#u8⟩) := by
  simp [sf.payload.Utf8.advance, h, hb, hsub, bind_ok]

theorem utf8_advance_cont_err (state : sf.payload.Utf8) (c : U8)
    (h : state.remaining ≠ 0#u8) (hb : c.val < state.first.val ∨ state.last.val < c.val) :
    sf.payload.Utf8.advance state c = .ok (.Err .Syntax, state) := by
  simp [sf.payload.Utf8.advance, h, hb]

private theorem leading_total (state : sf.payload.Utf8) (c : U8) :
    ∃ next, sf.payload.Utf8.set_leading state c = .ok next :=
  ⟨utf8LeadState c, utf8_set_leading_eq state c⟩

private theorem utf8_advance_total (state : sf.payload.Utf8) (c : U8) :
    (∃ next, sf.payload.Utf8.advance state c = .ok (.Ok (), next)) ∨
      sf.payload.Utf8.advance state c = .ok (.Err .Syntax, state) := by
  by_cases empty : state.remaining = 0#u8
  · rw [utf8_advance_idle_eq state empty c]
    split
    · exact .inl ⟨state, rfl⟩
    · split
      · exact .inr rfl
      · exact .inl ⟨utf8LeadState c, rfl⟩
  · by_cases bad : state.first.val ≤ c.val ∧ c.val ≤ state.last.val
    · obtain ⟨left, step, _⟩ := returns
        (U8.sub_spec (x := state.remaining) (y := 1#u8) (by scalar_tac))
      exact .inl ⟨⟨left, 128#u8, 191#u8⟩, utf8_advance_cont_ok state c left empty bad step⟩
    · exact .inr (utf8_advance_cont_err state c empty (by omega))

/-- The translated streaming UTF-8 validator's acceptance on an octet sequence. -/
def DisplayUtf8Valid (state : sf.payload.Utf8) : List UInt8 → Prop
  | [] => sf.payload.Utf8.finish state = .ok (.Ok ())
  | c :: rest => ∃ next,
      sf.payload.Utf8.advance state (displayOctet ⟨c.toNat, c.toNat_lt⟩) = .ok (.Ok (), next) ∧
      DisplayUtf8Valid next rest

private theorem octet_roundTrip (c : U8) :
    displayOctet ⟨(UInt8.ofNat c.val).toNat, (UInt8.ofNat c.val).toNat_lt⟩ = c := by
  apply UScalar.eq_imp
  simp [displayOctet, Nat.mod_eq_of_lt (show c.val < 256 by scalar_tac)]

private def DisplayResult (input : Slice U8) (start stop : Usize) (state : sf.payload.Utf8)
    (parsed : Option (List UInt8 × List Char)) (result : core.result.Result sf.Span sf.Error) :
    Prop :=
  match parsed with
  | none => result = .Err .Syntax
  | some (value, tail) =>
    (DisplayUtf8Valid state value → ∃ finish : Usize,
      result = .Ok ⟨start, finish⟩ ∧ start.val ≤ finish.val ∧
      finish.val + 1 = stop.val ∧ stop.val ≤ input.val.length ∧
      (input.val.drop stop.val).map charOf = tail) ∧
    (¬ DisplayUtf8Valid state value → result = .Err .Syntax)

/-- The translated Display String body continues when decoding produces a
    byte and the UTF-8 validator accepts the corresponding transition. -/
def displayScanStep (input : Slice U8) (pos : Usize) (state : sf.payload.Utf8) :
    Result (Option (Usize × sf.payload.Utf8)) := do
  let c ← sf.byte input pos
  if c.val = 34 then .ok none
  else
    let (read, next) ← sf.payload.display_byte input pos
    match read with
    | .Err _ => .ok none
    | .Ok byte =>
      let (check, state') ← sf.payload.Utf8.advance state byte
      match check with
      | .Err _ => .ok none
      | .Ok () => .ok (some (next, state'))

private theorem display_loop_refines (input : Slice U8) (used start pos : Usize)
    (state : sf.payload.Utf8) (fuel : Nat) (length : input.val.length - pos.val ≤ fuel)
    (forward : start.val ≤ pos.val) (inside : pos.val ≤ input.val.length) :
    ∃ result stop, sf.payload.Reader.display_loop pos used input start state = .ok (result, stop) ∧
      pos.val ≤ stop.val ∧ stop.val ≤ input.val.length ∧
      DisplayResult input start stop state
        (StructuredFields.parseDisplay ((input.val.drop pos.val).map charOf)) result ∧
      ∃ work, ScanWork (displayScanStep input) stop pos state work := by
  induction fuel using Nat.strongRecOn generalizing pos state with
  | ind fuel ih =>
    let remaining := input.val.drop pos.val
    have peek := byte_from_drop input pos
    change sf.byte input pos = .ok (remaining.head?.getD 0#u8) at peek
    change ∃ result stop, _ ∧
      pos.val ≤ stop.val ∧ stop.val ≤ input.val.length ∧
      DisplayResult input start stop state (StructuredFields.parseDisplay (remaining.map charOf)) result ∧ _
    by_cases closing : remaining.head? = some 34#u8
    · cases h : remaining with
      | nil => simp [h] at closing
      | cons c rest =>
        have eq : c = 34#u8 := by simpa [h] using closing
        subst c
        rw [h] at peek
        have quoteParse : StructuredFields.parseDisplay ((34#u8 :: rest).map charOf) =
            some ([], rest.map charOf) := rfl
        change input.val.drop pos.val = 34#u8 :: rest at h
        rw [quoteParse]
        by_cases done : state.remaining = 0#u8
        · obtain ⟨next, inc, value, suffix, bound⟩ := advance_octet input pos 34#u8 rest h
          refine ⟨.Ok ⟨start, pos⟩, next, ?_, by omega, bound, ?_, 1, .done ?_ (by omega)⟩
          · rw [sf.payload.Reader.display_loop]
            simp [peek_eq, peek, bind_ok, utf8_finish_eq, done, branch_ok, inc]
          · refine ⟨fun _ => ⟨pos, rfl, forward, value.symm, bound, ?_⟩, ?_⟩
            · rw [suffix]
            · simp [DisplayUtf8Valid, utf8_finish_eq, done]
          · simp [displayScanStep, peek, bind_ok]
        · refine ⟨.Err .Syntax, pos, ?_, Nat.le_refl _, inside, ?_, 1, .done ?_ (Nat.le_refl _)⟩
          · rw [sf.payload.Reader.display_loop]
            simp [peek_eq, peek, bind_ok, utf8_finish_eq, done, branch_syntax,
              residual_syntax]
          · refine ⟨?_, fun _ => rfl⟩
            simp [DisplayUtf8Valid, utf8_finish_eq, done]
          · simp [displayScanStep, peek, bind_ok]
    · have notQuote : (remaining.head?.getD 0#u8).val ≠ 34 := by
        cases h : remaining with
        | nil => decide
        | cons c rest =>
          intro eq
          apply closing
          simp only [h, List.head?_cons, Option.some.injEq]
          apply UScalar.eq_imp
          exact eq
      have noQuote : (remaining.map charOf).head? ≠ some '"' := by
        cases h : remaining with
        | nil => simp
        | cons c rest =>
          intro eq
          apply closing
          simp only [h, List.head?_cons, Option.some.injEq]
          exact (display_classifiers c).1.mp (by simpa [h] using eq)
      rw [parse_display_step _ noQuote]
      obtain ⟨byte, next, read, advances, nextBound, checked⟩ :=
        display_byte_refines input pos remaining rfl inside
      cases step : byteResult (remaining.map charOf) with
      | none =>
        rw [step] at checked
        change byte = .Err .Syntax at checked
        subst byte
        refine ⟨.Err .Syntax, next, ?_, advances, nextBound, rfl, 1, .done ?_ advances⟩
        · rw [sf.payload.Reader.display_loop]
          simp [peek_eq, peek, notQuote, bind_ok, read, branch_syntax, residual_syntax]
        · simp [displayScanStep, peek, bind_ok, read]
      | some pair =>
        obtain ⟨value, tail⟩ := pair
        rw [step] at checked
        obtain ⟨c, rfl, rfl, moved, suffix⟩ := checked
        have shorter : input.val.length - next.val < fuel := by
          have inside : pos.val < input.val.length := by
            by_contra! past
            rw [show remaining = [] from List.drop_eq_nil_of_le past] at step
            contradiction
          omega
        rcases utf8_advance_total state c with ⟨state', advance⟩ | reject
        · obtain ⟨result, stop, run, progresses, stopBound, refined, work, trace⟩ :=
            ih (input.val.length - next.val) shorter next state' (Nat.le_refl _) (by omega) nextBound
          refine ⟨result, stop, ?_, by omega, stopBound, ?_, work + 1, .more ?_ moved trace⟩
          · rw [sf.payload.Reader.display_loop]
            simp [peek_eq, peek, notQuote, bind_ok, read, advance, branch_ok, run]
          · rw [suffix] at refined
            cases parsed : StructuredFields.parseDisplay tail with
            | none => simpa [parsed, DisplayResult] using refined
            | some body =>
              obtain ⟨value, suffixTail⟩ := body
              have same : DisplayUtf8Valid state (UInt8.ofNat c.val :: value) ↔
                  DisplayUtf8Valid state' value := by
                simp only [DisplayUtf8Valid, octet_roundTrip, advance, ok.injEq, Prod.mk.injEq,
                  true_and, exists_eq_left']
              simpa [parsed, DisplayResult, same] using refined
          · simp [displayScanStep, peek, bind_ok, notQuote, read, advance]
        · refine ⟨.Err .Syntax, next, ?_, advances, nextBound, ?_, 1, .done ?_ advances⟩
          · rw [sf.payload.Reader.display_loop]
            simp [peek_eq, peek, notQuote, bind_ok, read, reject, branch_ok, branch_syntax,
              residual_syntax]
          · cases parsed : StructuredFields.parseDisplay tail with
            | none => simp [parsed, DisplayResult]
            | some body =>
              obtain ⟨value, suffixTail⟩ := body
              have invalid : ¬ DisplayUtf8Valid state (UInt8.ofNat c.val :: value) := by
                simp only [DisplayUtf8Valid, octet_roundTrip, reject]
                simp
              simp [parsed, DisplayResult, invalid]
          · simp [displayScanStep, peek, bind_ok, read, reject]

/-- Display String body loop visits are bounded by the cursor advance plus
    one, including percent-decoding and UTF-8 validation failures. -/
theorem display_loop_work (input : Slice U8) (used start pos : Usize) (state : sf.payload.Utf8)
    (forward : start.val ≤ pos.val) (inside : pos.val ≤ input.val.length) :
    ∃ result stop work, sf.payload.Reader.display_loop pos used input start state = .ok (result, stop) ∧
      stop.val ≤ input.val.length ∧ ScanWork (displayScanStep input) stop pos state work ∧
      work ≤ stop.val - pos.val + 1 := by
  obtain ⟨result, stop, run, _, bound, _, work, trace⟩ :=
    display_loop_refines input used start pos state _ (Nat.le_refl _) forward inside
  exact ⟨result, stop, work, run, bound, trace, (scan_work_bound trace).2⟩

private theorem take_octet (reader : sf.Reader) (input : Slice U8) (c : U8) (rest : List U8)
    (suffix : input.val.drop reader.at.val = c :: rest) :
    ∃ next, sf.Reader.take reader input c = .ok (.Ok (), { reader with «at» := next }) ∧
      next.val = reader.at.val + 1 ∧ input.val.drop next.val = rest := by
  have tref := take_refines reader input c
  rw [suffix] at tref; simp only [ite_true] at tref
  obtain ⟨next, run, nval, _, dropped⟩ := tref
  exact ⟨next, run, nval, dropped⟩

private theorem bare_display (reader : sf.Reader) (input : Slice U8)
    (opening : sf.byte input reader.at = .ok 37#u8) :
    sf.Reader.bare reader input = (do
      let (r, next) ← sf.payload.Reader.display reader input
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue span => .ok (.Ok (.Display span), next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          sf.Bare (core.convert.FromSame sf.Error) residual
        .ok (err, next)) :=
  bare_dispatch_display input reader (by rw [peek_eq]; exact opening)

/-- Display String either rejects the required opening quote or scans a body
    with the translated initial UTF-8 state. -/
inductive DisplayScanRun (input : Slice U8) (reader : sf.Reader) : sf.Reader → Nat → Prop where
  | missingQuote
      (percent : sf.Reader.take reader input 37#u8 = .ok (.Ok (), next))
      (quote : sf.Reader.take next input 34#u8 = .ok (.Err .Syntax, next)) :
      DisplayScanRun input reader next 0
  | body
      (percent : sf.Reader.take reader input 37#u8 = .ok (.Ok (), {reader with «at» := quote}))
      (opening : sf.Reader.take {reader with «at» := quote} input 34#u8 =
        .ok (.Ok (), {reader with «at» := start}))
      (advance : start.val = reader.at.val + 2)
      (loop : sf.payload.Reader.display_loop start reader.used input start ⟨0#u8, 128#u8, 191#u8⟩ =
        .ok (result, next.at))
      (trace : ScanWork (displayScanStep input) next.at start ⟨0#u8, 128#u8, 191#u8⟩ work) :
      DisplayScanRun input reader next work

theorem display_scan_run_bound (trace : DisplayScanRun input reader next work) :
    work ≤ next.at.val - reader.at.val + 1 := by
  cases trace with
  | missingQuote => omega
  | body _ _ advance _ trace =>
    obtain ⟨_, bound⟩ := scan_work_bound trace
    omega

private theorem display_body_with_work (reader : sf.Reader) (input : Slice U8) (body : List U8)
    (opening : input.val.drop reader.at.val = 37#u8 :: 34#u8 :: body) :
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧ next.used = reader.used ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      (∃ work, DisplayScanRun input reader next work) ∧
      match StructuredFields.parseDisplay (body.map charOf) with
      | none => result = .Err .Syntax
      | some (value, tail) =>
        (DisplayUtf8Valid ⟨0#u8, 128#u8, 191#u8⟩ value →
          ∃ start finish : Usize, result = .Ok (.Display ⟨start, finish⟩) ∧
            start.val = reader.at.val + 2 ∧ start.val ≤ finish.val ∧ finish.val + 1 = next.at.val ∧
            next.at.val ≤ input.val.length ∧ (input.val.drop next.at.val).map charOf = tail) ∧
        (¬ DisplayUtf8Valid ⟨0#u8, 128#u8, 191#u8⟩ value → result = .Err .Syntax) := by
  obtain ⟨quote, takePct, quoteVal, dropped⟩ := take_octet reader input 37#u8 _ opening
  obtain ⟨start, takeQuote, startVal, rest⟩ :=
    take_octet { reader with «at» := quote } input 34#u8 body dropped
  change start.val = quote.val + 1 at startVal
  have peek := byte_from_drop input reader.at
  simp only [opening, List.head?_cons, Option.getD_some] at peek
  have startBound : start.val ≤ input.val.length := by
    obtain ⟨w, _, val, _, bound⟩ := advance_octet input quote 34#u8 body dropped
    omega
  obtain ⟨result, stop, run, moves, stopBound, checked, work, trace⟩ :=
    display_loop_refines input reader.used start start ⟨0#u8, 128#u8, 191#u8⟩
      (input.val.length - start.val) (Nat.le_refl _) (Nat.le_refl _) startBound
  rw [rest] at checked
  have read : sf.payload.Reader.display reader input =
      .ok (result, { reader with «at» := stop }) := by
    simp [sf.payload.Reader.display, takePct, takeQuote, branch_ok, bind_ok, sf.payload.Utf8.new, run]
  have rejected (h : result = .Err .Syntax) :
      sf.Reader.bare reader input = .ok (.Err .Syntax, { reader with «at» := stop }) := by
    simp [bare_display reader input peek, read, bind_ok, h, branch_syntax, residual_syntax]
  have scan : DisplayScanRun input reader { reader with «at» := stop } work :=
    .body takePct takeQuote (by omega) run trace
  cases parsed : StructuredFields.parseDisplay (body.map charOf) with
  | none =>
    rw [parsed] at checked
    exact ⟨.Err .Syntax, _, rejected checked, rfl, by change reader.at.val ≤ stop.val; omega, stopBound, ⟨work, scan⟩, rfl⟩
  | some pair =>
    obtain ⟨value, tail⟩ := pair
    rw [parsed] at checked
    by_cases valid : DisplayUtf8Valid ⟨0#u8, 128#u8, 191#u8⟩ value
    · obtain ⟨finish, h, inner, finishVal, bound, suffix⟩ := checked.1 valid
      refine ⟨.Ok (.Display ⟨start, finish⟩), { reader with «at» := stop }, ?_, rfl, by change reader.at.val ≤ stop.val; omega, stopBound, ⟨work, scan⟩,
        fun _ => ⟨start, finish, rfl, by omega, inner, finishVal, bound, suffix⟩, ?_⟩
      · simp [bare_display reader input peek, read, bind_ok, h, branch_ok]
      · intro no; exact False.elim (no valid)
    · refine ⟨.Err .Syntax, _, rejected (checked.2 valid), rfl, by change reader.at.val ≤ stop.val; omega, stopBound, ⟨work, scan⟩, ?_, fun _ => rfl⟩
      intro yes
      exact False.elim (valid yes)

private theorem display_body_bounded (reader : sf.Reader) (input : Slice U8) (body : List U8)
    (opening : input.val.drop reader.at.val = 37#u8 :: 34#u8 :: body) :
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧ next.used = reader.used ∧
      reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      match StructuredFields.parseDisplay (body.map charOf) with
      | none => result = .Err .Syntax
      | some (value, tail) =>
        (DisplayUtf8Valid ⟨0#u8, 128#u8, 191#u8⟩ value →
          ∃ start finish : Usize, result = .Ok (.Display ⟨start, finish⟩) ∧
            start.val = reader.at.val + 2 ∧ start.val ≤ finish.val ∧ finish.val + 1 = next.at.val ∧
            next.at.val ≤ input.val.length ∧ (input.val.drop next.at.val).map charOf = tail) ∧
        (¬ DisplayUtf8Valid ⟨0#u8, 128#u8, 191#u8⟩ value → result = .Err .Syntax) := by
  obtain ⟨result, next, run, used, forward, bound, _, correct⟩ :=
    display_body_with_work reader input body opening
  exact ⟨result, next, run, used, forward, bound, correct⟩

/-- The translated Bare Item reader combines the RFC Display String body parser
    with the streaming UTF-8 validator. It preserves the arena cursor. On success
    it returns the encoded body span and leaves the cursor after the closing quote. -/
theorem display_body_refines (reader : sf.Reader) (input : Slice U8) (body : List U8)
    (opening : input.val.drop reader.at.val = 37#u8 :: 34#u8 :: body) :
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧ next.used = reader.used ∧
      match StructuredFields.parseDisplay (body.map charOf) with
      | none => result = .Err .Syntax
      | some (value, tail) =>
        (DisplayUtf8Valid ⟨0#u8, 128#u8, 191#u8⟩ value →
          ∃ start finish : Usize, result = .Ok (.Display ⟨start, finish⟩) ∧
            start.val = reader.at.val + 2 ∧ start.val ≤ finish.val ∧ finish.val + 1 = next.at.val ∧
            next.at.val ≤ input.val.length ∧ (input.val.drop next.at.val).map charOf = tail) ∧
        (¬ DisplayUtf8Valid ⟨0#u8, 128#u8, 191#u8⟩ value → result = .Err .Syntax) := by
  obtain ⟨result, next, run, used, _, _, refined⟩ := display_body_bounded reader input body opening
  exact ⟨result, next, run, used, refined⟩

private theorem display_opening_rejected_with_work (reader : sf.Reader) (input : Slice U8) (rest : List U8)
    (opening : input.val.drop reader.at.val = 37#u8 :: rest)
    (missingQuote : rest.head? ≠ some 34#u8) :
    ∃ next, sf.Reader.bare reader input = .ok (.Err .Syntax, next) ∧
      next.used = reader.used ∧ next.at.val = reader.at.val + 1 ∧
      DisplayScanRun input reader next 0 := by
  obtain ⟨next, takePct, nextVal, dropped⟩ := take_octet reader input 37#u8 rest opening
  have peek := byte_from_drop input reader.at
  simp only [opening, List.head?_cons, Option.getD_some] at peek
  let after := { reader with «at» := next }
  have take : sf.Reader.take after input 34#u8 = .ok (.Err .Syntax, after) := by
    have tref := take_refines after input 34#u8
    rw [show after.at = next from rfl, dropped] at tref
    cases rest with
    | nil => exact tref
    | cons first tail =>
      have hne : first ≠ 34#u8 := by simpa using missingQuote
      simpa [hne] using tref
  refine ⟨after, ?_, rfl, nextVal, .missingQuote takePct take⟩
  have takePct' : sf.Reader.take reader input 37#u8 = .ok (.Ok (), after) := takePct
  simp [bare_display reader input peek, sf.payload.Reader.display, takePct', take, bind_ok,
    branch_ok, branch_syntax, residual_syntax]

/-- An initial percent sign without the opening quote produces a syntax error. -/
theorem display_opening_rejected (reader : sf.Reader) (input : Slice U8) (rest : List U8)
    (opening : input.val.drop reader.at.val = 37#u8 :: rest)
    (missingQuote : rest.head? ≠ some 34#u8) :
    ∃ next, sf.Reader.bare reader input = .ok (.Err .Syntax, next) ∧
      next.used = reader.used ∧ next.at.val = reader.at.val + 1 := by
  obtain ⟨next, run, used, advance, _⟩ :=
    display_opening_rejected_with_work reader input rest opening missingQuote
  exact ⟨next, run, used, advance⟩

theorem display_refines_with_work (reader : sf.Reader) (input : Slice U8) (rest : List U8)
    (opening : input.val.drop reader.at.val = 37#u8 :: rest) :
    ∃ result next work, sf.Reader.bare reader input = .ok (result, next) ∧
      reader.at.val ≤ next.at.val ∧ DisplayScanRun input reader next work := by
  by_cases quote : rest.head? = some 34#u8
  · cases rest with
    | nil => simp at quote
    | cons c body =>
      have eq : c = 34#u8 := by simpa using quote
      subst c
      obtain ⟨result, next, run, _, forward, _, ⟨work, scan⟩, _⟩ :=
        display_body_with_work reader input body opening
      exact ⟨result, next, work, run, forward, scan⟩
  · obtain ⟨next, run, _, advance, scan⟩ := display_opening_rejected_with_work reader input rest opening quote
    exact ⟨.Err .Syntax, next, 0, run, by omega, scan⟩

/-- A Display String dispatch stays within the input on success and syntax errors. -/
theorem display_cursor_bounds (reader : sf.Reader) (input : Slice U8) (rest : List U8)
    (opening : input.val.drop reader.at.val = 37#u8 :: rest) :
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧
      next.used = reader.used ∧ reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length := by
  by_cases quote : rest.head? = some 34#u8
  · cases rest with
    | nil => simp at quote
    | cons c body =>
      have eq : c = 34#u8 := by simpa using quote
      subst c
      obtain ⟨result, next, run, used, moves, bound, _⟩ := display_body_bounded reader input body opening
      exact ⟨result, next, run, used, moves, bound⟩
  · obtain ⟨next, run, used, moves⟩ := display_opening_rejected reader input rest opening quote
    obtain ⟨w, _, val, _, bound⟩ := advance_octet input reader.at 37#u8 rest opening
    exact ⟨.Err .Syntax, next, run, used, by omega, by omega⟩

private theorem display_byte_prefix (wire : List Char) (value : Nat) (tail : List Char)
    (step : byteResult wire = some (value, tail)) :
    ∃ encoded : List Char, encoded ≠ [] ∧ wire = encoded ++ tail ∧
      ∀ suffix : List Char,
        (encoded ++ suffix).head? ≠ some '"' ∧ byteResult (encoded ++ suffix) = some (value, suffix) := by
  cases wire with
  | nil => simp [byteResult] at step
  | cons c rest =>
    by_cases pct : c = '%'
    · subst c
      cases rest with
      | nil => simp [byteResult] at step
      | cons hi rest =>
        cases rest with
        | nil => simp [byteResult] at step
        | cons lo rest =>
          refine ⟨['%', hi, lo], by simp, ?_, ?_⟩
          · cases high : StructuredFields.hex hi <;> cases low : StructuredFields.hex lo <;>
              simp [byteResult, high, low] at step
            exact congrArg (fun r => '%' :: hi :: lo :: r) step.2
          · intro suffix
            cases high : StructuredFields.hex hi <;> cases low : StructuredFields.hex lo <;>
              simp [byteResult, high, low] at step
            simp [byteResult, high, low, ← step.1]
    · by_cases quote : c = '"'
      · subst c
        simp [byteResult] at step
      have eval : ∀ rest, byteResult (c :: rest) =
          if StructuredFields.visible c then some (c.toNat, rest) else none := by
        intro rest
        rw [byteResult.eq_4]
        · intros; simp_all
        · intros; simp_all
        · exact quote
      rw [eval] at step
      split at step
      · rename_i visible
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj step)
        exact ⟨[c], by simp, rfl, fun suffix => by simp [quote, eval, visible]⟩
      · contradiction

private theorem display_closed_prefix (wire : List Char) (value : List UInt8) (tail : List Char)
    (parsed : StructuredFields.parseDisplay wire = some (value, tail)) :
    ∃ body : List Char, wire = body ++ '"' :: tail ∧
      StructuredFields.parseDisplay (body ++ ['"']) = some (value, []) := by
  have general (fuel : Nat) (wire : List Char) (size : wire.length ≤ fuel)
      (value : List UInt8) (tail : List Char)
      (parsed : StructuredFields.parseDisplay wire = some (value, tail)) :
      ∃ body : List Char, wire = body ++ '"' :: tail ∧
        StructuredFields.parseDisplay (body ++ ['"']) = some (value, []) := by
    induction fuel using Nat.strongRecOn generalizing wire value tail with
    | ind fuel ih =>
      by_cases quote : wire.head? = some '"'
      · cases wire with
        | nil => simp at quote
        | cons first rest =>
          have eq : first = '"' := by simpa using quote
          subst first
          simp [StructuredFields.parseDisplay] at parsed
          obtain ⟨rfl, rfl⟩ := parsed
          exact ⟨[], rfl, rfl⟩
      · rw [parse_display_step wire quote] at parsed
        cases step : byteResult wire with
        | none => simp [step] at parsed
        | some pair =>
          obtain ⟨v, more⟩ := pair
          obtain ⟨encoded, nonempty, form, run⟩ := display_byte_prefix wire v more step
          have shorter : more.length < fuel := by
            rw [form, List.length_append] at size
            cases encoded <;> simp_all
            omega
          cases remainder : StructuredFields.parseDisplay more with
          | none => simp [step, remainder] at parsed
          | some pair =>
            obtain ⟨bytes, suffix⟩ := pair
            rw [step] at parsed
            change (StructuredFields.parseDisplay more).bind
              (fun p => some (UInt8.ofNat v :: p.1, p.2)) = some (value, tail) at parsed
            rw [remainder] at parsed
            have values : (UInt8.ofNat v :: bytes, suffix) = (value, tail) := Option.some.inj parsed
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj values
            obtain ⟨body, splitWire, bodyRead⟩ :=
              ih more.length shorter more (Nat.le_refl _) bytes suffix remainder
            have ⟨head, byteRead⟩ := run (body ++ ['"'])
            refine ⟨encoded ++ body, by rw [form, splitWire, List.append_assoc], ?_⟩
            rw [List.append_assoc, parse_display_step _ head]
            simp [byteRead, bodyRead]
  exact general wire.length wire (Nat.le_refl _) value tail parsed

/-- The encoded consumed by a successful RFC Display String scan is its encoded
    body followed by one closing quote. The same body decodes in isolation. -/
theorem display_body_isolates (wire : List Char) (value : List UInt8) (tail : List Char)
    (parsed : StructuredFields.parseDisplay wire = some (value, tail)) :
    StructuredFields.parseDisplay (wire.take (wire.length - tail.length - 1) ++ ['"']) =
      some (value, []) := by
  obtain ⟨body, form, read⟩ := display_closed_prefix wire value tail parsed
  have length : wire.length - tail.length - 1 = body.length := by
    rw [form, List.length_append, List.length_cons]
    omega
  rw [length, form]
  simpa using read

end HttpsigInterface
