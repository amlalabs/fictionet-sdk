module

public import HttpsigProofs.Lemmas.Lexical
import all FictionetProtoHttpsig.Groups.sf_Reader_date
import all FictionetProtoHttpsig.Groups.sf_Reader_digits_loop
import all FictionetProtoHttpsig.Groups.sf_Reader_number
import all FictionetProtoHttpsig.Groups.sf_finish_digits

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem char_value (b : U8) : (charOf b).toNat = b.val := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256, (charOf (octet i)).toNat = (octet i).val := by decide +kernel
  let i : Fin 256 := ⟨b.val, by scalar_tac⟩
  have eq : octet i = b := by
    apply UScalar.eq_imp
    simp [octet, i]
  simpa [eq] using checked i

private theorem digit_classifier (b : U8) : sf.digit b = .ok (StructuredFields.digits (charOf b)) := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256, ((octet i >= 48#u8) && (octet i <= 57#u8)) =
      StructuredFields.digits (charOf (octet i)) := by decide +kernel
  let i : Fin 256 := ⟨b.val, by scalar_tac⟩
  have eq : octet i = b := by
    apply UScalar.eq_imp
    simp [octet, i]
  simpa [digit_eq, eq] using checked i

private theorem digit_range (b : U8) (digit : StructuredFields.digits (charOf b) = true) :
    48 ≤ b.val ∧ b.val ≤ 57 := by
  have h := digit_classifier b
  rw [digit, digit_eq] at h
  simp only [Result.ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
  scalar_tac

private theorem next_octet (input : Slice U8) (pos : Usize) (c : U8) (rest : List U8)
    (suffix : input.val.drop pos.val = c :: rest) :
    ∃ next : Usize, (pos + 1#usize) = Result.ok next ∧
      next.val = pos.val + 1 ∧ input.val.drop next.val = rest ∧ next.val ≤ input.val.length := by
  have inside : pos.val < input.val.length := by
    by_contra! past
    simp [List.drop_eq_nil_of_le past] at suffix
  have cap := Slice.length_ineq input
  obtain ⟨next, run, value⟩ := returns (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  have nextValue : next.val = pos.val + 1 := value
  refine ⟨next, run, nextValue, ?_, by omega⟩
  rw [nextValue]
  exact (List.cons.inj ((List.drop_eq_getElem_cons inside).symm.trans suffix)).2

private theorem numberValue_snoc (input : List Char) (c : Char) :
    StructuredFields.numberValue (input ++ [c]) =
      StructuredFields.numberValue input * 10 + (c.toNat - 48) := by
  simp [StructuredFields.numberValue, List.foldl_append, List.foldl]

/-- RFC digit recognition with the translated reader cursor and accumulator. -/
def DigitResult (input : Slice U8) (start stop : Usize) (limit : Nat)
    (body suffix : List Char) (result : core.result.Result (I64 × Usize) sf.Error) : Prop :=
  if body.isEmpty || body.length > limit then result = .Err .Syntax
  else ∃ n count, result = .Ok (n, count) ∧
    n.val = StructuredFields.numberValue body ∧
    n.val < ((10 ^ body.length : Nat) : Int) ∧ count.val = body.length ∧
    stop.val = start.val + body.length ∧ stop.val ≤ input.val.length ∧
    (input.val.drop stop.val).map charOf = suffix

private theorem digits_stop (input : Slice U8) (start pos : Usize) (value : I64)
    (limit : Nat) (scanned suffix : List Char) (cursor : pos.val = start.val + scanned.length)
    (inside : pos.val ≤ input.val.length) (remaining : (input.val.drop pos.val).map charOf = suffix)
    (limitBound : scanned.length ≤ limit)
    (mag : value.val = StructuredFields.numberValue scanned)
    (magBound : value.val < ((10 ^ scanned.length : Nat) : Int)) :
    ∃ result, sf.finish_digits start pos value = .ok result ∧
      DigitResult input start pos limit scanned suffix result := by
  cases scanned with
  | nil =>
    have same : start = pos := by
      apply UScalar.eq_imp
      simpa using cursor.symm
    exact ⟨.Err .Syntax, by simp [sf.finish_digits, same], rfl⟩
  | cons c rest =>
    have neq : start ≠ pos := by
      intro eq
      have zero := congrArg UScalar.val eq
      simp only [List.length_cons] at cursor
      omega
    obtain ⟨count, run, eq⟩ := returns (Usize.sub_spec (x := pos) (y := start) (by scalar_tac))
    have countVal : count.val = (c :: rest).length := by
      have difference := eq.1
      omega
    refine ⟨.Ok (value, count), by simp [sf.finish_digits, neq, run, bind_ok], ?_⟩
    simp only [DigitResult, List.isEmpty_cons, Bool.false_or, decide_eq_false (not_lt.mpr limitBound),
      Bool.false_eq_true, ite_false]
    exact ⟨value, count, rfl, mag, magBound, countVal, cursor, inside, remaining⟩

private theorem digit_arithmetic (value : I64) (c : U8) (bound : 48 ≤ c.val ∧ c.val ≤ 57)
    (nonneg : 0 ≤ value.val) (small : value.val < 1000000000000000) :
    ∃ (tens : I64) (digit : U8) (cast next : I64), (value * 10#i64) = Result.ok tens ∧
      (c - 48#u8) = Result.ok digit ∧ lift (UScalar.hcast .I64 digit) = Result.ok cast ∧
      (tens + cast) = Result.ok next ∧ next.val = value.val * 10 + Int.ofNat (c.val - 48) := by
  obtain ⟨tens, mul, tensVal⟩ := returns
    (I64.mul_spec (x := value) (y := 10#i64) (by scalar_tac) (by scalar_tac))
  obtain ⟨digit, sub, digitVal⟩ := returns
    (U8.sub_spec (x := c) (y := 48#u8) (by scalar_tac))
  obtain ⟨cast, castRun, castVal⟩ := returns
    (UScalar.hcast_inBounds_spec (tgt_ty := .I64) digit (by scalar_tac))
  obtain ⟨next, add, nextVal⟩ := returns
    (I64.add_spec (x := tens) (y := cast) (by scalar_tac) (by scalar_tac))
  refine ⟨tens, digit, cast, next, mul, sub, castRun, add, ?_⟩
  rw [nextVal, tensVal, castVal, digitVal.1]
  rfl

/-- A digit test is charged even when the limit or a non-digit stops the loop. -/
def digitScanWork : Nat → List U8 → Nat
  | _, [] | 0, _ => 1
  | room + 1, c :: rest =>
    if StructuredFields.digits (charOf c) then 1 + digitScanWork room rest else 1

private theorem digits_loop_refines (input : Slice U8) (used start limit : Usize) (limitSmall : limit.val ≤ 15)
    (remaining : List U8) (pos : Usize) (scanned : List Char) (value : I64)
    (cursor : pos.val = start.val + scanned.length)
    (inside : pos.val ≤ input.val.length) (drop : input.val.drop pos.val = remaining)
    (limitBound : scanned.length ≤ limit.val)
    (mag : value.val = StructuredFields.numberValue scanned)
    (magBound : value.val < ((10 ^ scanned.length : Nat) : Int)) :
    let read := StructuredFields.takeWhile StructuredFields.digits (remaining.map charOf)
    ∃ result stop,
      sf.Reader.digits_loop pos used input limit start value (remaining.head?.getD 0#u8) =
        .ok (result, stop) ∧
      pos.val ≤ stop.val ∧ stop.val ≤ input.val.length ∧ stop.val ≤ start.val + limit.val ∧
      DigitResult input start stop limit.val (scanned ++ read.1) read.2 result ∧
      digitScanWork (limit.val - scanned.length) remaining = stop.val - pos.val + 1 := by
  induction remaining generalizing pos scanned value with
  | nil =>
    obtain ⟨result, run, correct⟩ := digits_stop input start pos value limit.val scanned []
      cursor inside (by simp [drop]) limitBound mag magBound
    exact ⟨result, pos, by rw [sf.Reader.digits_loop]; simp [digit_eq, bind_ok, run],
      Nat.le_refl _, inside, by omega, by simpa [StructuredFields.takeWhile] using correct, by simp [digitScanWork]⟩
  | cons c rest ih =>
    cases digit : StructuredFields.digits (charOf c) with
    | false =>
      obtain ⟨result, run, correct⟩ := digits_stop input start pos value limit.val scanned
        ((c :: rest).map charOf) cursor inside (by rw [drop]) limitBound mag magBound
      refine ⟨result, pos, by rw [sf.Reader.digits_loop]; simp [digit_classifier, digit, bind_ok, run],
        Nat.le_refl _, inside, by omega, by simpa [StructuredFields.takeWhile, digit] using correct, ?_⟩
      cases limit.val - scanned.length <;> simp [digitScanWork, digit]
    | true =>
      obtain ⟨count, sub, diff⟩ := returns (Usize.sub_spec (x := pos) (y := start) (by scalar_tac))
      have countVal : count.val = scanned.length := by
        have difference := diff.1
        omega
      by_cases full : count = limit
      · have filled : scanned.length = limit.val := countVal.symm.trans (congrArg UScalar.val full)
        refine ⟨.Err .Syntax, pos, ?_, Nat.le_refl _, inside, by omega, ?_, by simp [digitScanWork, filled]⟩
        · rw [sf.Reader.digits_loop]
          simp [digit_classifier, digit, bind_ok, sub, full]
        · rw [List.map_cons, StructuredFields.takeWhile]
          simp only [digit, ite_true]
          cases more : StructuredFields.takeWhile StructuredFields.digits (rest.map charOf) with
          | mk matched suffix =>
            have over : limit.val < scanned.length + (matched.length + 1) := by omega
            simp [DigitResult, over]
      · have moreRoom : scanned.length < limit.val := by
          by_contra! blocked
          apply full
          apply UScalar.eq_imp
          omega
        obtain ⟨nextPos, step, nextPosVal, nextDrop, nextInside⟩ := next_octet input pos c rest drop
        have range := digit_range c digit
        have small : value.val < 1000000000000000 := by
          have power : 10 ^ scanned.length ≤ 10 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
          exact lt_of_lt_of_le magBound (by exact_mod_cast power)
        obtain ⟨tens, digitValue, cast, nextValue, mul, subtract, castRun, add, nextMag⟩ :=
          digit_arithmetic value c range (by omega) small
        have acc : nextValue.val = StructuredFields.numberValue (scanned ++ [charOf c]) := by
          rw [numberValue_snoc, nextMag, char_value, mag]
          simp
        have accBound : nextValue.val < ((10 ^ (scanned ++ [charOf c]).length : Nat) : Int) := by
          rw [List.length_append, List.length_singleton, Nat.pow_succ, Int.natCast_mul]
          clear acc
          have digitSmall : Int.ofNat (c.val - 48) ≤ 9 := by change ((c.val - 48 : Nat) : Int) ≤ 9; omega
          omega
        obtain ⟨result, stop, run, progressed, bounded, scannedBounded, correct, work⟩ := ih nextPos (scanned ++ [charOf c]) nextValue
          (by simp; omega) nextInside nextDrop (by simp; omega) acc accBound
        refine ⟨result, stop, ?_, by omega, bounded, scannedBounded, ?_, ?_⟩
        · rw [sf.Reader.digits_loop]
          simp only [List.head?_cons, Option.getD_some, digit_classifier, digit, bind_ok, ite_true,
            sub, full, ite_false]
          simp only [mul, subtract, castRun, add, step, peek_from_drop, nextDrop,
            bind_ok, run]
        · cases scanned : StructuredFields.takeWhile StructuredFields.digits (rest.map charOf) with
          | mk matched suffix =>
            simpa [List.map_cons, StructuredFields.takeWhile, digit, scanned, List.append_assoc]
              using correct
        · have room : limit.val - scanned.length =
              (limit.val - (scanned ++ [charOf c]).length) + 1 := by simp; omega
          rw [room, digitScanWork, ite_eq_left digit, work]
          omega

/-- The translated decimal-digit scanner checks the exact RFC digit prefix and
    preserves the unconsumed octets. The accumulator and consumed length are
    bounded by the configured digit limit, which is at most 15. -/
theorem digits_refines_with_work (reader : sf.Reader) (input : Slice U8) (limit : Usize)
    (inside : reader.at.val ≤ input.val.length) (limitSmall : limit.val ≤ 15) :
    let read := StructuredFields.takeWhile StructuredFields.digits ((input.val.drop reader.at.val).map charOf)
    ∃ result next, sf.Reader.digits reader input limit = .ok (result, next) ∧
      next.used = reader.used ∧ reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      next.at.val ≤ reader.at.val + limit.val ∧
      DigitResult input reader.at next.at limit.val read.1 read.2 result ∧
      digitScanWork limit.val (input.val.drop reader.at.val) = next.at.val - reader.at.val + 1 ∧
      digitScanWork limit.val (input.val.drop reader.at.val) ≤ limit.val + 1 := by
  obtain ⟨result, stop, run, forward, bounded, scannedBounded, correct, work⟩ := digits_loop_refines input reader.used reader.at limit limitSmall
    (input.val.drop reader.at.val) reader.at [] 0#i64 (by simp) inside rfl (by simp)
    (by simp [StructuredFields.numberValue]) (by decide)
  simp only [List.length_nil, Nat.sub_zero] at work
  exact ⟨result, { reader with «at» := stop },
    by simp only [sf.Reader.digits, peek_from_drop, run, bind_ok]; rfl, rfl,
    forward, bounded, scannedBounded, by simpa using correct, work, by omega⟩

theorem digits_refines (reader : sf.Reader) (input : Slice U8) (limit : Usize)
    (inside : reader.at.val ≤ input.val.length) (limitSmall : limit.val ≤ 15) :
    let read := StructuredFields.takeWhile StructuredFields.digits ((input.val.drop reader.at.val).map charOf)
    ∃ result next, sf.Reader.digits reader input limit = .ok (result, next) ∧
      next.used = reader.used ∧ reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      next.at.val ≤ reader.at.val + limit.val ∧
      DigitResult input reader.at next.at limit.val read.1 read.2 result := by
  obtain ⟨result, next, run, used, forward, bound, limited, correct, _, _⟩ :=
    digits_refines_with_work reader input limit inside limitSmall
  exact ⟨result, next, run, used, forward, bound, limited, correct⟩

private theorem branch_success {α : Type} (x : α) :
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

/-- The translated result recovers the RFC signed value and its exact suffix. -/
def NumericResult (input : Slice U8) (next : sf.Reader)
    (parsed : Option (StructuredFields.Bare × List Char))
    (result : core.result.Result sf.Bare sf.Error) : Prop :=
  match parsed with
  | none => result = .Err .Syntax
  | some (bare, suffix) =>
    (input.val.drop next.at.val).map charOf = suffix ∧ next.at.val ≤ input.val.length ∧
    match bare with
    | .integer n => ∃ out, result = .Ok (.Integer out) ∧ out.val = n
    | .decimal n => ∃ out, result = .Ok (.Decimal out) ∧ out.val = n
    | .date n => ∃ out, result = .Ok (.Date out) ∧ out.val = n
    | _ => False

private theorem numberTail_overlong (negative : Bool) (whole suffix : List Char)
    (tooLong : 15 < whole.length) : StructuredFields.numberTail negative whole suffix = none := by
  have longDecimal : ¬whole.length ≤ 12 := by omega
  cases suffix with
  | nil => simp [StructuredFields.numberTail, not_le.mpr tooLong]
  | cons c more =>
    by_cases dot : c = '.'
    · subst c
      simp [StructuredFields.numberTail, longDecimal]
    · rw [StructuredFields.numberTail.eq_2 _ _ _ (by simp [dot])]
      simp [not_le.mpr tooLong]

private theorem pow15_bound (n : Nat) (bound : n ≤ 15) : 10 ^ n ≤ 1000000000000000 :=
  Nat.pow_le_pow_right (by decide) bound

private theorem signed_mul (negative : Bool) (sign n : I64) (magnitude : Nat)
    (hSign : sign.val = if negative then -1 else 1) (eq : n.val = magnitude)
    (small : magnitude ≤ 999999999999999) :
    ∃ out, (sign * n) = Result.ok out ∧ out.val = StructuredFields.signed negative magnitude := by
  have hmin : I64.min ≤ sign.val * n.val := by cases negative <;> simp [hSign] <;> scalar_tac
  have hmax : sign.val * n.val ≤ I64.max := by cases negative <;> simp [hSign] <;> scalar_tac
  obtain ⟨out, run, value⟩ := returns (I64.mul_spec hmin hmax)
  exact ⟨out, run, by cases negative <;> simp [value, hSign, eq, StructuredFields.signed]⟩

private theorem numberTail_integer (negative : Bool) (whole suffix : List Char)
    (length : whole.length ≤ 15) (magnitude : StructuredFields.numberValue whole ≤ 999999999999999)
    (noDot : suffix.head? ≠ some '.') :
    StructuredFields.numberTail negative whole suffix =
      some (.integer (StructuredFields.signed negative (StructuredFields.numberValue whole)), suffix) := by
  have bound : StructuredFields.numberValue whole ≤ StructuredFields.maxInteger := magnitude
  rw [StructuredFields.numberTail.eq_2 _ _ _ (by rintro rest rfl; exact noDot rfl)]
  simp [length, bound]

private theorem char_eq (c d : U8) : charOf c = charOf d ↔ c = d := by
  constructor
  · intro eq
    apply UScalar.eq_imp
    simpa only [char_value] using congrArg Char.toNat eq
  · rintro rfl
    rfl

private theorem decimal_scale (count : Usize) (positive : 1 ≤ count.val) (short : count.val ≤ 3) :
    ∃ scale : I64, (match count.val with
      | 1 => Result.ok 100#i64
      | 2 => Result.ok 10#i64
      | _ => Result.ok 1#i64) = .ok scale ∧
      scale.val = ((10 ^ (3 - count.val) : Nat) : Int) := by
  have cases : count.val = 1 ∨ count.val = 2 ∨ count.val = 3 := by omega
  rcases cases with h | h | h <;> rw [h] <;> exact ⟨_, rfl, rfl⟩

private theorem decimal_arithmetic (whole fraction scale : I64) (w f s : Nat)
    (wholeVal : whole.val = w) (fractionVal : fraction.val = f) (scaleVal : scale.val = s)
    (bounded : w * 1000 + f * s ≤ 999999999999999) :
    ∃ wholeScaled fractionScaled total : I64,
      (whole * 1000#i64) = Result.ok wholeScaled ∧
      (fraction * scale) = Result.ok fractionScaled ∧
      (wholeScaled + fractionScaled) = Result.ok total ∧ total.val = ↑(w * 1000 + f * s) := by
  have wholeRange : w * 1000 ≤ 999999999999999 := le_trans (Nat.le_add_right _ _) bounded
  have fractionRange : f * s ≤ 999999999999999 := le_trans (Nat.le_add_left _ _) bounded
  obtain ⟨w', wRun, wEq⟩ := returns
    (I64.mul_spec (x := whole) (y := 1000#i64) (by scalar_tac) (by scalar_tac))
  have min : I64.min ≤ fraction.val * scale.val := by
    rw [fractionVal, scaleVal, ← Int.natCast_mul]
    scalar_tac
  have max : fraction.val * scale.val ≤ I64.max := by
    rw [fractionVal, scaleVal, ← Int.natCast_mul]
    scalar_tac
  obtain ⟨f', fRun, fEq⟩ := returns (I64.mul_spec min max)
  have fractionScaledVal : f'.val = ↑(f * s) := by simp [fEq, fractionVal, scaleVal]
  obtain ⟨total, add, totalVal⟩ := returns
    (I64.add_spec (x := w') (y := f') (by scalar_tac) (by scalar_tac))
  refine ⟨w', f', total, wRun, fRun, add, ?_⟩
  simp [totalVal, wEq, wholeVal, fractionScaledVal]

private theorem decimal_bound (w f count : Nat) (wd : w < 1000000000000)
    (fd : f < 10 ^ count) (positive : 1 ≤ count) (short : count ≤ 3) :
    w * 1000 + f * 10 ^ (3 - count) ≤ 999999999999999 := by
  have cases : count = 1 ∨ count = 2 ∨ count = 3 := by omega
  rcases cases with rfl | rfl | rfl <;> norm_num at fd ⊢ <;> omega

private theorem read_sign (input : Slice U8) (reader : sf.Reader)
    (inside : reader.at.val ≤ input.val.length) :
    ∃ (c : U8) (unsignedReader : sf.Reader) (sign : I64) (negative : Bool),
      sf.Reader.peek reader input = .ok c ∧
      (if c = 45#u8 then do
        let pos ← reader.at + 1#usize
        Result.ok ({ reader with «at» := pos }, (-1)#i64)
      else Result.ok (reader, 1#i64)) = .ok (unsignedReader, sign) ∧
      reader.at.val ≤ unsignedReader.at.val ∧ unsignedReader.at.val ≤ input.val.length ∧
      unsignedReader.used = reader.used ∧
      sign.val = (if negative then -1 else 1) ∧
      StructuredFields.numberSign ((input.val.drop reader.at.val).map charOf) =
        (negative, (input.val.drop unsignedReader.at.val).map charOf) := by
  rw [peek_from_drop]
  generalize drop : input.val.drop reader.at.val = remaining
  cases remaining with
  | nil => exact ⟨0#u8, reader, 1#i64, false, rfl, by simp, Nat.le_refl _, inside, rfl, rfl,
      by simp [drop, StructuredFields.numberSign]⟩
  | cons c rest =>
    by_cases negative : c = 45#u8
    · subst c
      obtain ⟨pos, inc, advanced, restEq, bound⟩ := next_octet input reader.at 45#u8 rest drop
      refine ⟨45#u8, { reader with «at» := pos }, (-1)#i64, true, rfl, ?_, by change reader.at.val ≤ pos.val; omega, bound, rfl, rfl, ?_⟩
      · simp [inc]
      · simp only [List.map_cons, show charOf 45#u8 = '-' from rfl, StructuredFields.numberSign.eq_1,
          restEq]
    · have noMinus : charOf c ≠ '-' := fun eq => negative ((char_eq c 45#u8).mp eq)
      refine ⟨c, reader, 1#i64, false, rfl, by simp [negative], Nat.le_refl _, inside, rfl, rfl, ?_⟩
      rw [drop, List.map_cons, StructuredFields.numberSign.eq_2]
      intro _ eq
      exact noMinus (List.cons.inj eq).1

private theorem numberTail_decimal (negative : Bool) (whole frac suffix afterDot : List Char)
    (digits : StructuredFields.takeWhile StructuredFields.digits afterDot = (frac, suffix))
    (wholeLength : whole.length ≤ 12)
    (positive : 1 ≤ frac.length) (short : frac.length ≤ 3)
    (bound : StructuredFields.numberValue whole * 1000 +
      StructuredFields.numberValue frac * 10 ^ (3 - frac.length) ≤ 999999999999999) :
    StructuredFields.numberTail negative whole ('.' :: afterDot) =
      some (.decimal (StructuredFields.signed negative (StructuredFields.numberValue whole * 1000 +
        StructuredFields.numberValue frac * 10 ^ (3 - frac.length))), suffix) := by
  have fits : StructuredFields.numberValue whole * 1000 +
      StructuredFields.numberValue frac * 10 ^ (3 - frac.length) ≤ StructuredFields.maxDecimal := bound
  simp [StructuredFields.numberTail, digits, wholeLength, positive, short, fits, Nat.mul_comm 1000,
    Nat.mul_comm (10 ^ (3 - frac.length))]

/-- The runs of the whole-digit scanner and, when called, the fractional-digit scanner. -/
inductive NumberScanRun (input : Slice U8) (reader : sf.Reader) : sf.Reader → Nat → Prop where
  | whole
      (forward : reader.at.val ≤ unsignedReader.at.val)
      (peek : sf.Reader.peek reader input = .ok c)
      (sign : (if c = 45#u8 then do
          let pos ← reader.at + 1#usize
          Result.ok ({ reader with «at» := pos }, (-1)#i64)
        else Result.ok (reader, 1#i64)) = .ok (unsignedReader, signValue))
      (digits : sf.Reader.digits unsignedReader input 15#usize = .ok (wholeResult, afterWhole))
      (count : digitScanWork 15 (input.val.drop unsignedReader.at.val) =
        afterWhole.at.val - unsignedReader.at.val + 1) :
      NumberScanRun input reader afterWhole (digitScanWork 15 (input.val.drop unsignedReader.at.val))
  | fraction
      (forward : reader.at.val ≤ unsignedReader.at.val)
      (peek : sf.Reader.peek reader input = .ok c)
      (sign : (if c = 45#u8 then do
          let pos ← reader.at + 1#usize
          Result.ok ({ reader with «at» := pos }, (-1)#i64)
        else Result.ok (reader, 1#i64)) = .ok (unsignedReader, signValue))
      (digits : sf.Reader.digits unsignedReader input 15#usize = .ok (.Ok (whole, digitsCount), afterWhole))
      (separator : sf.Reader.peek afterWhole input = .ok 46#u8)
      (fits : digitsCount.val ≤ 12)
      (count : digitScanWork 15 (input.val.drop unsignedReader.at.val) =
        afterWhole.at.val - unsignedReader.at.val + 1)
      (wholeForward : unsignedReader.at.val ≤ afterWhole.at.val)
      (point : (afterWhole.at + 1#usize) = Result.ok pos) (advance : pos.val = afterWhole.at.val + 1)
      (fractionDigits : sf.Reader.digits {afterWhole with «at» := pos} input 3#usize =
        .ok (fractionResult, next))
      (fractionForward : pos.val ≤ next.at.val)
      (fractionCount : digitScanWork 3 (input.val.drop pos.val) = next.at.val - pos.val + 1) :
      NumberScanRun input reader next
        (digitScanWork 15 (input.val.drop unsignedReader.at.val) +
          digitScanWork 3 (input.val.drop pos.val))

theorem number_scan_run_bound (trace : NumberScanRun input reader next work) :
    work ≤ next.at.val - reader.at.val + 1 := by
  cases trace <;> omega

/-- The translated numeric parser accepts exactly the RFC Integer and Decimal
    prefixes, returns their signed values, and preserves the arena cursor. -/
theorem number_refines_with_work (reader : sf.Reader) (input : Slice U8)
    (inside : reader.at.val ≤ input.val.length) :
    ∃ result next, sf.Reader.number reader input = .ok (result, next) ∧
      next.used = reader.used ∧ reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      (∃ work, NumberScanRun input reader next work) ∧
      NumericResult input next
        (StructuredFields.number ((input.val.drop reader.at.val).map charOf)) result := by
  obtain ⟨octet, unsignedReader, sign, negative, signPeek, signRun, coreLow, coreBound, coreUsed, signVal, signSpec⟩ :=
    read_sign input reader inside
  obtain ⟨wholeResult, afterWhole, wholeRun, wholeUsed, wholeLow, wholeHigh, _, wholeCorrect, wholeWork, _⟩ :=
    digits_refines_with_work unsignedReader input 15#usize coreBound (by decide)
  generalize scanEq : StructuredFields.takeWhile StructuredFields.digits
    ((input.val.drop unsignedReader.at.val).map charOf) = scan at wholeCorrect
  obtain ⟨whole, tail⟩ := scan
  have spec : StructuredFields.number ((input.val.drop reader.at.val).map charOf) =
      (if whole.isEmpty then none else StructuredFields.numberTail negative whole tail) := by
    unfold StructuredFields.number
    rw [signSpec]
    simp only [scanEq]
  rw [spec, sf.Reader.number, signPeek]
  simp only [bind_ok, signRun]
  change ∃ (result : core.result.Result sf.Bare sf.Error) (next : sf.Reader),
    (do
      let (r, after) ← sf.Reader.digits unsignedReader input 15#usize
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let (w, count) := val
        let c ← sf.Reader.peek after input
        if c != 46#u8 then
          let n ← sign * w
          Result.ok (.Ok (.Integer n), after)
        else if count > 12#usize then
          Result.ok (.Err .Syntax, after)
        else
          let pos ← after.at + 1#usize
          let (fraction, doneReader) ← sf.Reader.digits { after with «at» := pos } input 3#usize
          let cf ← core.result.Result.Insts.CoreOpsTry.branch fraction
          match cf with
          | .Continue val =>
            let (f, count) := val
            let scale ← match count.val with
              | 1 => Result.ok 100#i64
              | 2 => Result.ok 10#i64
              | _ => Result.ok 1#i64
            let wScaled ← w * 1000#i64
            let fScaled ← f * scale
            let total ← wScaled + fScaled
            let n ← sign * total
            Result.ok (.Ok (.Decimal n), doneReader)
          | .Break residual =>
            let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              sf.Bare (core.convert.FromSame sf.Error) residual
            Result.ok (error, doneReader)
      | .Break residual =>
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          sf.Bare (core.convert.FromSame sf.Error) residual
        Result.ok (error, after)) = Result.ok (result, next) ∧
      next.used = reader.used ∧ reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      (∃ work, NumberScanRun input reader next work) ∧
      NumericResult input next
        (if whole.isEmpty then none else StructuredFields.numberTail negative whole tail) result
  rw [wholeRun]
  have kept := wholeUsed.trans coreUsed
  have reached := coreLow.trans wholeLow
  change DigitResult input unsignedReader.at afterWhole.at 15 whole tail wholeResult at wholeCorrect
  have integerWork : ∃ work, NumberScanRun input reader afterWhole work :=
    ⟨_, .whole coreLow signPeek signRun wholeRun wholeWork⟩
  by_cases empty : whole.isEmpty = true
  · have refusal : wholeResult = .Err .Syntax := by simpa [DigitResult, empty] using wholeCorrect
    refine ⟨.Err .Syntax, afterWhole, ?_, kept, reached, wholeHigh, integerWork, ?_⟩
    · simp [bind_ok, refusal, branch_syntax, residual_syntax]
    · simp [empty, NumericResult]
  · by_cases tooLong : 15 < whole.length
    · have refusal : wholeResult = .Err .Syntax := by
        simpa [DigitResult, empty, tooLong] using wholeCorrect
      refine ⟨.Err .Syntax, afterWhole, ?_, kept, reached, wholeHigh, integerWork, ?_⟩
      · simp [bind_ok, refusal, branch_syntax, residual_syntax]
      · simp [empty, numberTail_overlong negative whole tail tooLong, NumericResult]
    have short : whole.length ≤ 15 := by omega
    have accepted := wholeCorrect
    have nonempty : whole.isEmpty = false := by cases h : whole.isEmpty <;> simp_all
    simp only [DigitResult, nonempty, Bool.false_or, decide_eq_false tooLong,
      Bool.false_eq_true, ite_false] at accepted
    obtain ⟨w, count, rfl, wVal, wRange, countVal, _, afterBound, tailEq⟩ := accepted
    have wMax : StructuredFields.numberValue whole ≤ 999999999999999 := by
      have power := pow15_bound whole.length short
      omega
    let remaining := input.val.drop afterWhole.at.val
    have peek : sf.Reader.peek afterWhole input = .ok (remaining.head?.getD 0#u8) := by
      rw [peek_eq]; exact byte_from_drop input afterWhole.at
    by_cases point : remaining.head? = some 46#u8
    · obtain ⟨rest, afterDot⟩ : ∃ rest, remaining = 46#u8 :: rest := by
        cases eq : remaining with
        | nil => simp [eq] at point
        | cons c rest =>
          have same : c = 46#u8 := by simpa [eq] using point
          exact ⟨rest, by simp [same]⟩
      have exactTail : tail = '.' :: rest.map charOf := by
        rw [← tailEq]
        change remaining.map charOf = _
        rw [afterDot]
        rfl
      by_cases tooMany : 12 < whole.length
      · have noDecimal :
            StructuredFields.numberTail negative whole tail = none := by
          simp [exactTail, StructuredFields.numberTail, not_le.mpr tooMany]
        have countTooLarge : 12 < count.val := by omega
        refine ⟨.Err .Syntax, afterWhole, ?_, kept, reached, wholeHigh, integerWork, ?_⟩
        · simp [bind_ok, branch_success, peek, point, countTooLarge]
        · simp [empty, noDecimal, NumericResult]
      have wholeFits : whole.length ≤ 12 := by omega
      have countFits : count.val ≤ 12 := by omega
      obtain ⟨pos, inc, dotStep, remainder, nextBound⟩ :=
        next_octet input afterWhole.at 46#u8 rest afterDot
      let fractionReader : sf.Reader := { afterWhole with «at» := pos }
      obtain ⟨fractionResult, doneReader, fractionRun, fractionUsed, fractionLow, fractionHigh, _, fractionCorrect, fractionWork, _⟩ :=
        digits_refines_with_work fractionReader input 3#usize nextBound (by decide)
      change sf.Reader.digits { afterWhole with «at» := pos } input 3#usize =
        .ok (fractionResult, doneReader) at fractionRun
      have lower : reader.at.val ≤ doneReader.at.val := by
        change pos.val ≤ doneReader.at.val at fractionLow
        omega
      have doneUsed : doneReader.used = reader.used := fractionUsed.trans kept
      have predictFraction : input.val.drop fractionReader.at.val = rest := remainder
      simp only [predictFraction] at fractionCorrect
      generalize fractionEq : StructuredFields.takeWhile StructuredFields.digits
        (rest.map charOf) = fractionScan at fractionCorrect
      obtain ⟨frac, suffix⟩ := fractionScan
      change DigitResult input pos doneReader.at 3 frac suffix fractionResult at fractionCorrect
      have separator : sf.Reader.peek afterWhole input = .ok 46#u8 := by
        simpa [point] using peek
      have decimalWork : ∃ work, NumberScanRun input reader doneReader work :=
        ⟨_, .fraction coreLow signPeek signRun wholeRun separator countFits wholeWork wholeLow
          inc dotStep fractionRun fractionLow fractionWork⟩
      by_cases fractionEmpty : frac.isEmpty = true
      · have refuse : fractionResult = .Err .Syntax := by
          simpa [DigitResult, fractionEmpty] using fractionCorrect
        have fracZero : frac.length = 0 := by simpa using fractionEmpty
        refine ⟨.Err .Syntax, doneReader, ?_, doneUsed, lower, fractionHigh, decimalWork, ?_⟩
        · simp [bind_ok, branch_success, peek, point, countFits, inc, fractionRun,
            refuse, branch_syntax, residual_syntax]
        · simp [empty, exactTail, StructuredFields.numberTail, fractionEq, fracZero, NumericResult]
      by_cases fractionLong : 3 < frac.length
      · have refuse : fractionResult = .Err .Syntax := by
          simpa [DigitResult, fractionEmpty, fractionLong] using fractionCorrect
        refine ⟨.Err .Syntax, doneReader, ?_, doneUsed, lower, fractionHigh, decimalWork, ?_⟩
        · simp [bind_ok, branch_success, peek, point, countFits, inc, fractionRun,
            refuse, branch_syntax, residual_syntax]
        · simp [empty, exactTail, StructuredFields.numberTail, fractionEq,
            not_le.mpr fractionLong, NumericResult]
      have fracPositive : 1 ≤ frac.length := by
        cases frac <;> simp_all
      have fracFits : frac.length ≤ 3 := by omega
      have nonemptyFraction : frac.isEmpty = false := by cases h : frac.isEmpty <;> simp_all
      simp only [DigitResult, nonemptyFraction, Bool.false_or,
        decide_eq_false fractionLong, Bool.false_eq_true, ite_false] at fractionCorrect
      obtain ⟨f, fCount, rfl, fVal, fRange, fCountVal, _, resultBound, resultTail⟩ := fractionCorrect
      have wBound : StructuredFields.numberValue whole < 1000000000000 := by
        have pow : 10 ^ whole.length ≤ 10 ^ 12 := Nat.pow_le_pow_right (by decide) wholeFits
        omega
      have fBound : StructuredFields.numberValue frac < 10 ^ frac.length := by omega
      have bounded := decimal_bound _ _ _ wBound fBound fracPositive fracFits
      obtain ⟨scale, scaleRun, scaleVal⟩ :=
        decimal_scale fCount (by omega) (by omega)
      rw [fCountVal] at scaleVal
      obtain ⟨w', f', total, wRun, fRun, add, totalVal⟩ :=
        decimal_arithmetic w f scale _ _ _ wVal fVal scaleVal bounded
      obtain ⟨out, outRun, outVal⟩ := signed_mul negative sign total _ signVal totalVal bounded
      refine ⟨.Ok (.Decimal out), doneReader, ?_, doneUsed, lower, fractionHigh, decimalWork, ?_⟩
      · simp [bind_ok, branch_success, peek, point, countFits, inc, fractionRun,
          scaleRun, wRun, fRun, add, outRun]
      · simp only [empty, exactTail,
          numberTail_decimal negative whole frac suffix _ fractionEq wholeFits fracPositive fracFits bounded]
        exact ⟨resultTail, resultBound, out, rfl, outVal⟩
    · have nonDot : tail.head? ≠ some '.' := by
        rw [← tailEq]
        change (remaining.map charOf).head? ≠ some '.'
        cases eq : remaining with
        | nil => simp
        | cons c rest =>
          have byteNe : c ≠ 46#u8 := by simpa [eq] using point
          simp only [List.map_cons, List.head?_cons]
          exact fun eq => byteNe ((char_eq c 46#u8).mp (Option.some.inj eq))
      have octetNe : remaining.head?.getD 0#u8 ≠ 46#u8 := by
        cases eq : remaining.head? <;> simp_all
      have notDot : (remaining.head?.getD 0#u8).val ≠ 46 := by
        intro eq
        apply octetNe
        apply UScalar.eq_imp
        exact eq
      obtain ⟨out, outRun, outVal⟩ := signed_mul negative sign w _ signVal wVal wMax
      refine ⟨.Ok (.Integer out), afterWhole, ?_, kept, reached, wholeHigh, integerWork, ?_⟩
      · simp [bind_ok, branch_success, peek, notDot, outRun]
      · simp only [empty,
          numberTail_integer negative whole tail short wMax nonDot]
        exact ⟨tailEq, afterBound, out, rfl, outVal⟩

theorem number_refines (reader : sf.Reader) (input : Slice U8)
    (inside : reader.at.val ≤ input.val.length) :
    ∃ result next, sf.Reader.number reader input = .ok (result, next) ∧
      next.used = reader.used ∧ reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      NumericResult input next
        (StructuredFields.number ((input.val.drop reader.at.val).map charOf)) result := by
  obtain ⟨result, next, run, used, low, high, _, correct⟩ :=
    number_refines_with_work reader input inside
  exact ⟨result, next, run, used, low, high, correct⟩

/-- Date scans use the number scanner after consuming the at sign. -/
def DateScanRun (input : Slice U8) (reader next : sf.Reader) (work : Nat) : Prop :=
  ∃ (pos : Usize) (result : core.result.Result sf.Bare sf.Error),
    (reader.at + 1#usize) = Result.ok pos ∧ pos.val = reader.at.val + 1 ∧
    sf.Reader.number {reader with «at» := pos} input = .ok (result, next) ∧
    NumberScanRun input {reader with «at» := pos} next work

theorem date_scan_run_bound (trace : DateScanRun input reader next work) :
    work ≤ next.at.val - reader.at.val + 1 := by
  obtain ⟨pos, _, _, advance, _, scan⟩ := trace
  have bound := number_scan_run_bound scan
  change work ≤ next.at.val - pos.val + 1 at bound
  omega

/-- The translated Bare Item dispatch accepts an RFC Date exactly when its
    body parses as an Integer. The epoch seconds and unconsumed input agree. -/
theorem date_refines_with_work (reader : sf.Reader) (input : Slice U8) (body : List U8)
    (opening : input.val.drop reader.at.val = 64#u8 :: body) :
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧
      next.used = reader.used ∧ reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      (∃ work, DateScanRun input reader next work) ∧
      NumericResult input next
        (StructuredFields.bare ((input.val.drop reader.at.val).map charOf)) result := by
  obtain ⟨pos, inc, step, bodyEq, inside⟩ := next_octet input reader.at 64#u8 body opening
  have peek : sf.Reader.peek reader input = .ok 64#u8 := by
    simp only [peek_from_drop, opening, List.head?_cons, Option.getD_some]
  let unsignedReader := { reader with «at» := pos }
  obtain ⟨result, next, run, kept, low, high, ⟨work, trace⟩, correct⟩ := number_refines_with_work unsignedReader input inside
  change NumericResult input next (StructuredFields.number ((input.val.drop pos.val).map charOf)) result
    at correct
  rw [bodyEq] at correct
  have lower : reader.at.val ≤ next.at.val := by
    change pos.val ≤ next.at.val at low
    omega
  have start : sf.Reader.bare reader input = sf.Reader.date reader input :=
    bare_dispatch_date input reader peek
  rw [start, sf.Reader.date, inc]
  simp only [bind_ok]
  change sf.Reader.number { reader with «at» := pos } input = .ok (result, next) at run
  have scan : ∃ work, DateScanRun input reader next work := ⟨work, pos, result, inc, step, run, trace⟩
  rw [run, opening, List.map_cons]
  cases parsed : StructuredFields.number (body.map charOf) with
  | none =>
    simp only [parsed, NumericResult] at correct
    refine ⟨.Err .Syntax, next, ?_, kept, lower, high, scan, ?_⟩
    · simp [bind_ok, correct, branch_syntax, residual_syntax]
    · simp [show charOf 64#u8 = '@' by rfl, StructuredFields.bare, parsed, NumericResult]
  | some value =>
    rcases value with ⟨value, tail⟩
    simp only [parsed, NumericResult] at correct
    obtain ⟨suffix, bounded, numeric⟩ := correct
    cases value with
    | integer n =>
      obtain ⟨out, rfl, eq⟩ := numeric
      refine ⟨.Ok (.Date out), next, by simp [bind_ok, branch_success], kept, lower, high, scan, ?_⟩
      simpa [show charOf 64#u8 = '@' by rfl, StructuredFields.bare, parsed, NumericResult] using
        (show _ ∧ _ ∧ ∃ o, (.Ok (.Date out) : core.result.Result sf.Bare sf.Error) = .Ok (.Date o) ∧
          o.val = n from ⟨suffix, bounded, out, rfl, eq⟩)
    | decimal n =>
      obtain ⟨_, rfl, _⟩ := numeric
      exact ⟨.Err .Syntax, next, by simp [bind_ok, branch_success], kept, lower, high, scan, by
        simp [show charOf 64#u8 = '@' by rfl, StructuredFields.bare, parsed, NumericResult]⟩
    | date n =>
      exfalso
      cases signSep : StructuredFields.numberSign (body.map charOf) with
      | mk negative unsignedInput =>
        cases scannedEq : StructuredFields.takeWhile StructuredFields.digits unsignedInput with
        | mk whole rest =>
          unfold StructuredFields.number at parsed
          rw [signSep] at parsed
          simp only [scannedEq] at parsed
          split at parsed
          · contradiction
          · cases rest with
            | nil => simp [StructuredFields.numberTail] at parsed
            | cons c more =>
              by_cases dot : c = '.'
              · subst c
                simp [StructuredFields.numberTail] at parsed
              · rw [StructuredFields.numberTail.eq_2 _ _ _ (by rintro rest eq; exact dot (List.cons.inj eq).1)]
                  at parsed
                simp at parsed
    | string _ | token _ | bytes _ | boolean _ | display _ => exact False.elim numeric

theorem date_refines (reader : sf.Reader) (input : Slice U8) (body : List U8)
    (opening : input.val.drop reader.at.val = 64#u8 :: body) :
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧
      next.used = reader.used ∧ reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      NumericResult input next
        (StructuredFields.bare ((input.val.drop reader.at.val).map charOf)) result := by
  obtain ⟨result, next, run, used, forward, high, _, correct⟩ :=
    date_refines_with_work reader input body opening
  exact ⟨result, next, run, used, forward, high, correct⟩

/-- On a digit or minus sign, the public Bare Item reader dispatches to the
    translated numeric parser and returns the same result as the RFC parser. -/
theorem number_bare_refines_with_work (reader : sf.Reader) (input : Slice U8) (c : U8) (body : List U8)
    (opening : input.val.drop reader.at.val = c :: body)
    (numeric : charOf c = '-' ∨ StructuredFields.digits (charOf c) = true) :
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧
      next.used = reader.used ∧ reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      (∃ work, NumberScanRun input reader next work) ∧
      NumericResult input next
        (StructuredFields.bare ((input.val.drop reader.at.val).map charOf)) result := by
  have inside : reader.at.val ≤ input.val.length := by
    by_contra! past
    simp [List.drop_eq_nil_of_le (Nat.le_of_lt past)] at opening
  have peek : sf.Reader.peek reader input = .ok c := by
    simp only [peek_from_drop, opening, List.head?_cons, Option.getD_some]
  have choices : c = 45#u8 ∨ c = 48#u8 ∨ c = 49#u8 ∨ c = 50#u8 ∨ c = 51#u8 ∨
      c = 52#u8 ∨ c = 53#u8 ∨ c = 54#u8 ∨ c = 55#u8 ∨ c = 56#u8 ∨ c = 57#u8 := by
    let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
    have checked : ∀ i : Fin 256,
        charOf (octet i) = '-' ∨ StructuredFields.digits (charOf (octet i)) = true →
        octet i = 45#u8 ∨ octet i = 48#u8 ∨ octet i = 49#u8 ∨ octet i = 50#u8 ∨
        octet i = 51#u8 ∨ octet i = 52#u8 ∨ octet i = 53#u8 ∨ octet i = 54#u8 ∨
        octet i = 55#u8 ∨ octet i = 56#u8 ∨ octet i = 57#u8 := by decide +kernel
    let i : Fin 256 := ⟨c.val, by scalar_tac⟩
    have eq : octet i = c := by
      apply UScalar.eq_imp
      simp [octet, i]
    simpa only [eq] using checked i (by simpa only [eq] using numeric)
  have dispatch : sf.Reader.bare reader input = sf.Reader.number reader input :=
    bare_dispatch_number input reader c peek numeric
  have rfcDispatch : StructuredFields.bare ((input.val.drop reader.at.val).map charOf) =
      StructuredFields.number ((input.val.drop reader.at.val).map charOf) := by
    rw [opening, List.map_cons]
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [dispatch, rfcDispatch]
  exact number_refines_with_work reader input inside

theorem number_bare_refines (reader : sf.Reader) (input : Slice U8) (c : U8) (body : List U8)
    (opening : input.val.drop reader.at.val = c :: body)
    (numeric : charOf c = '-' ∨ StructuredFields.digits (charOf c) = true) :
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧
      next.used = reader.used ∧ reader.at.val ≤ next.at.val ∧ next.at.val ≤ input.val.length ∧
      NumericResult input next
        (StructuredFields.bare ((input.val.drop reader.at.val).map charOf)) result := by
  obtain ⟨result, next, run, used, forward, high, _, correct⟩ :=
    number_bare_refines_with_work reader input c body opening numeric
  exact ⟨result, next, run, used, forward, high, correct⟩

private theorem numeric_bind_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = .ok y) : ∃ x, f x = .ok y := by
  cases m with
  | ret x => exact ⟨x, by simpa only [bind_tc_ok] using h⟩
  | vis _ _ | div => simp at h

private theorem numeric_residual_no_string (residual : core.result.Result Never sf.Error)
    (reader next : sf.Reader) (span : sf.Span)
    (run : (do
      let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        sf.Bare (core.convert.FromSame sf.Error) residual
      ok (r, reader)) = .ok (.Ok (.String span), next)) : False := by
  cases residual with
  | Ok never => cases never
  | Err error =>
    obtain ⟨_, converted, rfl⟩ := returns
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
        sf.Bare (core.convert.FromSame sf.Error) error error rfl)
    simp [converted] at run

theorem number_ne_string (reader next : sf.Reader) (input : Slice U8) (span : sf.Span)
    (run : sf.Reader.number reader input = .ok (.Ok (.String span), next)) : False := by
  simp only [sf.Reader.number] at run
  repeat' first
    | solve | exact False.elim (numeric_residual_no_string _ _ _ _ run) | simp at run
    | (obtain ⟨_, run⟩ := numeric_bind_ok run)
    | split at run

theorem date_ne_string (reader next : sf.Reader) (input : Slice U8) (span : sf.Span)
    (run : sf.Reader.date reader input = .ok (.Ok (.String span), next)) : False := by
  simp only [sf.Reader.date] at run
  repeat' first
    | solve | exact False.elim (numeric_residual_no_string _ _ _ _ run) | simp at run
    | (obtain ⟨_, run⟩ := numeric_bind_ok run)
    | split at run

end HttpsigInterface
