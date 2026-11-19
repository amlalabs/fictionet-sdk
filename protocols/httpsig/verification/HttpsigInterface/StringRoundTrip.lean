module

public import HttpsigInterface.String
public import HttpsigInterface.Arena
public import HttpsigInterface.Copy
public import FictionetProtoHttpsig.Groups.sf_serialize_write_bare

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem branch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) =
      .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

/-- RFC 9651 String body octets, including the two escaped characters. -/
def stringEscapeOctet (c : U8) : List U8 :=
  if c = 34#u8 ∨ c = 92#u8 then [92#u8, c] else [c]

private theorem escape_octet (c : U8) :
    (stringEscapeOctet c).map charOf = StructuredFields.stringEscape (charOf c) ∧
    sf.printable c = .ok (StructuredFields.visible (charOf c)) := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256,
      (stringEscapeOctet (octet i)).map charOf = StructuredFields.stringEscape (charOf (octet i)) ∧
      ((octet i >= 32#u8) && (octet i <= 126#u8)) =
        StructuredFields.visible (charOf (octet i)) := by decide +kernel
  let i : Fin 256 := ⟨c.val, by scalar_tac⟩
  have eq : octet i = c := by
    apply UScalar.eq_imp
    simp [octet, i]
  simpa [eq, sf.printable] using checked i

private theorem escape_body (value : List U8) :
    (value.flatMap stringEscapeOctet).map charOf =
      (value.map charOf).flatMap StructuredFields.stringEscape := by
  induction value with
  | nil => rfl
  | cons c rest ih =>
    simp [List.map_append, (escape_octet c).1, ih]

private theorem string_step (wire : Slice U8) (pos : Usize) (c : U8) (rest : List U8)
    (valid : StructuredFields.visible (charOf c) = true)
    (suffix : wire.val.drop pos.val = stringEscapeOctet c ++ rest) :
    ∃ next, sf.payload.string_byte wire pos = .ok (.Ok c, next) ∧
      wire.val.drop next.val = rest ∧ next.val ≤ wire.val.length := by
  have advance (pos : Usize) (x : U8) (tail : List U8)
      (h : wire.val.drop pos.val = x :: tail) :
      ∃ next : Usize, (pos + 1#usize) = Aeneas.Std.Result.ok next ∧
        wire.val.drop next.val = tail ∧ next.val ≤ wire.val.length := by
    have inside : pos.val < wire.val.length := by
      by_contra! past
      simp [List.drop_eq_nil_of_le past] at h
    have cap := Slice.length_ineq wire
    obtain ⟨next, step, position⟩ := returns
      (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = pos.val + 1 := position
    refine ⟨next, step, ?_, by omega⟩
    rw [nextVal]
    exact (List.cons.inj ((List.drop_eq_getElem_cons inside).symm.trans h)).2
  by_cases escaped : c = 34#u8 ∨ c = 92#u8
  · have pair : wire.val.drop pos.val = 92#u8 :: c :: rest := by
      simpa [stringEscapeOctet, escaped] using suffix
    obtain ⟨mid, inc, dropMid, _⟩ := advance pos 92#u8 (c :: rest) pair
    obtain ⟨next, incAgain, dropNext, bound⟩ := advance mid c rest dropMid
    refine ⟨next, ?_, dropNext, bound⟩
    have peekPos := byte_from_drop wire pos
    have peekMid := byte_from_drop wire mid
    simp only [pair, dropMid, List.head?_cons, Option.getD_some] at peekPos peekMid
    simp [sf.payload.string_byte, peekPos, peekMid, sf.printable, bind_ok, inc, incAgain, escaped]
  · have literal : wire.val.drop pos.val = c :: rest := by
      simpa [stringEscapeOctet, escaped] using suffix
    obtain ⟨next, inc, dropNext, bound⟩ := advance pos c rest literal
    refine ⟨next, ?_, dropNext, bound⟩
    have noQuote : c ≠ 34#u8 := fun h => escaped (.inl h)
    have noSlash : c.val ≠ 92 := by
      intro h
      apply escaped
      right
      apply UScalar.eq_imp
      exact h
    have peek := byte_from_drop wire pos
    simp only [literal, List.head?_cons, Option.getD_some] at peek
    simp [sf.payload.string_byte, peek, (escape_octet c).2, valid, bind_ok, inc, noQuote, noSlash]

private theorem emit_string_body (wire : Slice U8) (writer : sf.payload.Writer) (out : Slice U8)
    (value : List U8)
    (finish : sf.payload.emit_string_loop writer out wire (Slice.len wire) =
      .ok (.Ok (), finishWriter, result))
    (valid : (value.map charOf).all StructuredFields.visible = true)
    (pos : Usize) (bounded : pos.val ≤ wire.val.length)
    (suffix : wire.val.drop pos.val = value.flatMap stringEscapeOctet) :
    sf.payload.emit_string_loop writer out wire pos = .ok (.Ok (), finishWriter, result) := by
  induction value generalizing pos with
  | nil =>
    have atEnd : pos = Slice.len wire := by
      apply UScalar.eq_imp
      have empty := congrArg List.length suffix
      simp at empty
      simpa using (show pos.val = wire.val.length by omega)
    simpa [atEnd] using finish
  | cons c rest ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at valid
    have nonempty : wire.val.drop pos.val ≠ [] := by
      simp only [suffix, List.flatMap_cons, stringEscapeOctet]
      split <;> simp
    have inside : pos < Slice.len wire := by
      apply (UScalar.lt_equiv _ _).mpr
      by_contra! past
      exact nonempty (List.drop_eq_nil_of_le (by simpa using past))
    obtain ⟨next, step, tail, nextBound⟩ := string_step wire pos c _ valid.1
      (by simpa only [List.flatMap_cons] using suffix)
    rw [sf.payload.emit_string_loop]
    rw [ite_eq_left inside]
    simp [step, bind_ok, branch_ok, ih valid.2 next nextBound tail]

private theorem emit_string_refines (wire out : Slice U8) (value : List U8)
    (valid : (value.map charOf).all StructuredFields.visible = true)
    (bodyEq : wire.val = value.flatMap stringEscapeOctet)
    (room : wire.val.length + 2 ≤ out.val.length) :
    ∃ stop encoded, sf.payload.emit_string ⟨0#usize⟩ out wire = .ok (.Ok (), stop, encoded) ∧
      stop.at.val = wire.val.length + 2 ∧
      encoded.val = (34#u8 :: wire.val ++ [34#u8]) ++ out.val.drop (wire.val.length + 2) := by
  have opening := write_byte_capacity ⟨0#usize⟩ out 34#u8
  rw [ite_eq_left (by change 0 < out.val.length; omega)] at opening
  obtain ⟨start, opened, pushOpen, startEq, _, openLength, openedEq⟩ := opening
  change start.at.val = 1 at startEq
  have copy := copy_capacity start opened wire (by omega)
  rw [ite_eq_left (by omega)] at copy
  obtain ⟨endBody, copied, copyBody, endBodyEq, _, copyLength, selected⟩ := copy
  have closing := write_byte_capacity endBody copied 34#u8
  rw [ite_eq_left (by omega)] at closing
  obtain ⟨stop, encoded, pushClose, stopEq, _, _, encodedEq⟩ := closing
  have finish : sf.payload.emit_string_loop start opened wire (Slice.len wire) =
      .ok (.Ok (), stop, encoded) := by
    rw [sf.payload.emit_string_loop]
    simp [copyBody, pushClose, bind_ok, branch_ok]
  have validated := emit_string_body wire start opened value finish valid 0#usize
    (by simp) (by simpa using bodyEq)
  refine ⟨stop, encoded, ?_, by omega, ?_⟩
  · simp [sf.payload.emit_string, pushOpen, bind_ok, branch_ok, validated]
  · apply List.ext_getElem?
    intro pos
    rw [encodedEq]
    have stopPos : endBody.at.val = 1 + wire.val.length := by omega
    rw [stopPos]
    cases pos with
    | zero =>
      have diff : 1 + wire.val.length ≠ 0 := by omega
      rw [List.getElem?_set_ne diff, selected]
      simp [startEq, openedEq, List.getElem?_set_self (show 0 < out.val.length by omega)]
    | succ index =>
      by_cases inBody : index < wire.val.length
      · have diff : 1 + wire.val.length ≠ index + 1 := by omega
        rw [List.getElem?_set_ne diff, selected]
        have inside : 1 ≤ index + 1 ∧ index + 1 < 1 + wire.val.length := by omega
        simp [startEq, inside, List.getElem?_append_left, inBody]
      · by_cases endHere : index = wire.val.length
        · subst index
          rw [show wire.val.length + 1 = 1 + wire.val.length by omega,
            List.getElem?_set_self (by omega)]
          simp
        · have diff : 1 + wire.val.length ≠ index + 1 := by omega
          rw [List.getElem?_set_ne diff, selected]
          have outside : ¬ index + 1 < 1 + wire.val.length := by omega
          have dropOffset : wire.val.length + 2 + (index - (wire.val.length + 1)) = index + 1 := by omega
          simp only [List.cons_append, List.append_assoc, List.getElem?_cons_succ]
          rw [List.getElem?_append_right (by omega)]
          have offset : index - wire.val.length = index - (wire.val.length + 1) + 1 := by omega
          rw [offset, List.getElem?_cons_succ, List.nil_append, List.getElem?_drop, dropOffset]
          simp [startEq, outside, openedEq]

/-- A String backed by an in-bounds canonical RFC body, with sufficient
    output space, writes exactly the quoted RFC String and parses back to
    the same encoded body and decoded character sequence. -/
theorem string_roundTrip (input out : Slice U8) (span : sf.Span) (value : List U8)
    (bounds : span.start.val ≤ span.end.val ∧ span.end.val ≤ input.val.length)
    (valid : (value.map charOf).all StructuredFields.visible = true)
    (bodyEq : input.val.slice span.start.val span.end.val = value.flatMap stringEscapeOctet)
    (room : (value.flatMap stringEscapeOctet).length + 2 ≤ out.val.length) :
    let body := value.flatMap stringEscapeOctet
    let size := body.length + 2
    ∃ written encoded next parsedSpan,
      sf.serialize.write_bare input (.String span) out = .ok (.Ok written, encoded) ∧
      written.val = size ∧
      encoded.val = (34#u8 :: body ++ [34#u8]) ++ out.val.drop size ∧
      StructuredFields.serializeBare (.string (value.map charOf)) =
        some ((encoded.val.take size).map charOf) ∧
      sf.Reader.bare ⟨0#usize, 0#usize⟩ encoded = .ok (.Ok (.String parsedSpan), next) ∧
      parsedSpan.start.val = 1 ∧ parsedSpan.end.val = body.length + 1 ∧
      next.at.val = size ∧ next.used = 0#usize ∧
      StructuredFields.parseString ((encoded.val.drop 1).map charOf) =
        some (value.map charOf, (out.val.drop size).map charOf) := by
  dsimp only
  have ofSpan := span_bounds span input
  rw [ite_eq_left bounds] at ofSpan
  obtain ⟨wire, spanRun, slice, _⟩ := ofSpan
  have wireEq := slice.trans bodyEq
  have wireRoom : wire.val.length + 2 ≤ out.val.length := by simpa [wireEq] using room
  obtain ⟨stop, encoded, emit, stopEq, output⟩ := emit_string_refines wire out value valid wireEq wireRoom
  rw [wireEq] at stopEq output
  have escapes := escape_body value
  let body := value.flatMap stringEscapeOctet
  let size := body.length + 2
  let tail := out.val.drop size
  have opening : encoded.val.drop (0#usize).val = 34#u8 :: (body ++ 34#u8 :: tail) := by
    simpa [body, tail, size, List.append_assoc] using output
  have chars : StructuredFields.parseString ((body ++ 34#u8 :: tail).map charOf) =
      some (value.map charOf, tail.map charOf) := by
    simpa only [body, List.map_append, List.map_cons, escapes,
      show charOf 34#u8 = '"' by rfl] using StructuredFields.parseString_roundTrip (value.map charOf)
        (tail.map charOf) valid
  obtain ⟨read, next, parsed, used, readResult⟩ :=
    string_refines ⟨0#usize, 0#usize⟩ encoded _ opening
  rw [chars] at readResult
  obtain ⟨start, finish, readEq, startEq, _, finishEq, readBound, suffix, _⟩ := readResult
  have sizeEq : next.at.val = size := by
    have len := congrArg List.length suffix
    have full := congrArg List.length output
    simp only [List.length_map, List.length_drop, List.length_append, List.length_cons,
      List.length_nil] at len full
    simp only [tail, List.length_drop] at len
    dsimp [size, body] at len ⊢
    omega
  refine ⟨stop.at, encoded, next, ⟨start, finish⟩, ?_, stopEq, output, ?_,
    readEq ▸ parsed, ?_, ?_, sizeEq, used, ?_⟩
  · simp [sf.serialize.write_bare, sf.serialize.emit_bare, spanRun, bind_ok, branch_ok, emit]
  · have wirePrefix : encoded.val.take size = 34#u8 :: body ++ [34#u8] := by
      have length : (34#u8 :: body ++ [34#u8]).length = size := by simp [size]
      rw [output, ← length]
      exact List.take_left
    change StructuredFields.serializeBare (.string (value.map charOf)) =
      some ((encoded.val.take size).map charOf)
    rw [wirePrefix]
    simp [StructuredFields.serializeBare, valid, body, escapes,
      show charOf 34#u8 = '"' by rfl]
  · simpa using startEq
  · change finish.val = body.length + 1
    dsimp [size] at sizeEq
    omega
  · simpa [output, body, tail, size, List.append_assoc] using chars

private theorem quote_slash (c : U8) :
    (charOf c = '"' ↔ c = 34#u8) ∧ (charOf c = '\\' ↔ c = 92#u8) := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256,
      (charOf (octet i) = '"' ↔ octet i = 34#u8) ∧
      (charOf (octet i) = '\\' ↔ octet i = 92#u8) := by decide +kernel
  let i : Fin 256 := ⟨c.val, by scalar_tac⟩
  have eq : octet i = c := by
    apply UScalar.eq_imp
    simp [octet, i]
  simpa [eq] using checked i

private theorem parse_string_canonical (body : List U8) (value tail : List Char)
    (parsed : StructuredFields.parseString (body.map charOf) = some (value, tail)) :
    ∃ octets more : List U8, body = octets.flatMap stringEscapeOctet ++ 34#u8 :: more ∧
      octets.map charOf = value ∧ more.map charOf = tail ∧
      (octets.map charOf).all StructuredFields.visible = true := by
  induction h : body.length using Nat.strongRecOn generalizing body value tail with
  | ind length ih =>
    cases body with
    | nil => simp [StructuredFields.parseString] at parsed
    | cons c rest =>
      have cls := quote_slash c
      by_cases quote : c = 34#u8
      · subst c
        have eq : [] = value ∧ rest.map charOf = tail := by
          simpa [charOf, StructuredFields.parseString] using parsed
        exact ⟨[], rest, rfl, eq.1, eq.2, rfl⟩
      · by_cases slash : c = 92#u8
        · subst c
          cases rest with
          | nil => simp [charOf, StructuredFields.parseString] at parsed
          | cons escaped rest =>
            have slashChar : charOf 92#u8 = '\\' := rfl
            rw [List.map_cons, List.map_cons, slashChar, StructuredFields.parseString.eq_2] at parsed
            have escCls := quote_slash escaped
            by_cases valid : escaped = 34#u8 ∨ escaped = 92#u8
            · have accept : ¬ (charOf escaped ≠ '"' ∧ charOf escaped ≠ '\\') := by
                rcases valid with eq | eq
                · exact fun bad => bad.1 (escCls.1.mpr eq)
                · exact fun bad => bad.2 (escCls.2.mpr eq)
              simp only [Bool.and_eq_true, bne_iff_ne, ite_eq_right accept] at parsed
              cases remainder : StructuredFields.parseString (rest.map charOf) with
              | none => simp [remainder] at parsed
              | some pair =>
                obtain ⟨decoded, suffix⟩ := pair
                have eq : charOf escaped :: decoded = value ∧ suffix = tail := by
                  simpa [remainder] using parsed
                obtain ⟨bytes, more, restEq, chars, moreEq, visible⟩ :=
                  ih rest.length (by simp at h; omega) rest decoded suffix remainder rfl
                have escVisible : StructuredFields.visible (charOf escaped) = true := by
                  rcases valid with rfl | rfl <;> decide
                refine ⟨escaped :: bytes, more, ?_, ?_, moreEq.trans eq.2, ?_⟩
                · simp [List.flatMap_cons, stringEscapeOctet, valid, restEq]
                · simpa [chars] using eq.1
                · simp [escVisible, visible]
            · have noQuote : charOf escaped ≠ '"' := fun eq => valid (.inl (escCls.1.mp eq))
              have noSlash : charOf escaped ≠ '\\' := fun eq => valid (.inr (escCls.2.mp eq))
              simp [noQuote, noSlash] at parsed
        · have noQuote : charOf c ≠ '"' := fun eq => quote (cls.1.mp eq)
          have noSlash : charOf c ≠ '\\' := fun eq => slash (cls.2.mp eq)
          rw [List.map_cons, StructuredFields.parseString.eq_4] at parsed
          · cases visible : StructuredFields.visible (charOf c)
            · simp [visible] at parsed
            · cases remainder : StructuredFields.parseString (rest.map charOf) with
              | none => simp [visible, remainder] at parsed
              | some pair =>
                obtain ⟨decoded, suffix⟩ := pair
                have eq : charOf c :: decoded = value ∧ suffix = tail := by
                  simpa [visible, remainder] using parsed
                obtain ⟨bytes, more, restEq, chars, moreEq, restVisible⟩ :=
                  ih rest.length (by simp at h; omega) rest decoded suffix remainder rfl
                refine ⟨c :: bytes, more, ?_, ?_, moreEq.trans eq.2, ?_⟩
                · simp [List.flatMap_cons, stringEscapeOctet, quote, slash, restEq]
                · simpa [chars] using eq.1
                · simp [visible, restVisible]
          · exact noQuote
          · simp [noSlash]
          · simp [noSlash]

private theorem bind_success {α β : Type} (computation : Aeneas.Std.Result α)
    (continuation : α → Aeneas.Std.Result β) (output : β)
    (run : (do let x ← computation; continuation x) = .ok output) :
    ∃ x, continuation x = .ok output := by
  cases computation with
  | ret x => exact ⟨x, by simpa only [bind_tc_ok] using run⟩
  | vis effect resume => simp at run
  | div => simp at run

private theorem residual_no_string (residual : core.result.Result Never sf.Error)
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

private theorem bare_string_opening (reader : sf.Reader) (input : Slice U8) (span : sf.Span)
    (next : sf.Reader) (run : sf.Reader.bare reader input = .ok (.Ok (.String span), next)) :
    ∃ body, input.val.drop reader.at.val = 34#u8 :: body := by
  have peek := byte_from_drop input reader.at
  have opening : (input.val.drop reader.at.val).head?.getD 0#u8 = 34#u8 := by
    simp only [sf.Reader.bare, sf.Reader.peek, peek, bind_ok] at run
    split at run <;> try assumption
    all_goals
      try simp only [sf.Reader.number, sf.Reader.boolean, sf.Reader.date] at run
      repeat' first
        | solve | exact False.elim (residual_no_string _ _ _ _ run) | simp at run
        | apply bind_success at run
          obtain ⟨_, run⟩ := run
        | split at run
  generalize dropEq : input.val.drop reader.at.val = remaining at opening ⊢
  cases remaining with
  | nil => simp at opening
  | cons first rest =>
    exact ⟨rest, by simpa using opening⟩

/-- Every successful translated String parse selects the unique RFC escaping
    of its decoded octets and consumes the surrounding quotes. -/
theorem parsed_string_canonical (reader : sf.Reader) (input : Slice U8)
    (span : sf.Span) (next : sf.Reader)
    (run : sf.Reader.bare reader input = .ok (.Ok (.String span), next)) :
    ∃ value suffix : List U8, (value.map charOf).all StructuredFields.visible = true ∧
      span.start.val ≤ span.end.val ∧ span.end.val ≤ input.val.length ∧
      input.val.slice span.start.val span.end.val = value.flatMap stringEscapeOctet ∧
      input.val.drop reader.at.val =
        34#u8 :: value.flatMap stringEscapeOctet ++ 34#u8 :: suffix ∧
      input.val.drop next.at.val = suffix ∧ next.used = reader.used := by
  obtain ⟨body, opening⟩ := bare_string_opening reader input span next run
  obtain ⟨result, nextReader, read, used, refined⟩ := string_refines reader input body opening
  rw [run] at read
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
  cases parsed : StructuredFields.parseString (body.map charOf) with
  | none => simp [parsed] at refined
  | some pair =>
    obtain ⟨chars, tail⟩ := pair
    rw [parsed] at refined
    obtain ⟨start, finish, same, startPos, forward, finishPos, bounded, moreChars, _⟩ := refined
    have spanEq := sf.Bare.String.inj (core.result.Result.Ok.inj same)
    subst span
    obtain ⟨value, suffix, bodyEq, _, suffixEq, valid⟩ := parse_string_canonical body chars tail parsed
    have dropStart : input.val.drop start.val = body := by
      rw [startPos, ← List.drop_drop, opening]
      rfl
    have remaining := congrArg List.length (moreChars.trans suffixEq.symm)
    simp only [List.length_map, List.length_drop] at remaining
    have bodyLen := congrArg List.length dropStart
    rw [List.length_drop, bodyEq, List.length_append, List.length_cons] at bodyLen
    let escaped := value.flatMap stringEscapeOctet
    have spanLen : finish.val - start.val = escaped.length := by
      dsimp [escaped]
      omega
    refine ⟨value, suffix, valid, forward, by change finish.val ≤ input.val.length; omega,
      ?_, opening.trans (congrArg (34#u8 :: ·) bodyEq), ?_, used⟩
    · change (input.val.drop start.val).take (finish.val - start.val) = escaped
      rw [dropStart, spanLen, bodyEq]
      exact List.take_left
    · have advance : next.at.val = start.val + escaped.length + 1 := by omega
      rw [advance, Nat.add_assoc, ← List.drop_drop, dropStart, bodyEq]
      change (escaped ++ 34#u8 :: suffix).drop (escaped.length + 1) = suffix
      rw [← List.drop_drop, List.drop_left]
      rfl

/-- The RFC value obtained from a parsed String span agrees with the value
    obtained from the original input, and the span consumes no suffix. -/
theorem parsed_string_span_value (reader : sf.Reader) (input : Slice U8)
    (span : sf.Span) (next : sf.Reader) (value tail : List Char)
    (run : sf.Reader.bare reader input = .ok (.Ok (.String span), next))
    (parsed : StructuredFields.parseString ((input.val.drop (reader.at.val + 1)).map charOf) =
      some (value, tail)) :
    StructuredFields.parseString
      ((input.val.slice span.start.val span.end.val).map charOf ++ ['"']) = some (value, []) ∧
    (input.val.drop next.at.val).map charOf = tail := by
  obtain ⟨bytes, suffix, valid, _, _, slice, opening, remaining, _⟩ :=
    parsed_string_canonical reader input span next run
  have source : StructuredFields.parseString ((input.val.drop (reader.at.val + 1)).map charOf) =
      some (bytes.map charOf, suffix.map charOf) := by
    rw [← List.drop_drop, opening]
    simpa only [List.cons_append, List.drop_one, List.tail_cons, List.map_append, List.map_cons,
      escape_body, show charOf 34#u8 = '"' by rfl] using
      StructuredFields.parseString_roundTrip (bytes.map charOf) (suffix.map charOf) valid
  rw [source, Option.some.injEq, Prod.mk.injEq] at parsed
  obtain ⟨rfl, rfl⟩ := parsed
  rw [slice, escape_body, remaining]
  exact ⟨StructuredFields.parseString_roundTrip (bytes.map charOf) [] valid, rfl⟩

/-- A successful translated String Bare parse can be serialized and parsed
    again with the same RFC String value when the output has room. -/
theorem parsed_string_roundTrip (reader : sf.Reader) (input out : Slice U8)
    (span : sf.Span) (next : sf.Reader)
    (run : sf.Reader.bare reader input = .ok (.Ok (.String span), next))
    (room : span.end.val - span.start.val + 2 ≤ out.val.length) :
    ∃ value written encoded parsedSpan after,
      sf.serialize.write_bare input (.String span) out = .ok (.Ok written, encoded) ∧
      written.val = span.end.val - span.start.val + 2 ∧
      encoded.val.take written.val =
        (input.val.drop reader.at.val).take written.val ∧
      sf.Reader.bare ⟨0#usize, 0#usize⟩ encoded = .ok (.Ok (.String parsedSpan), after) ∧
      after.at = written ∧ after.used = 0#usize ∧
      StructuredFields.parseString ((input.val.drop (reader.at.val + 1)).map charOf) =
        some (value, (input.val.drop next.at.val).map charOf) ∧
      StructuredFields.parseString ((encoded.val.drop 1).map charOf) =
        some (value, (out.val.drop written.val).map charOf) := by
  obtain ⟨value, suffix, valid, ordered, bounds, slice, opening, tail, _⟩ :=
    parsed_string_canonical reader input span next run
  have bodyLen : (value.flatMap stringEscapeOctet).length = span.end.val - span.start.val := by
    rw [← slice, List.slice_length, Nat.min_eq_right (by omega)]
  obtain ⟨written, encoded, after, parsedSpan, write, writtenEq, output, _, read, _, _, atEq, used,
    parsedAgain⟩ := string_roundTrip input out span value ⟨ordered, bounds⟩ valid slice
      (by simpa only [bodyLen] using room)
  rw [bodyLen] at writtenEq
  refine ⟨value.map charOf, written, encoded, parsedSpan, after, write, writtenEq, ?_, read,
    ?_, used, ?_, ?_⟩
  · let wire := 34#u8 :: value.flatMap stringEscapeOctet ++ [34#u8]
    have len : wire.length = written.val := by simp [wire, bodyLen, writtenEq]
    have orig : input.val.drop reader.at.val = wire ++ suffix := by
      simpa [wire, List.append_assoc] using opening
    rw [output, orig, ← len]
    change (wire ++ _).take wire.length = (wire ++ suffix).take wire.length
    simp only [List.take_left]
  · apply UScalar.eq_imp
    rw [writtenEq, ← bodyLen]
    exact atEq
  · rw [tail, ← List.drop_drop, opening]
    simpa only [List.cons_append, List.drop_one, List.tail_cons, List.map_append, List.map_cons, escape_body,
      show charOf 34#u8 = '"' by rfl] using
      StructuredFields.parseString_roundTrip (value.map charOf) (suffix.map charOf) valid
  · simpa only [writtenEq, bodyLen] using parsedAgain

end HttpsigInterface
