module

public import HttpsigProofs.Lemmas.StringRoundTrip
public import HttpsigProofs.Top.FieldRfc
public import FictionetProtoHttpsig.Groups.sf_payload_decode_string_loop
import all HttpsigProofs.Lemmas.StringRoundTrip
import all FictionetProtoHttpsig.Groups.sf_payload_decode_payload
import all FictionetProtoHttpsig.Groups.sf_payload_decode_string_loop
import all FictionetProtoHttpsig.Groups.sf_payload_string_byte
import all FictionetProtoHttpsig.Groups.sf_printable

@[expose] public section

/-! # The String payload decoder against RFC 9651 §4.2.5

`sf::payload::decode_payload` on a String's content (the octets between its
quotes) returns the characters the RFC's `StructuredFields.parseString`
reads from that content and its closing quote, and refuses with `Syntax`
whatever that parser does not read as one whole String. -/

namespace HttpsigInterface

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

private theorem decode_branch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) = .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

private theorem decode_branch_syntax {α : Type} :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err sf.Error.Syntax) =
      .ok (.Break (.Err sf.Error.Syntax)) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := α) sf.Error.Syntax)
  exact run

private theorem decode_residual :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Usize (core.convert.FromSame sf.Error) (.Err .Syntax) = .ok (.Err .Syntax) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      Usize (core.convert.FromSame sf.Error) .Syntax .Syntax rfl)
  exact run

private theorem decode_done (wire out : Slice U8) (writer : sf.payload.Writer) (pos : Usize)
    (atEnd : pos.val = wire.val.length) :
    sf.payload.decode_string_loop wire out writer pos = .ok (.Ok writer.at, out) := by
  have stop : ¬ pos < Slice.len wire := by scalar_tac
  rw [sf.payload.decode_string_loop]
  simp [stop]

private theorem next_drop (wire : Slice U8) (pos : Usize) (c : U8) (rest : List U8)
    (split : wire.val.drop pos.val = c :: rest) :
    ∃ next : Usize, (pos + 1#usize) = Aeneas.Std.Result.ok next ∧ next.val = pos.val + 1 ∧
      wire.val.drop next.val = rest := by
  have inside : pos.val < wire.val.length := by
    by_contra! past
    simp [List.drop_eq_nil_of_le past] at split
  obtain ⟨next, step, position⟩ := returns
    (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  have nextVal : next.val = pos.val + 1 := position
  refine ⟨next, step, nextVal, ?_⟩
  rw [nextVal]
  exact (List.cons.inj ((List.drop_eq_getElem_cons inside).symm.trans split)).2

/-- On content the RFC reads as a String, the loop runs to the end. -/
private theorem string_decode_runs (wire : Slice U8) (octets : List U8) :
    ∀ (out : Slice U8) (writer : sf.payload.Writer) (pos : Usize),
      wire.val.drop pos.val = octets.flatMap stringEscapeOctet →
      (octets.map charOf).all StructuredFields.visible = true →
      pos.val ≤ wire.val.length → writer.at.val + octets.length ≤ out.val.length →
      ∃ count result, sf.payload.decode_string_loop wire out writer pos = .ok (.Ok count, result) := by
  induction octets with
  | nil =>
    intro out writer pos dropped _ bound _
    have atEnd : pos.val = wire.val.length := by
      simp at dropped
      omega
    exact ⟨_, _, decode_done wire out writer pos atEnd⟩
  | cons o rest ih =>
    intro out writer pos dropped visible bound room
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at visible
    obtain ⟨next, step, restDrop, nextBound⟩ :=
      string_step wire pos o (rest.flatMap stringEscapeOctet) visible.1
        (by rw [dropped, List.flatMap_cons])
    have inside : pos.val < wire.val.length := by
      by_contra! past
      rw [List.drop_eq_nil_of_le past, List.flatMap_cons] at dropped
      have := congrArg List.length dropped
      simp [stringEscapeOctet] at this
      split at this <;> simp at this
    have more : pos < Slice.len wire := by scalar_tac
    simp only [List.length_cons] at room
    obtain ⟨w1, o1, push, cursor, layout⟩ := push_output writer out o (by omega)
    obtain ⟨count, result, run⟩ := ih o1 w1 next restDrop visible.2 nextBound
      (by rw [cursor, layout.1]; omega)
    refine ⟨count, result, ?_⟩
    rw [sf.payload.decode_string_loop]
    simp [more, step, decode_branch_ok, push, run]

/-- Every run of the loop either reads a String body to its end or refuses with
    `Syntax`, given room for one output octet per input octet. -/
private theorem string_decode_cases (wire : Slice U8) (n : Nat) :
    ∀ (out : Slice U8) (writer : sf.payload.Writer) (pos : Usize),
      wire.val.length - pos.val ≤ n → pos.val ≤ wire.val.length →
      writer.at.val + (wire.val.length - pos.val) ≤ out.val.length →
      (∃ count result octets,
        sf.payload.decode_string_loop wire out writer pos = .ok (.Ok count, result) ∧
        wire.val.drop pos.val = octets.flatMap stringEscapeOctet ∧
        (octets.map charOf).all StructuredFields.visible = true ∧
        count.val = writer.at.val + octets.length ∧ OutputAt out result writer.at.val octets) ∨
      (∃ result, sf.payload.decode_string_loop wire out writer pos = .ok (.Err .Syntax, result)) := by
  induction n with
  | zero =>
    intro out writer pos remaining bound _
    have atEnd : pos.val = wire.val.length := by omega
    refine .inl ⟨writer.at, out, [], decode_done wire out writer pos atEnd, ?_, rfl, by simp,
      outputAt_empty _ _⟩
    simp [atEnd]
  | succ n ih =>
    intro out writer pos remaining bound room
    by_cases atEnd : pos.val = wire.val.length
    · refine .inl ⟨writer.at, out, [], decode_done wire out writer pos atEnd, ?_, rfl, by simp,
        outputAt_empty _ _⟩
      simp [atEnd]
    have inside : pos.val < wire.val.length := by omega
    have more : pos < Slice.len wire := by scalar_tac
    obtain ⟨c, rest, split⟩ : ∃ c rest, wire.val.drop pos.val = c :: rest :=
      ⟨_, _, List.drop_eq_getElem_cons inside⟩
    have peek := byte_from_drop wire pos
    simp only [split, List.head?_cons, Option.getD_some] at peek
    have printable := (escape_octet c).2
    obtain ⟨mid, step, midVal, midDrop⟩ := next_drop wire pos c rest split
    by_cases visible : StructuredFields.visible (charOf c) = true
    · by_cases quote : c = 34#u8
      · subst quote
        refine .inr ⟨out, ?_⟩
        rw [sf.payload.decode_string_loop]
        simp [more, sf.payload.string_byte, peek, sf.printable, decode_branch_syntax, decode_residual]
      · by_cases slash : c = 92#u8
        · subst slash
          have peekMid := byte_from_drop wire mid
          rw [midDrop] at peekMid
          by_cases good : rest.head?.getD 0#u8 = 34#u8 ∨ rest.head?.getD 0#u8 = 92#u8
          · obtain ⟨e, rest2, restSplit⟩ : ∃ e rest2, rest = e :: rest2 := by
              cases rest with
              | nil => simp at good
              | cons e rest2 => exact ⟨e, rest2, rfl⟩
            subst restSplit
            simp only [List.head?_cons, Option.getD_some] at good peekMid
            obtain ⟨mid2, step2, mid2Val, mid2Drop⟩ := next_drop wire mid e rest2 midDrop
            have eVisible : StructuredFields.visible (charOf e) = true := by
              rcases good with rfl | rfl <;> decide
            have long : 2 ≤ wire.val.length - pos.val := by
              have := congrArg List.length split
              simp at this
              omega
            obtain ⟨w1, o1, push, cursor, layout1⟩ := push_output writer out e (by omega)
            have recursive := ih o1 w1 mid2 (by omega) (by rw [mid2Val, midVal]; omega)
              (by rw [layout1.1, cursor, mid2Val, midVal]; omega)
            have byteRun : sf.payload.string_byte wire pos = .ok (.Ok e, mid2) := by
              simp [sf.payload.string_byte, peek, sf.printable, step, peekMid, good, step2]
            rcases recursive with ⟨count, result, octets, run, dropped, allVisible, counted, layout⟩ |
                ⟨result, run⟩
            · refine .inl ⟨count, result, e :: octets, ?_, ?_, ?_, ?_, ?_⟩
              · rw [sf.payload.decode_string_loop]
                simp [more, byteRun, decode_branch_ok, push, run]
              · rw [split, List.flatMap_cons, ← mid2Drop, dropped]
                simp [stringEscapeOctet, good]
              · simp [eVisible, allVisible]
              · rw [counted, cursor]
                simp
                omega
              · exact outputAt_prepend out o1 result writer.at.val e octets layout1
                  (by rw [← cursor]; exact layout)
            · refine .inr ⟨result, ?_⟩
              rw [sf.payload.decode_string_loop]
              simp [more, byteRun, decode_branch_ok, push, run]
          · refine .inr ⟨out, ?_⟩
            rw [sf.payload.decode_string_loop]
            simp only [not_or] at good
            simp [more, sf.payload.string_byte, peek, sf.printable, step, peekMid, good,
              decode_branch_syntax, decode_residual]
        · obtain ⟨w1, o1, push, cursor, layout1⟩ := push_output writer out c (by omega)
          have recursive := ih o1 w1 mid (by omega) (by omega) (by rw [layout1.1, cursor, midVal]; omega)
          have slashVal : c.val ≠ 92 := fun h => slash (by apply UScalar.eq_imp; exact h)
          have byteRun : sf.payload.string_byte wire pos = .ok (.Ok c, mid) := by
            simp [sf.payload.string_byte, peek, printable, visible, quote, slashVal, step]
          rcases recursive with ⟨count, result, octets, run, dropped, allVisible, counted, layout⟩ |
              ⟨result, run⟩
          · refine .inl ⟨count, result, c :: octets, ?_, ?_, ?_, ?_, ?_⟩
            · rw [sf.payload.decode_string_loop]
              simp [more, byteRun, decode_branch_ok, push, run]
            · rw [split, List.flatMap_cons, ← midDrop, dropped]
              simp [stringEscapeOctet, quote, slash]
            · simp [visible, allVisible]
            · rw [counted, cursor]
              simp
              omega
            · exact outputAt_prepend out o1 result writer.at.val c octets layout1
                (by rw [← cursor]; exact layout)
          · refine .inr ⟨result, ?_⟩
            rw [sf.payload.decode_string_loop]
            simp [more, byteRun, decode_branch_ok, push, run]
    · have hidden : StructuredFields.visible (charOf c) = false := by simpa using visible
      refine .inr ⟨out, ?_⟩
      rw [sf.payload.decode_string_loop]
      simp [more, sf.payload.string_byte, peek, printable, hidden, decode_branch_syntax, decode_residual]

private theorem canonical_content (content : List U8) (value : List Char)
    (parsed : StructuredFields.parseString (content.map charOf ++ ['"']) = some (value, [])) :
    ∃ octets : List U8, content = octets.flatMap stringEscapeOctet ∧ octets.map charOf = value ∧
      (octets.map charOf).all StructuredFields.visible = true := by
  have closed : content.map charOf ++ ['"'] = (content ++ [34#u8]).map charOf := by simp; rfl
  rw [closed] at parsed
  obtain ⟨octets, more, body, chars, tail, visible⟩ := parse_string_canonical _ value [] parsed
  have noMore : more = [] := by simpa using tail
  subst noMore
  refine ⟨octets, ?_, chars, visible⟩
  exact List.append_cancel_right body

private theorem escaped_length (octets : List U8) :
    octets.length ≤ (octets.flatMap stringEscapeOctet).length := by
  induction octets with
  | nil => simp
  | cons o rest ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : 1 ≤ (stringEscapeOctet o).length := by
      unfold stringEscapeOctet
      split <;> simp
    omega

/-- The public payload decoder on the content of a String (the octets
    between its quotes) returns the characters RFC 9651 §4.2.5 reads from
    that content and the closing quote, writing them at the start of the
    output and leaving the rest as it was; it refuses with `Syntax` exactly
    the content the RFC does not read as one whole String. The output has
    room for one octet per content octet. -/
theorem string_decode_rfc (input out : Slice U8) (span : sf.Span)
    (ordered : span.start.val ≤ span.end.val) (inside : span.end.val ≤ input.val.length)
    (room : span.end.val - span.start.val ≤ out.val.length) :
    match StructuredFields.parseString ((((input.val.drop span.start.val).take
        (span.end.val - span.start.val)).map fun b => Char.ofNat b.val) ++ ['"']) with
    | some (value, []) =>
      ∃ count after, sf.payload.decode_payload input (.String span) out = .ok (.Ok count, after) ∧
        after.val.length = out.val.length ∧
        (after.val.take count.val).map (fun b => Char.ofNat b.val) = value ∧
        after.val.drop count.val = out.val.drop count.val
    | _ => ∃ after, sf.payload.decode_payload input (.String span) out = .ok (.Err .Syntax, after) := by
  have access := span_bounds span input
  rw [ite_eq_left (And.intro ordered inside)] at access
  obtain ⟨encoded, sliced, content, size⟩ := access
  have decodes : ∀ r, sf.payload.decode_string encoded out = r →
      sf.payload.decode_payload input (.String span) out = r := by
    intro r run
    rw [← run]
    simp [sf.payload.decode_payload, sliced, decode_branch_ok]
  have contentEq : ((input.val.drop span.start.val).take (span.end.val - span.start.val)).map
      (fun b => Char.ofNat b.val) = encoded.val.map charOf := by
    rw [content]
    rfl
  rw [contentEq]
  have zero : (0#usize : Usize).val = 0 := rfl
  have cases := string_decode_cases encoded encoded.val.length out ⟨0#usize⟩ 0#usize
    (by omega) (by omega) (by rw [zero]; omega)
  rw [zero, List.drop_zero] at cases
  split
  · rename_i value parsed
    rcases cases with ⟨count, result, found, run, dropped, visible, counted, layout⟩ | ⟨result, run⟩
    · have reparse : StructuredFields.parseString (encoded.val.map charOf ++ ['"']) =
          some (found.map charOf, []) := by
        rw [dropped, escape_body]
        exact StructuredFields.parseString_roundTrip _ _ visible
      rw [parsed] at reparse
      have valueEq : value = found.map charOf := (Prod.mk.inj (Option.some.inj reparse)).1
      have flat := outputAt_zero out result _ layout
      refine ⟨count, result, decodes _ run, layout.1, ?_, ?_⟩
      · change (result.val.take count.val).map charOf = value
        rw [flat, counted, Nat.zero_add, List.take_left, valueEq]
      · rw [flat, counted, Nat.zero_add, List.drop_left]
    · obtain ⟨octets, canonical, _, visible⟩ := canonical_content encoded.val value parsed
      obtain ⟨count, final, ok⟩ := string_decode_runs encoded octets out ⟨0#usize⟩ 0#usize
        (by rw [zero, List.drop_zero]; exact canonical) visible (by omega)
        (by
          have shorter := escaped_length octets
          rw [← canonical] at shorter
          change 0 + _ ≤ _
          omega)
      rw [run] at ok
      simp at ok
  · rename_i refused
    rcases cases with ⟨count, result, found, run, dropped, visible, _, _⟩ | ⟨result, run⟩
    · exfalso
      apply refused (found.map charOf)
      rw [dropped, escape_body]
      exact StructuredFields.parseString_roundTrip _ _ visible
    · exact ⟨result, decodes _ run⟩

end HttpsigInterface
