module

public import HttpsigProofs.Lemmas.DisplayDecode
public import HttpsigProofs.Top.FieldRfc
public import FictionetProtoHttpsig.Groups.sf_payload_decode_display_loop
import all HttpsigProofs.Lemmas.DisplayDecode
import all HttpsigProofs.Lemmas.DisplayString
import all FictionetProtoHttpsig.Groups.sf_payload_Utf8
import all FictionetProtoHttpsig.Groups.sf_payload_Utf8_new
import all FictionetProtoHttpsig.Groups.sf_payload_decode_display_loop
import all FictionetProtoHttpsig.Groups.sf_payload_decode_payload

@[expose] public section

/-! # The Display String payload decoder against RFC 9651 §4.2.10

`sf::payload::decode_payload` on a Display String's content (the octets
between `%"` and the closing quote) returns the octets the RFC's
`StructuredFields.parseDisplay` reads from that content and the closing
quote when they are UTF-8, and refuses with `Syntax` exactly where the RFC
fails: the parser refuses, or the octets are not UTF-8. -/

namespace HttpsigInterface

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

private theorem dbranch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) = .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

private theorem dbranch_syntax {α : Type} :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err sf.Error.Syntax) =
      .ok (.Break (.Err sf.Error.Syntax)) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := α) sf.Error.Syntax)
  exact run

private theorem dresidual :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Usize (core.convert.FromSame sf.Error) (.Err .Syntax) = .ok (.Err .Syntax) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      Usize (core.convert.FromSame sf.Error) .Syntax .Syntax rfl)
  exact run

private theorem finish_cases (state : sf.payload.Utf8) :
    sf.payload.Utf8.finish state = .ok (.Ok ()) ∨ sf.payload.Utf8.finish state = .ok (.Err .Syntax) := by
  unfold sf.payload.Utf8.finish
  split
  · exact .inl rfl
  · exact .inr rfl

/-- One step of the RFC parser on content whose first octet decodes. -/
private theorem parse_step (wire : List Char) (v : Nat) (tail : List Char)
    (read : byteResult wire = some (v, tail)) :
    StructuredFields.parseDisplay (wire ++ ['"']) =
      (StructuredFields.parseDisplay (tail ++ ['"'])).bind
        (fun (body, suffix) => some (UInt8.ofNat v :: body, suffix)) := by
  have noQuote : (wire ++ ['"']).head? ≠ some '"' := by
    cases wire with
    | nil => simp [byteResult] at read
    | cons c rest =>
      intro quote
      have eq : c = '"' := Option.some.inj quote
      subst c
      simp [byteResult] at read
  rw [parse_display_step _ noQuote, display_byte_final_quote, read]
  rfl

/-- On content whose first octet does not decode, the RFC parser does not
    read one whole Display String. -/
private theorem parse_stuck (wire : List Char) (nonempty : wire ≠ [])
    (read : byteResult wire = none) (value : List UInt8) :
    StructuredFields.parseDisplay (wire ++ ['"']) ≠ some (value, []) := by
  cases wire with
  | nil => exact absurd rfl nonempty
  | cons c rest =>
    by_cases quote : c = '"'
    · subst c
      simp [StructuredFields.parseDisplay]
    · have noQuote : (c :: rest ++ ['"']).head? ≠ some '"' := by simpa using quote
      rw [parse_display_step _ noQuote, display_byte_final_quote, read]
      simp

private theorem decode_display_cases (bytes : Slice U8) (n : Nat) :
    ∀ (output : Slice U8) (writer : sf.payload.Writer) (cursor : Usize) (state : sf.payload.Utf8),
      bytes.val.length - cursor.val ≤ n → cursor.val ≤ bytes.val.length →
      writer.at.val + (bytes.val.length - cursor.val) ≤ output.val.length →
      (∃ count result value octets,
        sf.payload.decode_display_loop bytes output writer cursor state = .ok (.Ok count, result) ∧
        StructuredFields.parseDisplay ((bytes.val.drop cursor.val).map charOf ++ ['"']) = some (value, []) ∧
        DisplayUtf8Valid state value ∧ octets.map (fun b => UInt8.ofNat b.val) = value ∧
        count.val = writer.at.val + octets.length ∧ OutputAt output result writer.at.val octets) ∨
      (∃ result, sf.payload.decode_display_loop bytes output writer cursor state = .ok (.Err .Syntax, result) ∧
        ∀ value, StructuredFields.parseDisplay ((bytes.val.drop cursor.val).map charOf ++ ['"']) =
          some (value, []) → ¬ DisplayUtf8Valid state value) := by
  have atEnd (output : Slice U8) (writer : sf.payload.Writer) (cursor : Usize) (state : sf.payload.Utf8)
      (done : cursor.val = bytes.val.length) :
      (∃ count result value octets,
        sf.payload.decode_display_loop bytes output writer cursor state = .ok (.Ok count, result) ∧
        StructuredFields.parseDisplay ((bytes.val.drop cursor.val).map charOf ++ ['"']) = some (value, []) ∧
        DisplayUtf8Valid state value ∧ octets.map (fun b => UInt8.ofNat b.val) = value ∧
        count.val = writer.at.val + octets.length ∧ OutputAt output result writer.at.val octets) ∨
      (∃ result, sf.payload.decode_display_loop bytes output writer cursor state = .ok (.Err .Syntax, result) ∧
        ∀ value, StructuredFields.parseDisplay ((bytes.val.drop cursor.val).map charOf ++ ['"']) =
          some (value, []) → ¬ DisplayUtf8Valid state value) := by
    have stop : ¬ cursor < Slice.len bytes := by scalar_tac
    have dropped : bytes.val.drop cursor.val = [] := by simp [done]
    rw [dropped]
    rcases finish_cases state with finished | failed
    · refine .inl ⟨writer.at, output, [], [], ?_, rfl, finished, rfl, rfl, outputAt_empty _ _⟩
      rw [sf.payload.decode_display_loop]
      simp [stop, finished, dbranch_ok]
    · refine .inr ⟨output, ?_, ?_⟩
      · rw [sf.payload.decode_display_loop]
        simp [stop, failed, dbranch_syntax, dresidual]
      · intro value parsed valid
        have empty : value = [] := by
          have := parsed.symm
          simp [StructuredFields.parseDisplay] at this
          exact this
        subst empty
        have done : sf.payload.Utf8.finish state = .ok (.Ok ()) := valid
        rw [failed] at done
        simp at done
  induction n with
  | zero =>
    intro output writer cursor state remaining bound _
    exact atEnd output writer cursor state (by omega)
  | succ n ih =>
    intro output writer cursor state remaining bound room
    by_cases finished : cursor.val = bytes.val.length
    · exact atEnd output writer cursor state finished
    have inside : cursor.val < bytes.val.length := by omega
    have more : cursor < Slice.len bytes := by scalar_tac
    have nonempty : (bytes.val.drop cursor.val).map charOf ≠ [] := by
      intro empty
      exact (Nat.not_le_of_gt inside) (List.drop_eq_nil_iff.mp (List.map_eq_nil_iff.mp empty))
    obtain ⟨result, next, read, _, nextBound, related⟩ :=
      display_byte_refines bytes cursor (bytes.val.drop cursor.val) rfl bound
    cases decoded : byteResult ((bytes.val.drop cursor.val).map charOf) with
    | none =>
      rw [decoded] at related
      have refused : result = .Err .Syntax := related
      subst refused
      refine .inr ⟨output, ?_, fun value parsed _ => parse_stuck _ nonempty decoded value parsed⟩
      rw [sf.payload.decode_display_loop]
      simp [more, read, dbranch_syntax, dresidual]
    | some pair =>
      obtain ⟨v, tail⟩ := pair
      rw [decoded] at related
      obtain ⟨c, rfl, cVal, advanced, tailEq⟩ := related
      have step := parse_step _ v tail decoded
      have octet : displayOctet ⟨(UInt8.ofNat v).toNat, (UInt8.ofNat v).toNat_lt⟩ = c := by
        rw [← cVal]
        exact octet_roundTrip c
      rcases utf8_advance_total state c with ⟨state', advances⟩ | rejected
      · obtain ⟨w1, o1, push, cursorAt, layout1⟩ := push_output writer output c (by omega)
        have recursive := ih o1 w1 next state' (by omega) nextBound
          (by rw [layout1.1, cursorAt]; omega)
        rw [tailEq] at recursive
        rcases recursive with ⟨count, final, value, octets, run, parsed, valid, chars, counted, layout⟩ |
            ⟨final, run, refused⟩
        · refine .inl ⟨count, final, UInt8.ofNat v :: value, c :: octets, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [sf.payload.decode_display_loop]
            simp [more, read, dbranch_ok, advances, push, run]
          · rw [step, parsed]
            rfl
          · exact ⟨state', by rw [octet]; exact advances, valid⟩
          · simp [chars, cVal]
          · rw [counted, cursorAt]
            simp
            omega
          · exact outputAt_prepend output o1 final writer.at.val c octets layout1
              (by rw [← cursorAt]; exact layout)
        · refine .inr ⟨final, ?_, ?_⟩
          · rw [sf.payload.decode_display_loop]
            simp [more, read, dbranch_ok, advances, push, run]
          · intro value parsed valid
            rw [step] at parsed
            cases rest : StructuredFields.parseDisplay (tail ++ ['"']) with
            | none => simp [rest] at parsed
            | some pair =>
              obtain ⟨body, suffix⟩ := pair
              rw [rest] at parsed
              have parts : (UInt8.ofNat v :: body, suffix) = (value, []) := Option.some.inj parsed
              obtain ⟨valueEq, suffixEq⟩ := Prod.mk.inj parts
              subst suffixEq
              subst valueEq
              obtain ⟨other, otherAdvance, otherValid⟩ := valid
              rw [octet, advances] at otherAdvance
              have same : state' = other := (Prod.mk.inj (Result.ok_injective otherAdvance)).2
              subst same
              exact refused body rest otherValid
      · refine .inr ⟨output, ?_, ?_⟩
        · rw [sf.payload.decode_display_loop]
          simp [more, read, dbranch_ok, rejected, dbranch_syntax, dresidual]
        · intro value parsed valid
          rw [step] at parsed
          cases rest : StructuredFields.parseDisplay (tail ++ ['"']) with
          | none => simp [rest] at parsed
          | some pair =>
            obtain ⟨body, suffix⟩ := pair
            rw [rest] at parsed
            have parts : (UInt8.ofNat v :: body, suffix) = (value, []) := Option.some.inj parsed
            obtain ⟨valueEq, _⟩ := Prod.mk.inj parts
            subst valueEq
            obtain ⟨other, otherAdvance, _⟩ := valid
            rw [octet, rejected] at otherAdvance
            simp at otherAdvance

/-- The public payload decoder on the content of a Display String returns
    the octets RFC 9651 §4.2.10 reads from that content and the closing
    quote when they are UTF-8, writing them at the start of the output and
    leaving the rest as it was; it refuses with `Syntax` exactly where the
    RFC fails, the parser refusing or the octets not being UTF-8. The
    output has room for one octet per content octet. -/
theorem display_decode_rfc (input out : Slice U8) (span : sf.Span)
    (ordered : span.start.val ≤ span.end.val) (inside : span.end.val ≤ input.val.length)
    (room : span.end.val - span.start.val ≤ out.val.length) :
    match StructuredFields.parseDisplay ((((input.val.drop span.start.val).take
        (span.end.val - span.start.val)).map fun b => Char.ofNat b.val) ++ ['"']) with
    | some (bytes, []) =>
      match String.fromUTF8? bytes.toByteArray with
      | some _ =>
        ∃ count after, sf.payload.decode_payload input (.Display span) out = .ok (.Ok count, after) ∧
          after.val.length = out.val.length ∧
          (after.val.take count.val).map (fun b => UInt8.ofNat b.val) = bytes ∧
          after.val.drop count.val = out.val.drop count.val
      | none => ∃ after, sf.payload.decode_payload input (.Display span) out = .ok (.Err .Syntax, after)
    | _ => ∃ after, sf.payload.decode_payload input (.Display span) out = .ok (.Err .Syntax, after) := by
  have access := span_bounds span input
  rw [ite_eq_left (And.intro ordered inside)] at access
  obtain ⟨encoded, sliced, content, size⟩ := access
  have decodes : ∀ r, sf.payload.decode_display_loop encoded out ⟨0#usize⟩ 0#usize ⟨0#u8, 128#u8, 191#u8⟩ = r →
      sf.payload.decode_payload input (.Display span) out = r := by
    intro r run
    rw [← run]
    simp [sf.payload.decode_payload, sliced, dbranch_ok, sf.payload.decode_display, sf.payload.Utf8.new]
  have contentEq : ((input.val.drop span.start.val).take (span.end.val - span.start.val)).map
      (fun b => Char.ofNat b.val) = encoded.val.map charOf := by
    rw [content]
    rfl
  rw [contentEq]
  have zero : (0#usize : Usize).val = 0 := rfl
  have zeroAt : (⟨0#usize⟩ : sf.payload.Writer).at.val = 0 := rfl
  have cases := decode_display_cases encoded encoded.val.length out ⟨0#usize⟩ 0#usize
    ⟨0#u8, 128#u8, 191#u8⟩ (by omega) (by omega) (by rw [zeroAt]; omega)
  rw [zero, List.drop_zero] at cases
  split
  · rename_i bytes parsed
    split
    · rename_i s utf8
      rcases cases with ⟨count, result, value, octets, run, reparsed, _, chars, counted, layout⟩ |
          ⟨result, run, refused⟩
      · rw [parsed] at reparsed
        have valueEq : bytes = value := (Prod.mk.inj (Option.some.inj reparsed)).1
        have flat := outputAt_zero out result _ layout
        refine ⟨count, result, decodes _ run, layout.1, ?_, ?_⟩
        · rw [flat, counted, Nat.zero_add, List.take_left, chars, valueEq]
        · rw [flat, counted, Nat.zero_add, List.drop_left]
      · exfalso
        exact refused bytes parsed ((displayUtf8Valid_iff_fromUTF8 bytes).mpr (by rw [utf8]; rfl))
    · rename_i utf8
      rcases cases with ⟨count, result, value, octets, run, reparsed, valid, _, _, _⟩ | ⟨result, run, _⟩
      · exfalso
        rw [parsed] at reparsed
        have valueEq : bytes = value := (Prod.mk.inj (Option.some.inj reparsed)).1
        subst valueEq
        have some := (displayUtf8Valid_iff_fromUTF8 bytes).mp valid
        rw [utf8] at some
        simp at some
      · exact ⟨result, decodes _ run⟩
  · rename_i refusedParse
    rcases cases with ⟨count, result, value, octets, run, reparsed, _, _, _, _⟩ | ⟨result, run, _⟩
    · exact absurd reparsed (refusedParse value)
    · exact ⟨result, decodes _ run⟩

end HttpsigInterface
