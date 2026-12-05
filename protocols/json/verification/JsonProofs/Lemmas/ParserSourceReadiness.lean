module

public import JsonProofs.Lemmas.LexedSource
public import JsonProofs.Lemmas.CanonicalWireTrace
import all JsonProofs.Lemmas.StringChunks
import all JsonProofs.Lemmas.StringUtf8Body
import all JsonProofs.Lemmas.CanonicalLiteralRoot
import all JsonProofs.Lemmas.CanonicalWireTrace

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- A successful independent UTF-8 read identifies the complete original
byte sequence, including the spelling of all JSON escapes. -/
theorem utf8_source {input : Slice U8} {text : String}
    (accepted : String.fromUTF8? (inputByteArray input) = some text) :
    sourceSuffix input 0#usize = wireBytes text.toList := by
  unfold String.fromUTF8? at accepted
  split at accepted
  · have same := Option.some.inj accepted
    have bytes := congrArg String.toByteArray same
    rw [← String.utf8Encode_toList (b := text)] at bytes
    change (sourceSuffix input 0#usize).toByteArray = (wireBytes text.toList).toByteArray at bytes
    simpa only [List.toList_data_toByteArray] using congrArg (fun data : ByteArray => data.data.toList) bytes
  · contradiction

/-- The independent UTF-8 source suffix determines the bytes visible to
the translated cursor. -/
theorem source_octets {input : Slice U8} {start : Usize} {source : List Char}
    (wire : sourceSuffix input start = wireBytes source) :
    input.val.drop start.val = stringSourceOctets source := by
  apply List.map_injective_iff.mpr u8_utf8Octet_injective
  change (input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val) = wireBytes source at wire
  rw [wire]
  exact (encoded_body_chars source).symm

/-- Given the exact whitespace interval, the translated skip returns its
end. Canonical mode requires the interval to be empty. -/
theorem skip_interval_ready {input : Slice U8} {start : Usize} {mode : Spelling} {ending : Nat}
    (forward : start.val ≤ ending)
    (spaces : ∀ position, start.val ≤ position → position < ending → WhitespaceAt input position)
    (stop : ¬ WhitespaceAt input ending)
    (canonical : mode = .Canonical → ending = start.val) :
    ∃ next, parse.skip input start mode = ok (.Ok next) ∧ next.val = ending := by
  obtain ⟨result, computed, facts⟩ := ok_value (skip_spec input start mode)
  cases result with
  | Err _ =>
    have same := canonical facts.2.1
    rw [same] at stop
    exact (stop facts.2.2).elim
  | Ok next =>
    obtain ⟨later, _, skipped, nextStop, _⟩ := facts
    refine ⟨next, computed, Nat.le_antisymm ?_ ?_⟩
    · apply Nat.le_of_not_gt
      intro past
      exact stop (skipped ending forward past)
    · apply Nat.le_of_not_gt
      intro short
      exact nextStop (spaces next.val later short)

private theorem skip_byte_prefix_ready {input : Slice U8} {start : Usize} {mode : Spelling}
    {leading source : List U8} (wire : input.val.drop start.val = leading ++ source)
    (spaces : ∀ byte ∈ leading, jsonWhitespace byte = true)
    (stop : ∀ byte, source.head? = some byte → jsonWhitespace byte = false)
    (canonical : mode = .Canonical → leading = []) :
    ∃ next, parse.skip input start mode = ok (.Ok next) ∧ input.val.drop next.val = source := by
  let ending := start.val + leading.length
  have remaining : input.val.drop ending = source := by
    change input.val.drop (start.val + leading.length) = source
    rw [← List.drop_drop, wire]
    exact List.drop_left
  have interval : ∀ position, start.val ≤ position → position < ending → WhitespaceAt input position := by
    intro position first last
    have within : position - start.val < leading.length := by dsimp [ending] at last; omega
    have found := congrArg (fun bytes : List U8 => bytes[position - start.val]?) wire
    rw [List.getElem?_drop, Nat.add_sub_of_le first, List.getElem?_append_left within,
      List.getElem?_eq_getElem within] at found
    exact ⟨_, found, spaces _ (List.getElem_mem _)⟩
  have stops : ¬ WhitespaceAt input ending := by
    rintro ⟨byte, found, classified⟩
    have next := congrArg List.head? remaining
    rw [List.head?_drop, found] at next
    rw [stop byte next.symm] at classified
    contradiction
  obtain ⟨next, computed, position⟩ := skip_interval_ready (ending := ending) (Nat.le_add_right _ _)
    interval stops (fun mode => by simp [ending, canonical mode])
  exact ⟨next, computed, position ▸ remaining⟩

private theorem space_octets {leading : List Char} (spaces : ∀ c ∈ leading, GeneralWhitespace c) :
    ∀ byte ∈ stringSourceOctets leading, jsonWhitespace byte = true := by
  induction leading with
  | nil => simp [stringSourceOctets]
  | cons first rest ih =>
    intro byte present
    have head : ∀ b ∈ Runtime.utf8Bytes first.toNat, jsonWhitespace b = true := by
      rcases spaces first (by simp) with rfl | rfl | rfl | rfl <;> decide
    change byte ∈ Runtime.utf8Bytes first.toNat ++ stringSourceOctets rest at present
    exact (List.mem_append.mp present).elim (head byte) (ih (fun c listed => spaces c (by simp [listed])) byte)

theorem skip_lexical_ready {input : Slice U8} {start : Usize} {mode : Spelling} {leading source : List Char}
    (wire : sourceSuffix input start = wireBytes (leading ++ source))
    (spaces : ∀ c ∈ leading, GeneralWhitespace c)
    (stop : ∀ byte, (stringSourceOctets source).head? = some byte → jsonWhitespace byte = false)
    (canonical : mode = .Canonical → leading = []) :
    ∃ next, parse.skip input start mode = ok (.Ok next) ∧ sourceSuffix input next = wireBytes source := by
  have octets := source_octets wire
  have split : input.val.drop start.val = stringSourceOctets leading ++ stringSourceOctets source := by
    simpa only [stringSourceOctets, List.flatMap_append] using octets
  obtain ⟨next, computed, remaining⟩ := skip_byte_prefix_ready split (space_octets spaces) stop
    (fun mode => by rw [canonical mode]; rfl)
  refine ⟨next, computed, ?_⟩
  rw [sourceSuffix, remaining]
  exact encoded_body_chars source

/-- Punctuation can be read and advanced in the translated parser with
exactly one byte of input. -/
theorem punctuation_ready {input : Slice U8} {start : Usize} {token : U8} {tail : List U8}
    (wire : input.val.drop start.val = token :: tail) :
    parse.byte input start = ok token ∧
    ∃ next, start + 1#usize = ok next ∧ input.val.drop next.val = tail := by
  have head := congrArg List.head? wire
  rw [List.head?_drop] at head
  obtain ⟨byte, computed, exactByte⟩ := ok_value (parser_byte_spec input start)
  have same : byte = token := by simpa [head] using exactByte
  rw [same] at computed
  have fits := (List.getElem?_eq_some_iff.mp head).1
  have length := input.length_ineq
  have sum : start.val + (1#usize).val ≤ Usize.max := by scalar_tac
  obtain ⟨next, advanced, position⟩ := ok_value (Usize.add_spec (x := start) (y := 1#usize) sum)
  refine ⟨computed, next, advanced, ?_⟩
  change next.val = start.val + 1 at position
  rw [position, ← List.drop_drop, wire]
  rfl

/-- If the requested literal fits at this source position, the translated
reader returns the position of the untouched suffix. -/
theorem literal_prefix_ready {input text : Slice U8} {start : Usize} {tail : List U8}
    (within : start.val ≤ input.length) (wire : input.val.drop start.val = text.val ++ tail) :
    ∃ next, parse.literal input start text = ok (.Ok next) ∧
      next.val = start.val + text.length ∧ input.val.drop next.val = tail := by
  have length := congrArg List.length wire
  change start.val ≤ input.val.length at within
  simp only [List.length_drop, List.length_append] at length
  have exactRead : LiteralAt input text start.val := by
    refine ⟨by change start.val + text.val.length ≤ input.val.length; omega, ?_⟩
    intro offset _ inside
    have read := congrArg (fun bytes : List U8 => bytes[offset]?) wire
    rw [List.getElem?_drop, List.getElem?_append_left inside] at read
    simpa only [Nat.add_comm] using read
  obtain ⟨result, computed, facts⟩ := ok_value (literal_spec input text start within)
  cases result with
  | Err _ => exact (facts.2 exactRead).elim
  | Ok next =>
    refine ⟨next, computed, facts.1, ?_⟩
    rw [facts.1, ← List.drop_drop, wire]
    exact List.drop_left

end JsonProtoSpec.Runtime
