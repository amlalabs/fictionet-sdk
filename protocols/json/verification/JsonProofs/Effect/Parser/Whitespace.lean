module

public import FictionetProtoJson.Groups.parse_byte
public import JsonProofs.Record.Common
import all FictionetProtoJson.Groups.parse_byte
public import FictionetProtoJson.Groups.parse_skip_loop
import all FictionetProtoJson.Groups.parse_skip_loop

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- The four insignificant whitespace octets in RFC 8259 §2. -/
def jsonWhitespace (byte : U8) : Bool :=
  match byte with
  | 32#uscalar | 9#uscalar | 13#uscalar | 10#uscalar => true
  | _ => false

def WhitespaceAt (input : Slice U8) (position : Nat) : Prop :=
  ∃ byte, input.val[position]? = some byte ∧ jsonWhitespace byte = true

/-- The parser's byte reader returns the indexed byte, with zero as its
sentinel at and beyond the end of the input. -/
theorem parser_byte_spec (input : Slice U8) (position : Usize) :
    WP.spec (parse.byte input position) (fun byte =>
      byte = input.val[position.val]?.getD 0#u8) := by
  change WP.spec (if position < Slice.len input then Slice.index_usize input position
    else ok 0#u8) _
  split
  · rename_i within
    have inBounds : position.val < input.length := by scalar_tac
    apply WP.spec_mono (Slice.index_usize_spec input position inBounds)
    intro byte found
    simpa [List.getElem?_eq_getElem inBounds] using found
  · rename_i beyond
    have outOfBounds : input.length ≤ position.val := by scalar_tac
    simp [WP.spec_ok, List.getElem?_eq_none (by simpa using outOfBounds)]

/-- Postcondition for a successful `parse.skip` / `parse.skip_loop` call. -/
structure SkipOk (input : Slice U8) (start ending : Usize) (spelling : Spelling) : Prop where
  le_end : start.val ≤ ending.val
  within : ending.val - start.val ≤ input.length - start.val
  skipped : ∀ position, start.val ≤ position → position < ending.val → WhitespaceAt input position
  stopped : ¬ WhitespaceAt input ending.val
  canonical_eq : spelling = .Canonical → ending = start

def SkipResult (input : Slice U8) (start : Usize) (spelling : Spelling) :
    core.result.Result Usize fictionet_proto_json.Error → Prop
  | .Ok ending => SkipOk input start ending spelling
  | .Err error => error = .NonCanonical ∧ spelling = .Canonical ∧ WhitespaceAt input start.val

/-- Skipping terminates at the first non-whitespace position, including a
start beyond the end. Canonical mode refuses a whitespace byte at the start.
Every recursive iteration advances one source byte within the slice. -/
theorem skip_loop_spec (input : Slice U8) (start : Usize) (spelling : Spelling) :
    WP.spec (parse.skip_loop input spelling start) (SkipResult input start spelling) := by
  induction rank : input.length - start.val using Nat.strong_induction_on generalizing start with
  | h remaining ih =>
    rw [parse.skip_loop.eq_def]
    apply WP.spec_bind (parser_byte_spec input start)
    intro byte read
    apply WP.spec_bind (Pₘ := fun classified => classified = jsonWhitespace byte)
    · split <;> simp only [WP.spec_ok, jsonWhitespace]
    intro classified equal
    subst classified
    have whitespace : jsonWhitespace byte = true ↔ WhitespaceAt input start.val := by
      unfold WhitespaceAt
      cases found : input.val[start.val]? with
      | none =>
        simp [found] at read
        subst byte
        have sentinel : jsonWhitespace 0#u8 = false := by decide
        simp [sentinel]
      | some actual => simp_all
    by_cases space : jsonWhitespace byte = true
    · have atStart := whitespace.mp space
      cases spelling with
      | Canonical =>
        simp [space, WP.spec_ok, SkipResult, atStart]
      | Alternate =>
        have inBounds : start.val < input.length := by
          obtain ⟨_, found, _⟩ := atStart
          by_cases within : start.val < input.length
          · exact within
          · have beyond : input.val.length ≤ start.val := Nat.le_of_not_gt within
            rw [List.getElem?_eq_none beyond] at found
            contradiction
        have sliceBound := input.length_ineq
        have nextFits : start.val + (1#usize).val ≤ Usize.max := by scalar_tac
        simp only [space, bind_ok, ↓reduceIte]
        apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) nextFits)
        intro next hNext
        have nextVal : next.val = start.val + 1 := hNext
        have smaller : input.length - next.val < remaining := by omega
        apply WP.spec_mono (ih _ smaller next rfl)
        intro result checked
        cases result with
        | Err error => exact Spelling.noConfusion checked.2.1
        | Ok ending =>
          have lower := checked.le_end
          have upper := checked.within
          exact
            { le_end := by omega
              within := by omega
              skipped := fun position first last => by
                by_cases initial : position = start.val
                · simpa [initial] using atStart
                · exact checked.skipped position (by omega) last
              stopped := checked.stopped
              canonical_eq := fun equal => Spelling.noConfusion equal }
    · simp only [space, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact
        { le_end := Nat.le_refl _
          within := by omega
          skipped := fun _ first last => (Nat.not_lt_of_ge first last).elim
          stopped := fun found => space (whitespace.mpr found)
          canonical_eq := fun _ => rfl }

theorem skip_spec (input : Slice U8) (start : Usize) (spelling : Spelling) :
    WP.spec (parse.skip input start spelling) (SkipResult input start spelling) :=
  skip_loop_spec input start spelling

/-- Count calls to the translated byte reader, including the final lookahead
or the first whitespace byte that causes canonical refusal. -/
inductive SkipByteReads (input : Slice U8) (mode : Spelling) :
    Usize → core.result.Result Usize fictionet_proto_json.Error → Nat → Prop where
  | stop (read : parse.byte input position = ok byte) (nonspace : jsonWhitespace byte = false) :
      SkipByteReads input mode position (.Ok position) 1
  | refuse (read : parse.byte input position = ok byte) (space : jsonWhitespace byte = true)
      (canonical : mode = .Canonical) :
      SkipByteReads input mode position (.Err .NonCanonical) 1
  | advance (read : parse.byte input position = ok byte) (space : jsonWhitespace byte = true)
      (alternate : mode = .Alternate) (added : position + 1#usize = ok next)
      (tail : SkipByteReads input mode next result count) :
      SkipByteReads input mode position result (count + 1)

theorem skip_byte_reads {input : Slice U8} {position : Usize} {mode : Spelling}
    {result : core.result.Result Usize fictionet_proto_json.Error}
    (returned : parse.skip input position mode = ok result) :
    ∃ count, SkipByteReads input mode position result count ∧ count ≤ input.length - position.val + 1 := by
  induction rank : input.length - position.val using Nat.strong_induction_on generalizing position with
  | h remaining ih =>
    change parse.skip_loop input mode position = ok result at returned
    rw [parse.skip_loop.eq_def] at returned
    obtain ⟨byte, read, checked⟩ := (bind_returns _ _ _).mp returned
    obtain ⟨classified, classifier, checked⟩ := (bind_returns _ _ _).mp checked
    have matched : classified = jsonWhitespace byte := by
      split at classifier <;> simp_all [jsonWhitespace]
    subst classified
    cases space : jsonWhitespace byte with
    | false =>
      simp only [space, Bool.false_eq_true, ↓reduceIte] at checked
      cases ok_injective checked
      exact ⟨1, .stop read space, by omega⟩
    | true =>
      simp only [space, ↓reduceIte] at checked
      cases mode with
      | Canonical =>
        simp only [bind_ok, ↓reduceIte] at checked
        cases ok_injective checked
        exact ⟨1, .refuse read space rfl, by omega⟩
      | Alternate =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at checked
        obtain ⟨next, added, tail⟩ := (bind_returns _ _ _).mp checked
        have byteSpec := parser_byte_spec input position
        rw [read, WP.spec_ok] at byteSpec
        have inside : position.val < input.length := by
          by_contra! outside
          rw [List.getElem?_eq_none outside] at byteSpec
          have zero : byte = 0#u8 := byteSpec
          rw [zero] at space
          cases space
        have advance := advance_value added
        have decreases : input.length - next.val < remaining := by omega
        obtain ⟨count, traced, bound⟩ := ih _ decreases (position := next) tail rfl
        exact ⟨count + 1, .advance read space rfl added traced, by omega⟩

end JsonProtoSpec.Runtime
