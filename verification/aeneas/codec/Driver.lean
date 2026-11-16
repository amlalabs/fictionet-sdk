import FictionetCodec

/-! The bytewise input specification and its independence from input cuts. -/

open Aeneas Aeneas.Std Result ControlFlow
namespace CodecInputProofs

/-! ## What a parser means -/

section Meaning

variable {P : Type}

/-- A parser takes bytes one at a time until it is full. Gives the parser
and the bytes it left. -/
def feed (full : P → Bool) (byte : P → U8 → P) : P → List U8 → P × List U8
  | s, [] => (s, [])
  | s, b :: l => if full s then (s, b :: l) else feed full byte (byte s b) l

theorem feed_full (full : P → Bool) (byte : P → U8 → P) (s : P) (l : List U8)
    (h : full s = true) : feed full byte s l = (s, l) := by
  cases l <;> simp [feed, h]

/-- Bytes cut into two pieces: the second piece goes to the parser the first
piece left, unless the parser stopped inside the first piece. -/
theorem feed_cut (full : P → Bool) (byte : P → U8 → P) (s : P) (a b : List U8) :
    feed full byte s (a ++ b) =
      if (feed full byte s a).2 = [] then feed full byte (feed full byte s a).1 b
      else ((feed full byte s a).1, (feed full byte s a).2 ++ b) := by
  induction a generalizing s with
  | nil => simp [feed]
  | cons x a ih =>
    by_cases hf : full s = true
    · simp [feed, hf]
    · simp only [List.cons_append, feed, hf, Bool.false_eq_true, ↓reduceIte]
      exact ih (byte s x)

/-- A first piece taken whole leaves the rest to the parser it left. -/
theorem feed_append (full : P → Bool) (byte : P → U8 → P) (s s1 : P) (a b : List U8)
    (h : feed full byte s a = (s1, [])) :
    feed full byte s (a ++ b) = feed full byte s1 b := by
  rw [feed_cut, h]
  simp

/-- Feeding pieces in order: each piece goes to the parser the piece before
it left, until the parser stops inside a piece. -/
def feedPieces (full : P → Bool) (byte : P → U8 → P) : P → List (List U8) → P × List U8
  | s, [] => (s, [])
  | s, a :: rest =>
    if (feed full byte s a).2 = [] then feedPieces full byte (feed full byte s a).1 rest
    else ((feed full byte s a).1, (feed full byte s a).2 ++ rest.flatten)

/-- However the bytes are cut into pieces, feeding the pieces in order gives
what feeding all the bytes at once gives. -/
theorem feed_any_cut (full : P → Bool) (byte : P → U8 → P) (s : P) (pieces : List (List U8)) :
    feedPieces full byte s pieces = feed full byte s pieces.flatten := by
  induction pieces generalizing s with
  | nil => simp [feedPieces, feed]
  | cons a rest ih =>
    simp only [feedPieces, List.flatten_cons]
    rw [feed_cut]
    split
    · exact ih _
    · rfl

end Meaning

#print axioms feed_cut
#print axioms feed_any_cut

end CodecInputProofs
