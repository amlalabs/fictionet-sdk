import Driver
import WirePrelude

/-! # What a parser reads

A parser's meaning is a verdict on every input, stated in the prelude's
terms: the value it gives and how many bytes it takes, the refusal it gives
and after how many bytes, or that it takes every byte and wants more, with
what ending the input there gives. A parser *reads* `D` from a state when,
for every input, the translated parser does what `D` says. Because the
verdict covers every input, the theorem also says what the parser rejects.

The theorems for codec's parsers and combinators are in the files that
import this one. A combinator's theorem takes its parts' theorems as
hypotheses. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Wire

namespace CodecMeaning

/-- What ending the input gives a parser that has taken every byte and
wants more. -/
inductive Ending (α ε : Type) where
  /-- Ending is fine and the value is complete: `end`, then `next` gives it
  as the last part. -/
  | value (v : α)
  /-- The bytes so far cannot be completed: `end` refuses with `e`. -/
  | refuse (e : ε)
  /-- `end` is fine, and `next` then refuses with `e`. -/
  | refuseAfter (e : ε)
  /-- No value was started: `end` is fine and `next` gives nothing. -/
  | nothing

/-- A parser's verdict on one input. Positions count from the input's first
byte. -/
inductive Verdict (α ε : Type) where
  /-- The first `n` bytes are the value `v`, the last part. -/
  | last (v : α) (n : Nat)
  /-- The first `n` bytes give the part `v`, and more parts follow, with
  verdict `rest` on the bytes after them. -/
  | more (v : α) (n : Nat) (rest : Verdict α ε)
  /-- The first `n` bytes are refused with `e`. -/
  | refuse (e : ε) (n : Nat)
  /-- Every byte is taken and more are wanted; ending here gives `atEnd`. -/
  | short (atEnd : Ending α ε)

/-- A translated parser: its byte transitions, `next` and `end`. -/
structure Parser (P α ε : Type) where
  bytes : parse.Bytewise P
  next : P → Result (Option (core.result.Result (parse.Fed α) ε) × P)
  stop : P → Result (core.result.Result Unit ε × P)

namespace Parser

variable {P α ε : Type} (m : Parser P α ε)

/-- Whether the parser takes no more bytes. -/
noncomputable def full : P → Bool := fullMeaning m.bytes

/-- The parser after one byte. -/
noncomputable def byte : P → U8 → P := byteMeaning m.bytes

/-- The parser after taking bytes one at a time until it is full, and the
bytes it left. By `Lawful`, this is what the translated driver does with
any cut of the input. -/
noncomputable def feed (s : P) (l : Bytes) : P × Bytes :=
  CodecInputProofs.feed m.full m.byte s l

/-- What ending the input gives from state `s`. -/
def Ends (s : P) : Ending α ε → Prop
  | .value v => ∃ s2 s3, m.stop s = ok (.Ok (), s2) ∧
      m.next s2 = ok (some (.Ok (.Last v)), s3)
  | .refuse e => ∃ s2, m.stop s = ok (.Err e, s2)
  | .refuseAfter e => ∃ s2 s3, m.stop s = ok (.Ok (), s2) ∧
      m.next s2 = ok (some (.Err e), s3)
  | .nothing => ∃ s2 s3, m.stop s = ok (.Ok (), s2) ∧ m.next s2 = ok (none, s3)

/-- The parser at state `s`, given input `l`, does what the verdict says. -/
def MeetsAt (s : P) (l : Bytes) : Verdict α ε → Prop
  | .last v n => n ≤ l.length ∧ ∃ s1 s2, m.feed s l = (s1, l.drop n) ∧
      m.full s1 = true ∧ m.next s1 = ok (some (.Ok (.Last v)), s2)
  | .more v n rest => n ≤ l.length ∧ ∃ s1 s2, m.feed s l = (s1, l.drop n) ∧
      m.full s1 = true ∧ m.next s1 = ok (some (.Ok (.More v)), s2) ∧
      MeetsAt s2 (l.drop n) rest
  | .refuse e n => n ≤ l.length ∧ ∃ s1 s2, m.feed s l = (s1, l.drop n) ∧
      m.full s1 = true ∧ m.next s1 = ok (some (.Err e), s2)
  | .short e => ∃ s1, m.feed s l = (s1, []) ∧ m.full s1 = false ∧
      m.next s1 = ok (none, s1) ∧ m.Ends s1 e

/-- The parser at state `s` reads `D`: its transitions are lawful, and on
every input it does what `D` says. -/
structure Reads (s : P) (D : Bytes → Verdict α ε) : Prop where
  lawful : Lawful m.bytes m.full m.byte
  meets : ∀ l, m.MeetsAt s l (D l)

/-- Ending the input again, after `end` was fine, is fine and changes
nothing. `Seq` calls its second part's `end` a second time from `next`. -/
def EndsAgain : Prop :=
  ∀ s s2, m.stop s = ok (.Ok (), s2) → m.stop s2 = ok (.Ok (), s2)

end Parser

/-- The parser of a translated `Parse` and `Bytewise` instance pair, as
combinators take their parts. -/
def Parser.ofParse {P α ε : Type} (PI : parse.Parse P α ε) (BI : parse.Bytewise P) :
    Parser P α ε where
  bytes := BI
  next := PI.fictionet_coreSourceSelfResultFedSelf_ErrorInst.next
  stop := PI.«end»

/-- Ending the input never completes a value. A combinator that goes on
after its part's value cannot say, in an `Ending`, what it gives when the
input ends exactly there, so `Seq`'s first part and `Repeat`'s part must
read like this. -/
def Verdict.NoEndValue {α ε : Type} : Verdict α ε → Prop
  | .more _ _ rest => rest.NoEndValue
  | .short (.value _) => False
  | _ => True

/-- The parser of a `Layout`: the byte transitions, `next` and `end` its
instance gives its parser type. -/
def layoutParser {S V Er P Em C : Type} (L : layout.Layout S V Er P Em C) : Parser P V C where
  bytes := L.parseBytewiseInst
  next := L.parseParseInst.fictionet_coreSourceSelfResultFedSelf_ErrorInst.next
  stop := L.parseParseInst.end

/-- Setting a place to `some b` sets it to `b`. (In this file rather than
`Library`, whose module form cannot unfold `List.set_opt`.) -/
theorem set_opt_some {α : Type} (l : List α) (i : Nat) (b : α) :
    l.set_opt i (some b) = l.set i b := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    cases i with
    | zero => simp [List.set_opt]
    | succ i => simp [List.set_opt, ih]

end CodecMeaning
