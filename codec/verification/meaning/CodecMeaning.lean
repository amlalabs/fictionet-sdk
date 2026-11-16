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

/-- The states the parser reaches from `s`: by bytes, and past a part that
`next` gives with more to follow. -/
inductive Reach (s : P) : P → Prop where
  | start : Reach s s
  | byte {t : P} (b : U8) : Reach s t → Reach s (m.byte t b)
  | more {t t' : P} {v : α} : Reach s t →
      m.next t = ok (some (.Ok (.More v)), t') → Reach s t'

/-- `Lawful`, on the states the parser reaches from `s`. A parser that
settles its parts as they fill (a `Record`) keeps the law only there: on a
state no input leads to, a part's `next` can give a value before the part
is full, and taking bytes one at a time then differs from `run`. -/
structure LawfulFrom (s : P) : Prop where
  full_eq : ∀ t, m.Reach s t → m.bytes.full t = ok (m.full t)
  byte_eq : ∀ t, m.Reach s t → ∀ b, m.bytes.byte t b = ok (m.byte t b)
  run_eq : ∀ t, m.Reach s t → m.full t = false → ∀ r : Slice U8,
    ∃ n t1, m.bytes.run t r = ok (n, t1) ∧ n.val ≤ r.val.length ∧
      m.feed t (r.val.take n.val) = (t1, [])

/-- The parser at state `s` reads `D`: on every input it does what `D`
says, and its transitions are lawful on every state it reaches. -/
structure ReadsFrom (s : P) (D : Bytes → Verdict α ε) : Prop where
  lawful : m.LawfulFrom s
  meets : ∀ l, m.MeetsAt s l (D l)

theorem Reads.reads_from {s : P} {D : Bytes → Verdict α ε} (h : m.Reads s D) :
    m.ReadsFrom s D :=
  ⟨⟨fun t _ => h.lawful.full_eq t, fun t _ => h.lawful.byte_eq t,
    fun t _ hf r => h.lawful.run_eq t r hf⟩, h.meets⟩

/-- Every state that feeding leaves is reached. -/
theorem feed_reach {s t : P} (ht : m.Reach s t) (l : Bytes) : m.Reach s (m.feed t l).1 := by
  induction l generalizing t with
  | nil => simpa [Parser.feed, CodecInputProofs.feed] using ht
  | cons b l ih =>
    by_cases hf : m.full t = true
    · simpa [Parser.feed, CodecInputProofs.feed, hf] using ht
    · have := ih (ht.byte b)
      simpa [Parser.feed, CodecInputProofs.feed, hf] using this

/-- The state that feeding a reached state leaves is reached. -/
theorem reach_of_feed {s0 s s1 : P} {l rest : Bytes} (hr : m.Reach s0 s)
    (h : m.feed s l = (s1, rest)) : m.Reach s0 s1 := by
  have := m.feed_reach hr l
  rw [h] at this
  exact this

/-- A parser whose verdicts never give `more`, full at the state some bytes
leave it from its start, gives a value or a refusal next. -/
theorem next_of_full {s0 σ : P} {D : Bytes → Verdict α ε} (h : ∀ l, m.MeetsAt s0 l (D l))
    (hD : ∀ l v n rest, D l ≠ .more v n rest) (p : Bytes) (hp : m.feed s0 p = (σ, []))
    (hf : m.full σ = true) :
    (∃ v t, m.next σ = ok (some (.Ok (.Last v)), t)) ∨
      ∃ e t, m.next σ = ok (some (.Err e), t) := by
  have hm := h p
  cases hDp : D p with
  | last v n =>
    rw [hDp] at hm
    obtain ⟨_, s1, s2, hfeed, _, hnext⟩ := hm
    rw [hp] at hfeed
    rw [(Prod.mk.inj hfeed).1]
    exact Or.inl ⟨v, s2, hnext⟩
  | more v n rest => exact absurd hDp (hD p v n rest)
  | refuse e n =>
    rw [hDp] at hm
    obtain ⟨_, s1, s2, hfeed, _, hnext⟩ := hm
    rw [hp] at hfeed
    rw [(Prod.mk.inj hfeed).1]
    exact Or.inr ⟨e, s2, hnext⟩
  | short e =>
    rw [hDp] at hm
    obtain ⟨s1, hfeed, hfull, _⟩ := hm
    rw [hp] at hfeed
    rw [← (Prod.mk.inj hfeed).1, hf] at hfull
    cases hfull

/-- A first piece taken whole leaves the rest to the state it left. -/
theorem feed_append_eq {s s1 : P} (a b : Bytes) (h : m.feed s a = (s1, [])) :
    m.feed s (a ++ b) = m.feed s1 b :=
  CodecInputProofs.feed_append _ _ s s1 a b h

/-- `LawfulFrom s` from a set of states that holds `s`, that bytes and
parts with more to follow stay in, and where the laws hold. -/
theorem lawfulFrom_of_inv {s : P} (inv : P → Prop) (hs : inv s)
    (hbyte : ∀ t b, inv t → inv (m.byte t b))
    (hmore : ∀ t t' (v : α), inv t → m.next t = ok (some (.Ok (.More v)), t') → inv t')
    (full_eq : ∀ t, inv t → m.bytes.full t = ok (m.full t))
    (byte_eq : ∀ t, inv t → ∀ b, m.bytes.byte t b = ok (m.byte t b))
    (run_eq : ∀ t, inv t → m.full t = false → ∀ r : Slice U8,
      ∃ n t1, m.bytes.run t r = ok (n, t1) ∧ n.val ≤ r.val.length ∧
        m.feed t (r.val.take n.val) = (t1, [])) :
    m.LawfulFrom s := by
  have hinv : ∀ t, m.Reach s t → inv t := by
    intro t ht
    induction ht with
    | start => exact hs
    | byte b _ ih => exact hbyte _ b ih
    | more _ hn ih => exact hmore _ _ _ ih hn
  exact ⟨fun t ht => full_eq t (hinv t ht), fun t ht => byte_eq t (hinv t ht),
    fun t ht => run_eq t (hinv t ht)⟩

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

theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {t : β}
    (h : (x >>= f) = ok t) : ∃ a, x = ok a ∧ f a = ok t := by
  cases x with
  | ret r => exact ⟨r, rfl, by simpa using h⟩
  | vis i k => simp [vis_not_ok] at h
  | div => simp at h

end CodecMeaning
