module

public import CodecMeaning.Record

@[expose] public section

/-! # Tagged choices: a tag, then the layout it names

A `layout!` enum over a tag reads the tag with the tag's parser, then the
layout of the choice the tag names on the bytes after it. A tag no choice
names is refused with `Flaw::Tag`, unless the enum has an `other` choice,
which takes every such tag (and a flagged choice takes every tag with its
flag bit set). The choice's value carries the tag when the choice is the
`other` or the flagged one.

The tag counts its bytes in a `usize`, from which the choice's spans are
counted: the byte past `usize::MAX` inside the tag is refused with
`Flaw::Long`. The choice's part is read as `layout::field` reads a field:
its value's spans are shifted past the tag, its refusal becomes the enum's
through `From`, and ending the input where the part has nothing to give
refuses with `Flaw::Cut`. A tag's refusal becomes the enum's through
`From`, and ending the input inside the tag ends as the tag's parser does,
as `layout::take` has it: no byte at all gives nothing.

This file states what a choice reads. `layout!` writes a parser per enum,
so the theorem that a parser reads `choiceReads` is proved per enum, from
its translation. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Wire

namespace CodecMeaning

/-- One choice of an enum whose tag values are `TV`: its layout, what its
part reads, how the part's refusal becomes the enum's, how a value's spans
are shifted past the tag (`Layout::shifted`), and the enum value it makes
from the tag and the part's value. -/
structure Choice (TV C E : Type) : Type 1 where
  {T α ε P W LE : Type}
  L : layout.Layout T α ε P W LE
  reads : Bytes → Verdict α LE
  into : LE → E
  shift : α → Nat → core.result.Result α error.Flaw
  build : TV → α → C

variable {TV TE C E : Type}

namespace Choice

variable (c : Choice TV C E) (flaw : error.Flaw → E) (t : TV) (w : Nat)

/-- What ending the input inside the choice gives, as `layout::field` has
it: the part's value, shifted past the tag's `w` bytes; the part's refusal,
whether `end` or `next` gives it; and `Cut` where the part has nothing. -/
def ending : Ending c.α c.LE → Ending C E
  | .value v => match c.shift v w with
    | .Ok v' => .value (c.build t v')
    | .Err f => .refuse (flaw f)
  | .refuse e => .refuse (c.into e)
  | .refuseAfter e => .refuse (c.into e)
  | .nothing => .refuse (flaw .Cut)

/-- What the choice reads after a tag `t` of `w` bytes, from the part's
verdict on the bytes after the tag. Positions count from the first byte
after the tag. A part gives one value; a part that gives more is not
covered (no part of codec's does), and is refused here only to make the
function total. -/
def verdict : Verdict c.α c.LE → Verdict C E
  | .last v n => match c.shift v w with
    | .Ok v' => .last (c.build t v') n
    | .Err f => .refuse (flaw f) n
  | .refuse e n => .refuse (c.into e) n
  | .short e => .short (c.ending flaw t w e)
  | .more _ _ _ => .refuse (flaw .Cut) 0

end Choice

/-- What ending the input inside the tag gives: the tag parser's refusal,
whether `end` or `next` gives it, or nothing. A tag that completes only
when the input ends is not covered (no tag parser of codec's does: see
`uint_no_end_value`); it is given `nothing` here only to make the function
total. -/
def tagEnding (tagInto : TE → E) : Ending TV TE → Ending C E
  | .value _ => .nothing
  | .refuse e => .refuse (tagInto e)
  | .refuseAfter e => .refuse (tagInto e)
  | .nothing => .nothing

/-- What a tagged choice reads, given that its tag parser reads `DT`, a tag
refusal `e` becomes `tagInto e`, a flaw becomes `flaw` of it, and tag `t`
names the choice `choose t` (`none`: no choice, refused with `Tag`): the
tag, then the named choice on the bytes after it. A tag parser gives one
value; one that gives more is not covered (no tag parser of codec's does),
and is refused here only to make the function total. -/
def choiceReads (DT : Bytes → Verdict TV TE) (tagInto : TE → E) (flaw : error.Flaw → E)
    (choose : TV → Option (Choice TV C E)) (l : Bytes) : Verdict C E :=
  match DT l with
  | .last t w =>
    if w ≤ Usize.max then
      match choose t with
      | none => .refuse (flaw .Tag) w
      | some c => after w (c.verdict flaw t w (c.reads (l.drop w)))
    else .refuse (flaw .Long) (Usize.max + 1)
  | .refuse e n =>
    if n ≤ Usize.max then .refuse (tagInto e) n else .refuse (flaw .Long) (Usize.max + 1)
  | .short e =>
    if l.length ≤ Usize.max then .short (tagEnding tagInto e)
    else .refuse (flaw .Long) (Usize.max + 1)
  | .more _ _ _ => .refuse (flaw .Tag) 0

end CodecMeaning
