module
public import Aeneas
@[expose] public section

/-! # A reader of a byte stream, fed one segment at a time

A reader with no I/O (an HTTP/1 decoder, say) reads a byte stream as it
arrives: in segments, cut anywhere. It is called on the octets of the
current segment it has not taken yet. Each answer says how many of them it
took, whether it asks to be called again before more octets come (it
reported something and has more to say), and whether it stopped reading.

`Feeds` is every run of such a reader over the segments of a stream, called
the way its user calls it: on what is held of the current segment, again
while octets are held or a call is owed, and on the next segment once
nothing is held and nothing is owed, until it stops or the segments run
out. The answers come with the octets each call was given and the reader's
state after it, so what an answer refers to (octets of the slice it was
given, state it reports from) can be read.

Nothing here is about a protocol. A theorem about a reader says, for every
cut of a stream into segments, what the answers of every run are. -/

open Aeneas Aeneas.Std Result

namespace Feed

theorem slice_ext {x y : Slice U8} (h : x.val = y.val) : x = y := Slice.ext x y h

/-- `Feeds call took again stopped s owed held segs outs s'`: from state `s`,
holding the octets `held` of the current segment (not yet taken), owing a
call when `owed`, with the segments `segs` still to arrive, the reader
answers `outs` (each with the octets it was given and the state after it) and
ends in `s'`. `took o` is how many of the given octets answer `o` took,
`again o` whether it asks to be called again, `stopped o` whether the reader
stopped reading. -/
inductive Feeds {S O : Type} (call : S → Slice U8 → Result (O × S))
    (took : O → Nat) (again : O → Bool) (stopped : O → Bool) :
    S → Bool → List U8 → List (List U8) → List (List U8 × O × S) → S → Prop
  /-- Nothing held, no call owed, no segment to come: the run ends. -/
  | idle (s : S) : Feeds call took again stopped s false [] [] [] s
  /-- Nothing held and no call owed: the next segment arrives. -/
  | arrive {s s' : S} {seg : List U8} {segs : List (List U8)}
      {outs : List (List U8 × O × S)} :
      Feeds call took again stopped s false seg segs outs s' →
      Feeds call took again stopped s false [] (seg :: segs) outs s'
  /-- A call on the octets held, and the reader stops reading. -/
  | stop {s s₁ : S} {owed : Bool} {held : List U8} {segs : List (List U8)} {x : Slice U8}
      {o : O} :
      (held ≠ [] ∨ owed = true) → x.val = held → call s x = ok (o, s₁) → stopped o = true →
      Feeds call took again stopped s owed held segs [(held, o, s₁)] s₁
  /-- A call on the octets held; the reader goes on, holding what it did not
  take. -/
  | step {s s₁ s' : S} {owed : Bool} {held : List U8} {segs : List (List U8)} {x : Slice U8}
      {o : O} {outs : List (List U8 × O × S)} :
      (held ≠ [] ∨ owed = true) → x.val = held → call s x = ok (o, s₁) → stopped o = false →
      Feeds call took again stopped s₁ (again o) (held.drop (took o)) segs outs s' →
      Feeds call took again stopped s owed held segs ((held, o, s₁) :: outs) s'

/-- A run that starts at a fresh reader: nothing held, nothing owed, the
whole stream in segments. -/
abbrev Run {S O : Type} (call : S → Slice U8 → Result (O × S)) (took : O → Nat)
    (again : O → Bool) (stopped : O → Bool) (s : S) (segs : List (List U8))
    (outs : List (List U8 × O × S)) (s' : S) : Prop :=
  Feeds call took again stopped s false [] segs outs s'

/-- The reader is a function of its state and the octets: one run at most. -/
theorem Feeds.unique {S O : Type} {call : S → Slice U8 → Result (O × S)} {took : O → Nat}
    {again : O → Bool} {stopped : O → Bool} {s : S} {owed : Bool} {held : List U8}
    {segs : List (List U8)} {outs outs' : List (List U8 × O × S)} {s' s'' : S}
    (h : Feeds call took again stopped s owed held segs outs s')
    (h' : Feeds call took again stopped s owed held segs outs' s'') :
    outs = outs' ∧ s' = s'' := by
  induction h generalizing outs' s'' with
  | idle s =>
    cases h' with
    | idle => exact ⟨rfl, rfl⟩
    | stop hn => simp at hn
    | step hn => simp at hn
  | arrive _ ih =>
    cases h' with
    | arrive h2 => exact ih h2
    | stop hn => simp at hn
    | step hn => simp at hn
  | stop hn hx hc hs =>
    cases h' with
    | idle => simp at hn
    | arrive => simp at hn
    | stop _ hx' hc' _ =>
      have hxx := slice_ext (hx.trans hx'.symm)
      subst hxx
      rw [hc] at hc'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc')
      exact ⟨rfl, rfl⟩
    | step _ hx' hc' hs' =>
      have hxx := slice_ext (hx.trans hx'.symm)
      subst hxx
      rw [hc] at hc'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc')
      rw [hs] at hs'
      cases hs'
  | step hn hx hc hs _ ih =>
    cases h' with
    | idle => simp at hn
    | arrive => simp at hn
    | stop _ hx' hc' hs' =>
      have hxx := slice_ext (hx.trans hx'.symm)
      subst hxx
      rw [hc] at hc'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc')
      rw [hs] at hs'
      cases hs'
    | step _ hx' hc' _ h2 =>
      have hxx := slice_ext (hx.trans hx'.symm)
      subst hxx
      rw [hc] at hc'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc')
      obtain ⟨h1, h2⟩ := ih h2
      exact ⟨by rw [h1], h2⟩

end Feed
