module

public import CodecMeaning.Record
public import CodecMeaning.Read

@[expose] public section

/-! # A struct read straight from a slice

`layout!` writes `Layout::read` for a struct as each field's own `read`,
one after another on the bytes the fields before it left, each value
placed where its field starts and its rule checked; any field that gives
nothing, or a rule that fails, gives nothing. A struct with a length reads
through its parser.

For a struct whose fields are all `plain` and whose values no place moves,
each field read sound against its part's verdict, `readFields_plain_last`
is the step a struct's proof takes for each field: the field's value, its
rule passed, then the fields after it on the bytes after it, give the
record's value. `recordReads_last` closes it with the record's cap. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

variable {F E S PT : Type}

/-- A plain field whose part reads `v` in `n` bytes and whose rule passes,
then the fields after it reading `w` in `m` bytes from the bytes after it:
the fields read `w` in `n + m` bytes. -/
theorem readFields_plain_last (value : S → F) (r : Refusals E) (f : Field E S PT)
    (fs : List (Field E S PT)) (seen : S) (first : Bool) (left pos : Nat) (l : Bytes)
    (h : f.role = .plain) (hs : ∀ v p, f.shift v p = some v) (v : f.α) (n : Nat)
    (hr : f.reads l = .last v n) (hrule : f.rule (f.set seen v) = none) (w : F) (m : Nat)
    (hrest : readFields value r fs (f.set seen v) false left (pos + n) (l.drop n) = .last w m) :
    readFields value r (f :: fs) seen first left pos l = .last w (n + m) := by
  rw [readFields_plain value r f fs seen first left pos l h hs, hr]
  simp only [hrule, hrest, after]

/-- Fields that read `w` in `n` bytes, `n` a `usize`: the record reads `w`. -/
theorem recordReads_last (value : S → F) (r : Refusals E) (fs : List (Field E S PT))
    (seen0 : S) (l : Bytes) (w : F) (n : Nat) (hn : n ≤ Usize.max)
    (h : readFields value r fs seen0 true 0 0 l = .last w n) :
    recordReads value r fs seen0 l = .last w n := by
  simp [recordReads, h, capped, hn]

/-- A field's part read straight from the slice `rest bytes at`, sound
against its verdict: when it gives a value, the field's verdict on the
bytes from `at` on is that value. -/
theorem field_read_last {α ε : Type} {read : Slice U8 → Result (Option (α × Usize))}
    {D : Bytes → Verdict α ε} (hread : ReadSound read D) (bytes : Slice U8) (at_ : Usize) :
    ∃ s o, parse.rest bytes at_ = ok s ∧ read s = ok o ∧
      ∀ v (n : Usize), o = some (v, n) → D (bytes.val.drop at_.val) = .last v n.val := by
  obtain ⟨s, hs, hsv⟩ := rest_spec bytes at_
  obtain ⟨o, ho, hv⟩ := hread s
  exact ⟨s, o, hs, ho, fun v n h => by rw [← hsv]; exact hv v n h⟩

/-! ## The code `layout!` writes, one field at a time

`Gives m P`: the code `m` returns, and any value it gives meets `P`. A
struct's `read` is a chain of `read_field` steps, one per field, then
`read_value`; its proof applies them in order. -/

/-- The code returns, and a value it gives meets `P`. -/
def Gives {β : Type} (m : Result (Option β)) (P : β → Prop) : Prop :=
  ∃ o, m = ok o ∧ ∀ b, o = some b → P b

theorem gives_none {β : Type} (P : β → Prop) : Gives (ok Option.none) P :=
  ⟨Option.none, rfl, by simp⟩

/-- One field as `layout!` reads it: the field's own read on the bytes from
`at`, its value placed at `at`, then the rest (`K`) from the place after
it. When the field's read is sound against `D` and its values move with no
place, the rest is told the field's verdict on the bytes from `at`. -/
theorem read_field {α β ε : Type} {read : Slice U8 → Result (Option (α × Usize))}
    {D : Bytes → Verdict α ε} (hread : ReadSound read D)
    (shifted : α → Usize → Result (core.result.Result α error.Flaw))
    (hshift : ∀ v p, shifted v p = ok (.Ok v)) (bytes : Slice U8) (at_ : Usize)
    (K : Usize → α → Result (Option β)) (P : β → Prop)
    (hK : ∀ v (n at' : Usize), D (bytes.val.drop at_.val) = .last v n.val →
      at'.val = at_.val + n.val → Gives (K at' v) P) :
    Gives (do
      let s ← parse.rest bytes at_
      let o ← read s
      match o with
      | none => ok none
      | some found =>
        let (found1, size) := found
        let r ← shifted found1 at_
        match r with
        | .Ok found2 => do
          let o1 ← lift (Usize.checked_add at_ size)
          match o1 with
          | none => ok none
          | some at' => K at' found2
        | .Err _ => ok none) P := by
  obtain ⟨s, o, hs, ho, hv⟩ := field_read_last hread bytes at_
  cases o with
  | none => simp [hs, ho, gives_none]
  | some p =>
    obtain ⟨v, n⟩ := p
    have hD := hv v n rfl
    have hc := Usize.checked_add_bv_spec at_ n
    cases hca : Usize.checked_add at_ n with
    | none => simp [hs, ho, hshift, lift, hca, gives_none]
    | some at' =>
      rw [hca] at hc
      have hat : at'.val = at_.val + n.val := by simpa using hc.2.1
      simpa [hs, ho, hshift, lift, hca] using hK v n at' hD hat

/-- A field with a rule, as `layout!` reads it: like `read_field`, with the
rule `ok` checked on the field's value before the rest. -/
theorem read_field_rule {α β ε : Type} {read : Slice U8 → Result (Option (α × Usize))}
    {D : Bytes → Verdict α ε} (hread : ReadSound read D)
    (shifted : α → Usize → Result (core.result.Result α error.Flaw))
    (hshift : ∀ v p, shifted v p = ok (.Ok v)) (bytes : Slice U8) (at_ : Usize)
    (holds : α → Prop) [DecidablePred holds] (K : Usize → α → Result (Option β)) (P : β → Prop)
    (hK : ∀ v (n at' : Usize), D (bytes.val.drop at_.val) = .last v n.val → holds v →
      at'.val = at_.val + n.val → Gives (K at' v) P) :
    Gives (do
      let s ← parse.rest bytes at_
      let o ← read s
      match o with
      | none => ok none
      | some found =>
        let (found1, size) := found
        let r ← shifted found1 at_
        match r with
        | .Ok found2 =>
          if holds found2 then do
            let o1 ← lift (Usize.checked_add at_ size)
            match o1 with
            | none => ok none
            | some at' => K at' found2
          else ok none
        | .Err _ => ok none) P := by
  obtain ⟨s, o, hs, ho, hv⟩ := field_read_last hread bytes at_
  cases o with
  | none => simp [hs, ho, gives_none]
  | some p =>
    obtain ⟨v, n⟩ := p
    have hD := hv v n rfl
    by_cases hh : holds v
    · have hc := Usize.checked_add_bv_spec at_ n
      cases hca : Usize.checked_add at_ n with
      | none => simp [hs, ho, hshift, lift, hca, hh, gives_none]
      | some at' =>
        rw [hca] at hc
        have hat : at'.val = at_.val + n.val := by simpa using hc.2.1
        simpa [hs, ho, hshift, lift, hca, hh] using hK v n at' hD hh hat
    · simp [hs, ho, hshift, hh, gives_none]

/-- `usize` addition that fits gives the sum. -/
theorem checked_add_ok (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c, Usize.checked_add a b = some c ∧ c.val = a.val + b.val := by
  have hc := Usize.checked_add_bv_spec a b
  cases hca : Usize.checked_add a b with
  | none =>
    rw [hca] at hc
    simp at hc
    scalar_tac
  | some c =>
    rw [hca] at hc
    exact ⟨c, rfl, by simpa using hc.2.1⟩

/-- A read that returns, giving only values the verdict reads, is sound. -/
theorem Gives.sound {α ε : Type} {read : Slice U8 → Result (Option (α × Usize))}
    {D : Bytes → Verdict α ε}
    (h : ∀ bytes, Gives (read bytes) (fun w => D bytes.val = .last w.1 w.2.val)) :
    ReadSound read D := by
  intro bytes
  obtain ⟨o, ho, hv⟩ := h bytes
  exact ⟨o, ho, fun v n hs => hv (v, n) hs⟩

#print axioms Gives.sound
#print axioms read_field
#print axioms read_field_rule
#print axioms readFields_plain_last
#print axioms recordReads_last
#print axioms field_read_last

end CodecMeaning
