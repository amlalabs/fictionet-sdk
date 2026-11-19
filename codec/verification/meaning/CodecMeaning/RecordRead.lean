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
struct's `read` is `Wires::read` of its fields, a chain of `pair_read_gives`
steps ending in `tuple_read_gives`, then its rules. -/

/-- The code returns, and a value it gives meets `P`. -/
def Gives {β : Type} (m : Result (Option β)) (P : β → Prop) : Prop :=
  ∃ o, m = ok o ∧ ∀ b, o = some b → P b

theorem gives_none {β : Type} (P : β → Prop) : Gives (ok Option.none) P :=
  ⟨Option.none, rfl, by simp⟩

/-- The end of the fields, `()`: reads nothing and gives where it is. -/
theorem tuple_read_gives (bytes : Slice U8) (at_ : Usize) :
    Gives (Tuple.Insts.Fictionet_codecLayoutWiresTuple.read bytes at_)
      (fun w => w.2 = at_) :=
  ⟨some ((), at_), rfl, by simp⟩

/-- A field, then the rest (`Wires::read` of a pair): the field's own read
on the bytes from `at`, its value moved to `at`, then the rest from the
place after it. When the field's read is sound against `D` and its values
move with no place, a value it gives is the field's verdict on the bytes
from `at`, then what the rest gives from there. -/
theorem pair_read_gives {W R V Vs E P Em C ε : Type} (LW : layout.Layout W V E P Em C)
    (WR : layout.Wires R Vs) {D : Bytes → Verdict V ε} (hread : ReadSound LW.read D)
    (hshift : ∀ v p, LW.shifted v p = ok (.Ok v)) (bytes : Slice U8) (at_ : Usize)
    (Q : Usize → Vs × Usize → Prop) (hR : ∀ next, Gives (WR.read bytes next) (Q next)) :
    Gives (Pair.Insts.Fictionet_codecLayoutWiresPair.read LW WR bytes at_)
      (fun w => ∃ n next : Usize, D (bytes.val.drop at_.val) = .last w.1.1 n.val ∧
        next.val = at_.val + n.val ∧ Q next (w.1.2, w.2)) := by
  unfold Pair.Insts.Fictionet_codecLayoutWiresPair.read
  obtain ⟨s, o, hs, ho, hv⟩ := field_read_last hread bytes at_
  rw [hs, bind_ok, ho, bind_ok]
  rcases o with _ | ⟨v, n⟩
  · exact gives_none _
  have hD := hv v n rfl
  change Gives (Std.bind (LW.shifted v at_) fun r => _) _
  rw [hshift, bind_ok]
  change Gives (Std.bind (lift (Usize.checked_add at_ n)) fun o => _) _
  have hc := Usize.checked_add_bv_spec at_ n
  cases hca : Usize.checked_add at_ n with
  | none =>
    rw [show lift (none : Option Usize) = ok none from rfl, bind_ok]
    exact gives_none _
  | some next =>
    rw [hca] at hc
    have hnext : next.val = at_.val + n.val := by simpa using hc.2.1
    rw [show lift (some next) = ok (some next) from rfl, bind_ok]
    change Gives (Std.bind (WR.read bytes next) fun o => _) _
    obtain ⟨o2, ho2, hq⟩ := hR next
    rw [ho2, bind_ok]
    rcases o2 with _ | ⟨vs, e⟩
    · exact gives_none _
    refine ⟨some ((v, vs), e), rfl, ?_⟩
    rintro w hw
    simp only [Option.some.injEq] at hw
    subst hw
    exact ⟨n, next, hD, hnext, hq _ rfl⟩

/-- Code that runs `m`, then `k` on what it gave: what `m` gives meets `Q`,
`k` meets `P` on nothing and on every value meeting `Q`. -/
theorem gives_bind {α β : Type} {m : Result (Option α)} {k : Option α → Result (Option β)}
    {Q : α → Prop} {P : β → Prop} (hm : Gives m Q) (hnone : Gives (k none) P)
    (hsome : ∀ a, Q a → Gives (k (some a)) P) : Gives (Std.bind m k) P := by
  obtain ⟨o, ho, hq⟩ := hm
  rw [ho, bind_ok]
  cases o with
  | none => exact hnone
  | some a => exact hsome a (hq a rfl)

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
#print axioms tuple_read_gives
#print axioms gives_bind
#print axioms pair_read_gives
#print axioms readFields_plain_last
#print axioms recordReads_last
#print axioms field_read_last

end CodecMeaning
