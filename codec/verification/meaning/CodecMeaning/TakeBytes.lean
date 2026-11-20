module

public import CodecMeaning

@[expose] public section

/-! # Taking bytes one at a time

`takeBytes` gives a parser bytes one at a time through its translated
`byte` until it is full or they end: the count taken and the state left,
or the failure `byte` gives. A parser's `run` that takes a prefix at once
is right when `takeBytes` on that prefix takes all of it and leaves the
state `run` leaves (`RunTakes`). `RunTakes.feed`: when `byte` never
fails, that is the law `Lawful` states for `run`, against `feed`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs

namespace CodecMeaning

variable {P : Type}

/-- The bytes `byte` takes one at a time from `s` until `full` or their
end: the count taken and the state left, or the failure `byte` gives. -/
def takeBytes (PI : parse.Bytewise P) (full : P → Bool) : P → List U8 → Result (Nat × P)
  | s, [] => ok (0, s)
  | s, b :: l =>
    if full s then ok (0, s)
    else do
      let t ← PI.byte s b
      let p ← takeBytes PI full t l
      ok (p.1 + 1, p.2)

/-- A full state takes nothing. -/
theorem takeBytes_full (PI : parse.Bytewise P) (full : P → Bool) (s : P) (l : List U8)
    (h : full s = true) : takeBytes PI full s l = ok (0, s) := by
  cases l <;> simp [takeBytes, h]

/-- A state that is not full gives the first byte to `byte`. -/
theorem takeBytes_cons (PI : parse.Bytewise P) (full : P → Bool) (s : P) (b : U8)
    (l : List U8) (h : full s = false) :
    takeBytes PI full s (b :: l) = (do
      let t ← PI.byte s b
      let p ← takeBytes PI full t l
      ok (p.1 + 1, p.2)) := by
  simp [takeBytes, h]

/-- When `byte` never fails, `takeBytes` takes what `feed` takes and
leaves what it leaves. -/
theorem takeBytes_feed (PI : parse.Bytewise P) (full : P → Bool) (byte : P → U8 → P)
    (hbyte : ∀ s b, PI.byte s b = ok (byte s b)) :
    ∀ (s : P) (l : List U8), ∃ n, takeBytes PI full s l = ok (n, (feed full byte s l).1) ∧
      (feed full byte s l).2 = l.drop n
  | s, [] => ⟨0, by simp [takeBytes, feed]⟩
  | s, b :: l => by
    cases hf : full s with
    | true => exact ⟨0, by simp [takeBytes, feed, hf]⟩
    | false =>
      obtain ⟨n, hn, hrest⟩ := takeBytes_feed PI full byte hbyte (byte s b) l
      refine ⟨n + 1, ?_, ?_⟩
      · rw [takeBytes_cons PI full s b l hf, hbyte, bind_ok, hn, bind_ok]
        simp [feed, hf]
      · simp [feed, hf, hrest]

/-- `run` from a state that is not full takes a prefix of what it is given
and leaves the state that `byte` leaves taking that prefix one byte at a
time, every byte of it taken. Stated against the translated `byte`, so it
holds whether or not `byte` can fail. -/
def RunTakes (PI : parse.Bytewise P) (full : P → Bool) : Prop :=
  ∀ s (r : Slice U8), full s = false →
    ∃ n t, PI.run s r = ok (n, t) ∧ n.val ≤ r.val.length ∧
      takeBytes PI full s (r.val.take n.val) = ok (n.val, t)

/-- With a `byte` that never fails, `RunTakes` is `Lawful`'s law for `run`:
`feed` takes the prefix whole and leaves the state `run` leaves. -/
theorem RunTakes.feed {PI : parse.Bytewise P} {full : P → Bool} (h : RunTakes PI full)
    (byte : P → U8 → P) (hbyte : ∀ s b, PI.byte s b = ok (byte s b)) (s : P) (r : Slice U8)
    (hs : full s = false) :
    ∃ n t, PI.run s r = ok (n, t) ∧ n.val ≤ r.val.length ∧
      CodecInputProofs.feed full byte s (r.val.take n.val) = (t, []) := by
  obtain ⟨n, t, hrun, hle, htake⟩ := h s r hs
  obtain ⟨m, hm, hrest⟩ := takeBytes_feed PI full byte hbyte s (r.val.take n.val)
  rw [htake, ok.injEq, Prod.mk.injEq] at hm
  refine ⟨n, t, hrun, hle, ?_⟩
  rw [Prod.ext_iff]
  refine ⟨hm.2.symm, ?_⟩
  rw [hrest, ← hm.1, List.drop_eq_nil_of_le (by simp)]

end CodecMeaning
