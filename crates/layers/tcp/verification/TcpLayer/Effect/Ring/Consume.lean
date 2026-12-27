import FictionetLayerTcp
import Library
import TcpLayer.Effect.Ring.Wrap
import TcpLayer.Lemmas.Data.Ring.UpTo

/-! # `Ring::consume`, the one place proofs read it

`consume` drops `count` bytes from the front, at most the bytes held: the
length shrinks by that many and, in a ring with storage, the start moves on
by that many, wrapped (`ring::wrap`).

`consume_effect` states a run as `ConsumeRun`. It is the only proof that
unfolds `ring.Ring.consume`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- A run of `consume`. -/
inductive ConsumeRun {B : Type} (iR : core.convert.AsRef B (Slice U8)) (r : ring.Ring B)
    (count : Usize) : ring.Ring B → Prop
  /-- Storage to move round: the start moves on, wrapped. -/
  | around {s : Slice U8} {left moved start : Usize}
      (view : iR.as_ref r.storage = ok s)
      (rest : r.len - upTo count r.len = ok left)
      (pos : Slice.len s > 0#usize)
      (advance : r.start + upTo count r.len = ok moved)
      (wrap : ring.wrap moved (Slice.len s) = ok start) :
      ConsumeRun iR r count { r with start := start, len := left }
  /-- No storage: only the length shrinks. -/
  | bare {s : Slice U8} {left : Usize}
      (view : iR.as_ref r.storage = ok s)
      (rest : r.len - upTo count r.len = ok left)
      (zero : ¬ Slice.len s > 0#usize) :
      ConsumeRun iR r count { r with len := left }

/-- The effect lemma of `Ring::consume`. -/
theorem consume_effect {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (r : ring.Ring B) (count : Usize)
    (r' : ring.Ring B) :
    ring.Ring.consume iR iM r count = ok r' ↔ ConsumeRun iR r count r' := by
  unfold ring.Ring.consume
  constructor
  · intro h
    obtain ⟨s, view, h⟩ := Library.bind_eq_ok.mp h
    obtain ⟨taken, ht, h⟩ := Library.bind_eq_ok.mp h
    obtain rfl := upTo_of ht
    obtain ⟨left, rest, h⟩ := Library.bind_eq_ok.mp h
    by_cases pos : Slice.len s > 0#usize
    · rw [ite_eq_left pos] at h
      obtain ⟨moved, advance, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨start, wrap, h⟩ := Library.bind_eq_ok.mp h
      rw [← Library.ok_inj h]
      exact .around view rest pos advance wrap
    · rw [ite_eq_right pos] at h
      rw [← Library.ok_inj h]
      exact .bare view rest pos
  · intro run
    cases run with
    | around view rest pos advance wrap =>
      simp only [view, rest, advance, wrap, upTo_ok, bind_ok, ite_eq_left pos]
    | bare view rest zero =>
      simp only [view, rest, upTo_ok, bind_ok, ite_eq_right zero]

/-- The length removed by a successful consume is limited by the bytes present. -/
theorem consume_len {B : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {before after : ring.Ring B} {count : Usize}
    (run : ring.Ring.consume iR iM before count = ok after) :
    after.len.val = before.len.val - min count.val before.len.val := by
  have length {left : Usize} (rest : before.len - upTo count before.len = ok left) :
      left.val = before.len.val - min count.val before.len.val := by
    obtain ⟨_, difference⟩ := Library.sub_ok_val rest
    simpa only [upTo_val] using difference
  cases (consume_effect iR iM before count after).mp run with
  | around _ rest _ _ _ => exact length rest
  | bare _ rest _ => exact length rest

/-- The start moves up by no more than was asked for. -/
theorem consume_start {B : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {before after : ring.Ring B} {count : Usize}
    (run : ring.Ring.consume iR iM before count = ok after) :
    after.start.val ≤ before.start.val + count.val := by
  cases (consume_effect iR iM before count after).mp run with
  | around _ _ _ advance wrap =>
    have moved := Library.add_val advance
    rw [upTo_val] at moved
    dsimp only
    cases (wrap_effect _ _ _).mp wrap with
    | inside _ => omega
    | past _ back => have := Library.sub_val back; omega
  | bare _ _ _ => exact Nat.le_add_right _ _

end TcpEffect
