import FictionetLayerTcp
import Library
import TcpLayer.Effect.Ring.Wrap

/-! # `Ring::free_runs_mut`, the one place proofs read it

`free_runs_mut` lends the whole free room at the ring's end as two runs,
with the ring to build when the caller hands runs back (`handedBack`: the
runs handed back, or the runs lent when none are). The room starts at the
ring's end, wrapped (`ring::wrap`). A full ring lends nothing
(`FreeRunsMutRun.full`); room that ends inside the storage is the first
run, with an empty second (`within`); room that passes the end is the part
to the end, then the part from the storage's start (`around`).

`free_runs_mut_effect` states a run as `FreeRunsMutRun`. It is the only
proof that unfolds `ring.Ring.free_runs_mut`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The runs a caller hands back, or the runs lent when it hands none. -/
def handedBack (o : Option (Slice U8 × Slice U8)) (lent : Slice U8 × Slice U8) :
    Slice U8 × Slice U8 :=
  match o with
  | some runs => runs
  | none => lent

/-- A run of `free_runs_mut`. -/
inductive FreeRunsMutRun {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (r : ring.Ring B) :
    Option (Slice U8 × Slice U8) × (Option (Slice U8 × Slice U8) → ring.Ring B) → Prop
  /-- No room: nothing lent, and the ring is kept. -/
  | full {s : Slice U8} {room : Usize} {back : Option (Slice U8 × Slice U8) → ring.Ring B}
      (view : iR.as_ref r.storage = ok s)
      (free : Slice.len s - r.len = ok room)
      (zero : room = 0#usize)
      (kept : ∀ o, back o = r) :
      FreeRunsMutRun iR iM r (none, back)
  /-- The room ends inside the storage: the first run, and an empty second. -/
  | within {s : Slice U8} {room last at_ toEnd : Usize} {whole : Slice U8} {put : Slice U8 → B}
      {head tail : Slice U8} {join : Slice U8 × Slice U8 → Slice U8}
      {first past : Slice U8} {joinFirst : Slice U8 × Slice U8 → Slice U8}
      {second before : Slice U8} {joinSecond : Slice U8 × Slice U8 → Slice U8}
      {back : Option (Slice U8 × Slice U8) → ring.Ring B}
      (view : iR.as_ref r.storage = ok s)
      (free : Slice.len s - r.len = ok room)
      (nonzero : ¬ room = 0#usize)
      (held : r.start + r.len = ok last)
      (wrap : ring.wrap last (Slice.len s) = ok at_)
      (borrow : iM.as_mut r.storage = ok (whole, put))
      (cut : core.slice.Slice.split_at_mut whole at_ = ok ((head, tail), join))
      (after : Slice.len s - at_ = ok toEnd)
      (fits : room ≤ toEnd)
      (lendFirst : core.slice.Slice.split_at_mut tail room = ok ((first, past), joinFirst))
      (lendSecond : core.slice.Slice.split_at_mut head 0#usize = ok ((second, before), joinSecond))
      (handBack : ∀ o, back o = { r with storage := put (join (
        joinSecond ((handedBack o (first, second)).2, before),
        joinFirst ((handedBack o (first, second)).1, past))) }) :
      FreeRunsMutRun iR iM r (some (first, second), back)
  /-- The room passes the end: the part to the end, then the part from the start. -/
  | around {s : Slice U8} {room last at_ toEnd over : Usize} {whole : Slice U8}
      {put : Slice U8 → B} {head tail : Slice U8} {join : Slice U8 × Slice U8 → Slice U8}
      {second past : Slice U8} {joinSecond : Slice U8 × Slice U8 → Slice U8}
      {back : Option (Slice U8 × Slice U8) → ring.Ring B}
      (view : iR.as_ref r.storage = ok s)
      (free : Slice.len s - r.len = ok room)
      (nonzero : ¬ room = 0#usize)
      (held : r.start + r.len = ok last)
      (wrap : ring.wrap last (Slice.len s) = ok at_)
      (borrow : iM.as_mut r.storage = ok (whole, put))
      (cut : core.slice.Slice.split_at_mut whole at_ = ok ((head, tail), join))
      (after : Slice.len s - at_ = ok toEnd)
      (passes : ¬ room ≤ toEnd)
      (wrapped : room - toEnd = ok over)
      (lendSecond : core.slice.Slice.split_at_mut head over = ok ((second, past), joinSecond))
      (handBack : ∀ o, back o = { r with storage := put (join (
        joinSecond ((handedBack o (tail, second)).2, past),
        (handedBack o (tail, second)).1)) }) :
      FreeRunsMutRun iR iM r (some (tail, second), back)

/-- The octets a caller hands back leave the ring as long as it was. -/
theorem FreeRunsMutRun.len {B : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {r : ring.Ring B} {room : Option (Slice U8 × Slice U8)} {back : Option (Slice U8 × Slice U8) → ring.Ring B}
    (run : FreeRunsMutRun iR iM r (room, back)) (o : Option (Slice U8 × Slice U8)) : (back o).len = r.len := by
  cases run with
  | full _ _ _ kept => rw [kept]
  | within _ _ _ _ _ _ _ _ _ _ _ handBack => rw [handBack]
  | around _ _ _ _ _ _ _ _ _ _ _ handBack => rw [handBack]

/-- The effect lemma of `Ring::free_runs_mut`. -/
theorem free_runs_mut_effect {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (r : ring.Ring B)
    (res : Option (Slice U8 × Slice U8) × (Option (Slice U8 × Slice U8) → ring.Ring B)) :
    ring.Ring.free_runs_mut iR iM r = ok res ↔ FreeRunsMutRun iR iM r res := by
  unfold ring.Ring.free_runs_mut
  constructor
  · intro h
    obtain ⟨s, view, h⟩ := Library.bind_eq_ok.mp h
    obtain ⟨room, free, h⟩ := Library.bind_eq_ok.mp h
    by_cases zero : room = 0#usize
    · rw [ite_eq_left zero] at h
      rw [← Library.ok_inj h]
      exact .full view free zero (fun _ => rfl)
    · rw [ite_eq_right zero] at h
      obtain ⟨last, held, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨at_, wrap, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨⟨whole, put⟩, borrow, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨⟨⟨head, tail⟩, join⟩, cut, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨toEnd, after, h⟩ := Library.bind_eq_ok.mp h
      by_cases fits : room ≤ toEnd
      · rw [ite_eq_left fits] at h
        obtain ⟨⟨⟨first, past⟩, joinFirst⟩, lendFirst, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨⟨⟨second, before⟩, joinSecond⟩, lendSecond, h⟩ := Library.bind_eq_ok.mp h
        rw [← Library.ok_inj h]
        exact .within view free zero held wrap borrow cut after fits lendFirst lendSecond
          (fun o => by rcases o with _ | ⟨a, b⟩ <;> rfl)
      · rw [ite_eq_right fits] at h
        obtain ⟨over, wrapped, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨⟨⟨second, past⟩, joinSecond⟩, lendSecond, h⟩ := Library.bind_eq_ok.mp h
        rw [← Library.ok_inj h]
        exact .around view free zero held wrap borrow cut after fits wrapped lendSecond
          (fun o => by rcases o with _ | ⟨a, b⟩ <;> rfl)
  · intro run
    cases run with
    | full view free zero kept =>
      obtain rfl := funext kept
      simp only [view, free, ite_eq_left zero, bind_ok]
    | within view free nonzero held wrap borrow cut after fits lendFirst lendSecond handBack =>
      obtain rfl := funext handBack
      simp only [uncurry_apply_pair, view, free, ite_eq_right nonzero, held, wrap, borrow, cut, after, ite_eq_left fits, lendFirst,
        lendSecond, bind_ok]
      refine congrArg ok (Prod.ext rfl (funext fun o => ?_))
      rcases o with _ | ⟨a, b⟩ <;> rfl
    | around view free nonzero held wrap borrow cut after passes wrapped lendSecond handBack =>
      obtain rfl := funext handBack
      simp only [uncurry_apply_pair, view, free, ite_eq_right nonzero, held, wrap, borrow, cut, after, ite_eq_right passes, wrapped,
        lendSecond, bind_ok]
      refine congrArg ok (Prod.ext rfl (funext fun o => ?_))
      rcases o with _ | ⟨a, b⟩ <;> rfl

end TcpEffect
