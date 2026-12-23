import LinkLayer.Effect.MarkFree.UpCapacity
import LinkLayer.Record.SameTactic

/-! # `Link::queue_up`, the one place proofs read it

`Link::queue_up` puts a notice on the ring of notices owed up, in the place
after the last one, when fewer than `limit` wait there; otherwise it answers
`false` and changes nothing. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type _} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- `QueueUp mem s item limit b s'`: `queue_up` on `s` answers `b` and leaves `s'`. -/
inductive QueueUp (s : Link M A N O N6 R6 D6 Ow OU) (item : OwedUp) (limit : Usize) :
    Bool → Link M A N O N6 R6 D6 Ow OU → Prop
  /-- `limit` notices wait already: nothing changes. -/
  | full (full : limit.val ≤ s.owed_up_len.val) : QueueUp s item limit false s
  /-- The notice goes in `place`, the first free one of the ring's `capacity`. -/
  | queued {capacity place len : Usize} {ring ring' : Slice OwedUp} {back : Slice OwedUp → OU}
      (room : s.owed_up_len.val < limit.val)
      (places : Link.up_capacity mem s = ok capacity)
      (fits : s.owed_up_start.val + s.owed_up_len.val ≤ Usize.max)
      (next : place.val =
        if capacity.val ≤ s.owed_up_start.val + s.owed_up_len.val
        then s.owed_up_start.val + s.owed_up_len.val - capacity.val
        else s.owed_up_start.val + s.owed_up_len.val)
      (read : mem.coreconvertAsMutSelf_OwedUpSliceOwedUpInst.as_mut s.owed_up = ok (ring, back))
      (write : Slice.update ring place item = ok ring')
      (count : len.val = s.owed_up_len.val + 1) :
      QueueUp s item limit true { s with owed_up := back ring', owed_up_len := len }

theorem queue_up_effect (s : Link M A N O N6 R6 D6 Ow OU) (item : OwedUp) (limit : Usize)
    (b : Bool) (s' : Link M A N O N6 R6 D6 Ow OU) :
    Link.queue_up mem s item limit = ok (b, s') ↔ QueueUp mem s item limit b s' := by
  unfold Link.queue_up
  constructor
  · intro run
    by_cases room : s.owed_up_len < limit
    · rw [ite_eq_left room] at run
      obtain ⟨capacity, places, run⟩ := Library.bind_ok_inv run
      obtain ⟨past, sum, run⟩ := Library.bind_ok_inv run
      obtain ⟨place, wrapped, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨ring, back⟩, read, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨ring', write, run⟩ := Library.bind_ok_inv run
      obtain ⟨len, count, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      have sumVal := Library.add_val sum
      refine .queued room places (by scalar_tac) ?_ read write
        (by simpa using Library.add_val count)
      by_cases wraps : past ≥ capacity
      · rw [ite_eq_left wraps] at wrapped
        have := Library.sub_val wrapped
        have wrapsVal : capacity.val ≤ past.val := wraps
        rw [ite_eq_left (by omega)]; omega
      · rw [ite_eq_right wraps] at wrapped
        cases Library.ok_inj wrapped
        have wrapsVal : ¬ capacity.val ≤ past.val := wraps
        rw [ite_eq_right (by omega)]; exact sumVal
    · rw [ite_eq_right room] at run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .full (Nat.le_of_not_lt room)
  · intro effect
    cases effect with
    | full full => rw [ite_eq_right (show ¬ s.owed_up_len < limit from Nat.not_lt.mpr full)]
    | @queued capacity place len ring ring' back room places fits next read write count =>
      rw [ite_eq_left (show s.owed_up_len < limit from room), places, Std.bind_ok]
      obtain ⟨past, sum, sumVal⟩ := Library.usize_add_ok s.owed_up_start s.owed_up_len fits
      rw [sum, Std.bind_ok]
      have wrapped : (if past ≥ capacity then past - capacity else ok past) = ok place := by
        by_cases wraps : past ≥ capacity
        · have wrapsVal : capacity.val ≤ past.val := wraps
          rw [ite_eq_left (by omega)] at next
          obtain ⟨rest, sub, restVal⟩ := Library.sub_ok past capacity wrapsVal
          rw [ite_eq_left wraps, sub, UScalar.eq_of_val_eq (show rest.val = place.val by omega)]
        · have wrapsVal : ¬ capacity.val ≤ past.val := wraps
          rw [ite_eq_right (by omega)] at next
          rw [ite_eq_right wraps, UScalar.eq_of_val_eq (show past.val = place.val by omega)]
      rw [wrapped, Std.bind_ok, read, Std.bind_ok, Std.uncurry_apply_pair, write, Std.bind_ok]
      obtain ⟨more, add, moreVal⟩ :=
        Library.usize_add_ok s.owed_up_len 1#usize (by have := len.hBounds; scalar_tac)
      rw [add, Std.bind_ok, UScalar.eq_of_val_eq (show more.val = len.val by simpa [count] using moreVal)]

/-- Queue insertion changes only the ring and its length. -/
theorem queue_up_frame {s s' : Link M A N O N6 R6 D6 Ow OU} {item : OwedUp} {limit : Usize}
    {b : Bool} (run : Link.queue_up mem s item limit = ok (b, s')) :
    s' = { s with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } := by
  cases (queue_up_effect mem s item limit b s').mp run <;> rfl

/-- `Link::queue_up` changes the ring of notices owed up and its length alone. -/
theorem queue_up_keeps_parts {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) {s s' : Link M A N O N6 R6 D6 Ow OU} {item : OwedUp}
    {limit : Usize} {b : Bool} (run : Link.queue_up mem s item limit = ok (b, s')) :
    LinkRecord.Keeps [.owedUp, .owedUpLen] s s' := by
  frame_same [queue_up_frame mem run]

/-- It reads the ring of notices owed up alone. -/
theorem queue_up_reads {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {a b : Link M A N O N6 R6 D6 Ow OU} (ring : b.owed_up = a.owed_up) (start : b.owed_up_start = a.owed_up_start)
    (count : b.owed_up_len = a.owed_up_len) (item : OwedUp) (limit : Usize) :
    Link.queue_up mem b item limit = Link.queue_up mem a item limit >>= fun r =>
      ok (r.1, { b with owed_up := r.2.owed_up, owed_up_len := r.2.owed_up_len }) := by
  unfold Link.queue_up
  rw [ring, start, count, up_capacity_same mem ring]
  by_cases room : a.owed_up_len < limit
  · rw [ite_eq_left room, ite_eq_left room]
    simp only [bind_tc_eq, Std.bind_assoc]
    refine LinkMarkFree.bind_congr' fun _ => LinkMarkFree.bind_congr' fun _ => LinkMarkFree.bind_congr' fun _ =>
      LinkMarkFree.bind_congr' fun taken => ?_
    obtain ⟨_, _⟩ := taken
    simp only [Std.uncurry_apply_pair, Std.bind_assoc, Std.bind_ok]
  · rw [ite_eq_right room, ite_eq_right room, bind_tc_eq, Std.bind_ok, ← ring, ← start, ← count]

end LinkEffect

namespace LinkMarkFree

/-- `Link.queue_up` with the deferral mark cleared on what it returns. -/
def queueUpN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (item : OwedUp) (limit : Usize) : Result (Bool × Link M A N O N6 R6 D6 Ow OU) :=
  Link.queue_up mem self item limit >>= fun r => ok (markSnd .Never r)

/-- `Link.queue_up` is mark-free. -/
theorem queueUp_mark {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When) (item : OwedUp) (limit : Usize) :
    Link.queue_up mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) item limit = (queueUpN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) item limit >>= fun r => ok (markSnd d r)) := by
  unfold queueUpN
  mark_free [upCapacity_mark, Link.queue_up]

end LinkMarkFree
