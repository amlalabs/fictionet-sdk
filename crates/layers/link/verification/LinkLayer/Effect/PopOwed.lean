import FictionetLayerLink
import Library
import LinkLayer.Record.SameTactic

/-! # `Link::pop_owed`, the one place proofs read it

`Link::pop_owed` takes the frame in place `offset` off the ring of frames
owed. The first one goes by moving the ring's start; for a later one the
frames after it move up by one place. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- `PopOwed mem s offset item s'`: `pop_owed` on `s` answers `item` and leaves `s'`. -/
inductive PopOwed (s : Link M A N O N6 R6 D6 Ow OU) (offset : Usize) (item : Owed) :
    Link M A N O N6 R6 D6 Ow OU → Prop
  /-- The first frame: the ring starts one place later. -/
  | first {ring : Slice Owed} {place start len : Usize} (front : offset = 0#usize)
      (read : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring)
      (at_ : ring_at s.owed_start offset ring.len = ok place)
      (found : Slice.index_usize ring place = ok item)
      (next : after s.owed_start ring.len = ok start)
      (count : len.val + 1 = s.owed_len.val) :
      PopOwed s offset item { s with owed_start := start, owed_len := len }
  /-- A later frame: those behind it move up. -/
  | later {ring places moved : Slice Owed} {back : Slice Owed → Ow} {place len : Usize}
      (behind : offset ≠ 0#usize)
      (read : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring)
      (at_ : ring_at s.owed_start offset ring.len = ok place)
      (found : Slice.index_usize ring place = ok item)
      (write : mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed = ok (places, back))
      (shift : shift_owed places s.owed_start s.owed_len offset = ok moved)
      (count : len.val + 1 = s.owed_len.val) :
      PopOwed s offset item { s with owed := back moved, owed_len := len }

theorem pop_owed_effect (s : Link M A N O N6 R6 D6 Ow OU) (offset : Usize) (item : Owed)
    (s' : Link M A N O N6 R6 D6 Ow OU) :
    Link.pop_owed mem s offset = ok (item, s') ↔ PopOwed mem s offset item s' := by
  have one : (1#usize).val = 1 := rfl
  unfold Link.pop_owed
  constructor
  · intro run
    obtain ⟨ring, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨place, at_, run⟩ := Library.bind_ok_inv run
    obtain ⟨found, get, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨owed, start⟩, moved, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨len, sub, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    have count : len.val + 1 = s.owed_len.val := by
      have := Library.sub_ok_val sub
      omega
    by_cases front : offset = 0#usize
    · rw [ite_eq_left front] at moved
      obtain ⟨start', next, moved⟩ := Library.bind_ok_inv moved
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj moved
      exact .first front read at_ get next count
    · rw [ite_eq_right front] at moved
      obtain ⟨⟨places, back⟩, write, moved⟩ := Library.bind_ok_inv moved
      simp only [Std.uncurry_apply_pair] at moved
      obtain ⟨shifted, shift, moved⟩ := Library.bind_ok_inv moved
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj moved
      exact .later front read at_ get write shift count
  · intro effect
    have less {len : Usize} (count : len.val + 1 = s.owed_len.val) :
        s.owed_len - 1#usize = ok len := by
      obtain ⟨rest, sub, restVal⟩ := Library.sub_ok s.owed_len 1#usize (by omega)
      rw [sub, UScalar.eq_of_val_eq (show rest.val = len.val by omega)]
    cases effect with
    | first front read at_ found next count =>
      simp only [read, at_, found, next, less count, ite_eq_left front, Std.bind_ok,
        Std.uncurry_apply_pair]
    | later behind read at_ found write shift count =>
      simp only [read, at_, found, write, shift, less count, ite_eq_right behind, Std.bind_ok,
        Std.uncurry_apply_pair]

/-- `Link::pop_owed` changes the ring of frames owed, its start and its length alone. -/
theorem pop_owed_keeps_parts {s s' : Link M A N O N6 R6 D6 Ow OU} {offset : Usize} {item : Owed}
    (run : Link.pop_owed mem s offset = ok (item, s')) :
    LinkRecord.Keeps [.owed, .owedStart, .owedLen] s s' := by
  cases (pop_owed_effect mem s offset item s').mp run <;> frame_same

/-- One frame fewer is owed. -/
theorem pop_owed_len {s s' : Link M A N O N6 R6 D6 Ow OU} {offset : Usize} {item : Owed}
    (run : Link.pop_owed mem s offset = ok (item, s')) :
    s'.owed_len.val + 1 = s.owed_len.val := by
  cases (pop_owed_effect mem s offset item s').mp run <;> assumption

/-- What `pop_owed` reads and writes besides the count: the frame, the ring and its start. -/
def popRing (s : Link M A N O N6 R6 D6 Ow OU) (offset : Usize) : Result (Owed × Ow × Usize) := do
  let ring ← mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed
  let place ← ring_at s.owed_start offset ring.len
  let item ← Slice.index_usize ring place
  let (owed, start) ←
    if offset = 0#usize then do
      let next ← after s.owed_start ring.len
      ok (s.owed, next)
    else do
      let (places, back) ← mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed
      let moved ← shift_owed places s.owed_start s.owed_len offset
      ok (back moved, s.owed_start)
  ok (item, owed, start)

/-- `Link::pop_owed` with the new count known, whatever the memory answers. -/
theorem pop_owed_split (s : Link M A N O N6 R6 D6 Ow OU) (offset len : Usize)
    (less : s.owed_len - 1#usize = ok len) :
    Link.pop_owed mem s offset = popRing mem s offset >>= fun p =>
      ok (p.1, { s with owed := p.2.1, owed_start := p.2.2, owed_len := len }) := by
  unfold Link.pop_owed popRing
  simp only [less, Std.bind_assoc, Std.bind_ok, bind_tc_eq]
  refine congrArg (Std.bind _) (funext fun ring => congrArg (Std.bind _) (funext fun place =>
    congrArg (Std.bind _) (funext fun item => congrArg (Std.bind _) (funext fun moved => ?_))))
  obtain ⟨owed, start⟩ := moved
  simp only [Std.uncurry_apply_pair, Std.bind_ok]

end LinkEffect
