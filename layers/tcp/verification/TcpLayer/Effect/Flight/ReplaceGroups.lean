import FictionetLayerTcp.Groups.flight_Flight_replace_groups
import Library

/-! # `Flight::replace_groups`, the one place proofs read it

Replaces the group range `[first..after)` with the non-empty elements of
`parts`, spilling `tail`, shifting the suffix, writing `parts`, and reloading
`tail` (or clearing when `new_len = 0`), leaving `self` unchanged when
`new_len > capacity` or `arena = none`.

`flight_replace_groups_effect` states a run as `ReplaceGroupsRun`. This is the
only file that unfolds `flight.Flight.replace_groups`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Optional spill of `self.tail` into `groups[index(head, capacity, len - 1)]`. -/
inductive SpillTail {E : Type _} (self : flight.Flight E) (una : U64)
    (groups : Slice assemble.Run) : Slice assemble.Run → Prop
  | skip (is_empty : self.len = 0#usize) :
      SpillTail self una groups groups
  | write {packed : assemble.Run} {last_off idx : Usize} {groups1 : Slice assemble.Run}
      (non_empty : self.len ≠ 0#usize)
      (pack_ok : flight.PacketRun.pack self.tail una = ok packed)
      (sub_ok : self.len - 1#usize = ok last_off)
      (idx_ok : flight.index self.head self.capacity last_off = ok idx)
      (upd_ok : Slice.update groups idx packed = ok groups1) :
      SpillTail self una groups groups1

/-- What a run of `Flight::replace_groups` answers. -/
inductive ReplaceGroupsRun {E : Type _}
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (first after_ : Usize)
    (parts : Slice flight.PacketRun) (una : U64) : flight.Flight E → Prop
  /-- Resulting length exceeds `capacity`: clears groups and cancels retry. -/
  | overflow {count removed base room : Usize} {self1 out : flight.Flight E}
      (count_ok : flight.count_non_empty parts = ok count)
      (rem_ok : after_ - first = ok removed)
      (base_ok : self.len - removed = ok base)
      (room_ok : self.capacity - base = ok room)
      (over : count > room)
      (clear_ok : flight.Flight.clear_groups self = ok self1)
      (cancel_ok : flight.Flight.cancel_retry self1 = ok out) :
      ReplaceGroupsRun eM self first after_ parts una out
  /-- No arena: returns `self` unchanged. -/
  | no_arena {count removed base room new_len : Usize}
      (count_ok : flight.count_non_empty parts = ok count)
      (rem_ok : after_ - first = ok removed)
      (base_ok : self.len - removed = ok base)
      (room_ok : self.capacity - base = ok room)
      (fits : ¬ count > room)
      (new_len_ok : base + count = ok new_len)
      (is_none : self.arena = none) :
      ReplaceGroupsRun eM self first after_ parts una self
  /-- Resulting table is empty (`new_len = 0`): writes arena and clears groups. -/
  | to_empty {count removed base room new_len : Usize} {arena : E}
      {groups groups1 groups2 groups3 : Slice assemble.Run}
      {as_mut_back : Slice assemble.Run → E} {out : flight.Flight E}
      (count_ok : flight.count_non_empty parts = ok count)
      (rem_ok : after_ - first = ok removed)
      (base_ok : self.len - removed = ok base)
      (room_ok : self.capacity - base = ok room)
      (fits : ¬ count > room)
      (new_len_ok : base + count = ok new_len)
      (is_some : self.arena = some arena)
      (as_mut_ok : eM.as_mut arena = ok (groups, as_mut_back))
      (spill : SpillTail self una groups groups1)
      (shift_ok : flight.shift_groups groups1 self.head self.capacity self.len after_ count removed =
        ok groups2)
      (write_ok : flight.write_parts groups2 self.head self.capacity first parts una = ok groups3)
      (is_zero : new_len = 0#usize)
      (clear_ok : flight.Flight.clear_groups { self with arena := some (as_mut_back groups3) } =
        ok out) :
      ReplaceGroupsRun eM self first after_ parts una out
  /-- Resulting table is non-empty: updates arena, `len`, and unpacked `tail`. -/
  | updated {count removed base room new_len last_off idx : Usize} {arena : E}
      {groups groups1 groups2 groups3 : Slice assemble.Run}
      {as_mut_back : Slice assemble.Run → E} {slot : assemble.Run} {tail' : flight.PacketRun}
      (count_ok : flight.count_non_empty parts = ok count)
      (rem_ok : after_ - first = ok removed)
      (base_ok : self.len - removed = ok base)
      (room_ok : self.capacity - base = ok room)
      (fits : ¬ count > room)
      (new_len_ok : base + count = ok new_len)
      (is_some : self.arena = some arena)
      (as_mut_ok : eM.as_mut arena = ok (groups, as_mut_back))
      (spill : SpillTail self una groups groups1)
      (shift_ok : flight.shift_groups groups1 self.head self.capacity self.len after_ count removed =
        ok groups2)
      (write_ok : flight.write_parts groups2 self.head self.capacity first parts una = ok groups3)
      (non_zero : new_len ≠ 0#usize)
      (last_ok : new_len - 1#usize = ok last_off)
      (idx_ok : flight.index self.head self.capacity last_off = ok idx)
      (read_ok : Slice.index_usize groups3 idx = ok slot)
      (unpack_ok : flight.PacketRun.unpack slot = ok tail') :
      ReplaceGroupsRun eM self first after_ parts una
        { self with arena := some (as_mut_back groups3), len := new_len, tail := tail' }

/-- The effect lemma of `Flight::replace_groups`, the only proof that unfolds it. -/
theorem flight_replace_groups_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (first after_ : Usize)
    (parts : Slice flight.PacketRun) (una : U64) (out : flight.Flight E) :
    flight.Flight.replace_groups eR eM self first after_ parts una = ok out ↔
      ReplaceGroupsRun eM self first after_ parts una out := by
  constructor
  · intro h
    unfold flight.Flight.replace_groups at h
    obtain ⟨count, hcnt, h⟩ := Library.bind_ok_inv h
    obtain ⟨removed, hrem, h⟩ := Library.bind_ok_inv h
    obtain ⟨base, hbase, h⟩ := Library.bind_ok_inv h
    obtain ⟨room, hroom, h⟩ := Library.bind_ok_inv h
    by_cases hover : count > room
    · simp only [hover, ↓reduceIte] at h
      obtain ⟨self1, hcl, hcan⟩ := Library.bind_ok_inv h
      exact .overflow hcnt hrem hbase hroom hover hcl hcan
    · simp only [hover, ↓reduceIte] at h
      obtain ⟨new_len, hnl, h⟩ := Library.bind_ok_inv h
      cases ha : self.arena with
      | none =>
        simp only [ha] at h
        cases Library.ok_inj h
        exact .no_arena hcnt hrem hbase hroom hover hnl ha
      | some arena =>
        simp only [ha] at h
        obtain ⟨⟨groups, back⟩, hmut, h⟩ := Library.bind_ok_inv h
        obtain ⟨groups1, hsp, h⟩ := Library.bind_ok_inv h
        have hspill : SpillTail self una groups groups1 := by
          by_cases he : self.len = 0#usize
          · simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hsp
            cases Library.ok_inj hsp
            exact .skip he
          · have hne : (self.len != 0#usize) = true := bne_iff_ne.mpr he
            simp only [hne, ↓reduceIte] at hsp
            obtain ⟨packed, hpack, hsp⟩ := Library.bind_ok_inv hsp
            obtain ⟨loff, hsub, hsp⟩ := Library.bind_ok_inv hsp
            obtain ⟨idx, hidx, hupd⟩ := Library.bind_ok_inv hsp
            exact .write he hpack hsub hidx hupd
        obtain ⟨groups2, hsh, h⟩ := Library.bind_ok_inv h
        obtain ⟨groups3, hwr, h⟩ := Library.bind_ok_inv h
        by_cases hz : new_len = 0#usize
        · simp only [hz, ↓reduceIte] at h
          exact .to_empty hcnt hrem hbase hroom hover hnl ha hmut hspill hsh hwr hz h
        · simp only [hz, ↓reduceIte] at h
          obtain ⟨loff, hloff, h⟩ := Library.bind_ok_inv h
          obtain ⟨idx, hidx, h⟩ := Library.bind_ok_inv h
          obtain ⟨slot, hread, h⟩ := Library.bind_ok_inv h
          obtain ⟨pr, hunpack, h⟩ := Library.bind_ok_inv h
          cases Library.ok_inj h
          exact .updated hcnt hrem hbase hroom hover hnl ha hmut hspill hsh hwr hz hloff hidx hread
            hunpack
  · intro run
    unfold flight.Flight.replace_groups
    have evalSpill : ∀ {groups groups1}, SpillTail self una groups groups1 →
        (if self.len != 0#usize then do
          let r ← flight.PacketRun.pack self.tail una
          let i1 ← self.len - 1#usize
          let i2 ← flight.index self.head self.capacity i1
          Slice.update groups i2 r
        else ok groups) = ok groups1 := by
      intro _ _ hs
      match hs with
      | .skip (is_empty := he) =>
        simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      | .write (non_empty := he) (pack_ok := hp) (sub_ok := hsub) (idx_ok := hidx)
          (upd_ok := hupd) =>
        have hne : (self.len != 0#usize) = true := bne_iff_ne.mpr he
        simp only [hne, ↓reduceIte, hp, bind_ok, hsub, hidx, hupd]
    match run with
    | .overflow (count_ok := hc) (rem_ok := hr) (base_ok := hb) (room_ok := hrm)
        (over := ho) (clear_ok := hcl) (cancel_ok := hcan) =>
      simp only [hc, bind_ok, hr, hb, hrm, ho, ↓reduceIte, hcl, hcan]
    | .no_arena (count_ok := hc) (rem_ok := hr) (base_ok := hb) (room_ok := hrm)
        (fits := hf) (new_len_ok := hnl) (is_none := ha) =>
      simp only [hc, bind_ok, hr, hb, hrm, hf, ↓reduceIte, hnl, ha]
    | .to_empty (count_ok := hc) (rem_ok := hr) (base_ok := hb) (room_ok := hrm)
        (fits := hf) (new_len_ok := hnl) (is_some := ha) (as_mut_ok := hmut) (spill := hsp)
        (shift_ok := hsh) (write_ok := hwr) (is_zero := hz) (clear_ok := hcl) =>
      rw [hc, bind_ok, hr, bind_ok, hb, bind_ok, hrm, bind_ok, ite_eq_right hf, hnl, bind_ok]
      simp only [ha, hmut, bind_ok, uncurry_apply_pair, evalSpill hsp, hsh, hwr, hz, ↓reduceIte]
      exact hcl
    | .updated (count_ok := hc) (rem_ok := hr) (base_ok := hb) (room_ok := hrm)
        (fits := hf) (new_len_ok := hnl) (is_some := ha) (as_mut_ok := hmut) (spill := hsp)
        (shift_ok := hsh) (write_ok := hwr) (non_zero := hnz) (last_ok := hl)
        (idx_ok := hidx) (read_ok := hread) (unpack_ok := hunpack) =>
      rw [hc, bind_ok, hr, bind_ok, hb, bind_ok, hrm, bind_ok, ite_eq_right hf, hnl, bind_ok]
      simp only [ha, hmut, bind_ok, uncurry_apply_pair, evalSpill hsp, hsh, hwr, hnz, ↓reduceIte,
        hl, hidx, hread, hunpack]

end TcpEffect
