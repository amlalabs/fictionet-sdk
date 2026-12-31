import TcpLayer.Effect.Flight.InitializeCapacity
import TcpLayer.Effect.Flight.DropSmall
import FictionetLayerTcp.Groups.flight_Flight_replace_groups
import TcpLayer.Effect.Flight.CancelRetry
import TcpLayer.Effect.Flight.ClearGroups
import TcpLayer.Effect.Flight.SmallestMss
import TcpLayer.Effect.Flight.SmallestPathMss
import Library

/-! # `Flight::replace_groups`, the one place proofs read it

Replaces the groups `first..after_` with the non-empty elements of `parts`.
When the table is too small, `drop_small` first makes room (`FreeRoom`), by the
groups of packets that fit every path and then by those that fit every path a
notice tells of; when that is not enough, all groups go and the retry with them. Otherwise `tail` is
stored, the suffix moves, `parts` are written and `tail` is loaded again.

`flight_replace_groups_effect` states a run as `ReplaceGroupsRun`. This is the
only file that unfolds `flight.Flight.replace_groups`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The room `replace_groups` makes by packets of at most `small` octets, and the place of the first group replaced. -/
inductive FreeRoom {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (first : Usize) (after_ : Result Usize) (size : Usize) (small : U64) :
    flight.Flight E × Usize → Prop
  | drop {excess end_ before first1 : Usize} {out : flight.Flight E}
      (over : size > self.capacity)
      (excess_ok : size - self.capacity = ok excess)
      (after_ok : after_ = ok end_)
      (drop_ok : flight.Flight.drop_small eR eM self excess first end_ small = ok (before, out))
      (first_ok : first - before = ok first1) :
      FreeRoom eR eM self first after_ size small (out, first1)
  | keep (fits : ¬ size > self.capacity) :
      FreeRoom eR eM self first after_ size small (self, first)

/-- Making room keeps the path retry. -/
theorem FreeRoom.retry_fields {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {self self1 : flight.Flight E} {first size first1 : Usize} {after_ : Result Usize} {small : U64}
    (free : FreeRoom eR eM self first after_ size small (self1, first1)) : FlightRetryFields self self1 := by
  cases free with
  | drop _ _ _ drop_ok =>
    cases (flight_drop_small_effect eR eM self _ first _ small _).mp drop_ok <;> exact ⟨rfl, rfl, rfl⟩
  | keep => exact ⟨rfl, rfl, rfl⟩

/-- `tail` stored among the runs `groups`. -/
inductive SpillRuns {E : Type _} (self : flight.Flight E) (groups : Slice assemble.Run) :
    Slice assemble.Run → Prop
  | skip (is_empty : self.len = 0#usize) : SpillRuns self groups groups
  | write {lastOff last : Usize} {groups1 : Slice assemble.Run}
      (non_empty : self.len ≠ 0#usize)
      (sub_ok : self.len - 1#usize = ok lastOff)
      (last_ok : flight.index self.head self.capacity lastOff = ok last)
      (store_ok : flight.store groups last self.tail = ok groups1) :
      SpillRuns self groups groups1

/-- The table with the `newLen` groups of the runs `groups`, the last one loaded into `tail`. -/
inductive ReloadTail {E : Type _} (self : flight.Flight E) (groups : Slice assemble.Run)
    (newLen : Usize) : flight.Flight E → Prop
  | empty (is_zero : newLen = 0#usize) :
      ReloadTail self groups newLen
        { self with len := 0#usize, tail := { self.tail with packet_len := 0#u64 } }
  | last {lastOff last : Usize} {tail : flight.PacketRun}
      (non_zero : newLen ≠ 0#usize)
      (sub_ok : newLen - 1#usize = ok lastOff)
      (last_ok : flight.index self.head self.capacity lastOff = ok last)
      (load_ok : flight.load groups last = ok tail) :
      ReloadTail self groups newLen { self with len := newLen, tail }

/-- The table with `count` parts in the place of the groups `first..after_`. -/
inductive ReplaceWritten {E : Type _} (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (first after_ count removed base room : Usize)
    (parts : Slice flight.PacketRun) : flight.Flight E → Prop
  /-- The parts have no room: all groups go, and the retry. -/
  | overflow (over : count > room) :
      ReplaceWritten eM self first after_ count removed base room parts
        (flightCancelled
          { self with len := 0#usize, tail := { self.tail with packet_len := 0#u64 } })
  | no_arena {newLen : Usize}
      (fits : ¬ count > room)
      (newLen_ok : base + count = ok newLen)
      (is_none : self.arena = none) :
      ReplaceWritten eM self first after_ count removed base room parts self
  | written {newLen : Usize} {arena : E} {groups groups1 groups2 groups3 : Slice assemble.Run}
      {back : Slice assemble.Run → E} {out : flight.Flight E}
      (fits : ¬ count > room)
      (newLen_ok : base + count = ok newLen)
      (is_some : self.arena = some arena)
      (as_mut_ok : eM.as_mut arena = ok (groups, back))
      (spill : SpillRuns self groups groups1)
      (shift_ok : flight.shift_groups groups1 self.head self.capacity self.len after_ count
        removed = ok groups2)
      (write_ok : flight.write_parts groups2 self.head self.capacity first parts = ok groups3)
      (reload : ReloadTail { self with arena := some (back groups3) } groups3 newLen out) :
      ReplaceWritten eM self first after_ count removed base room parts out

/-- What a run of `Flight::replace_groups` answers. `count` parts take the place of `removed`
groups at `first2` in the table `self2`. -/
inductive ReplaceGroupsRun {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (first after_ : Usize)
    (parts : Slice flight.PacketRun) : flight.Flight E → Prop
  | mk {count removed rest size first1 rest1 size1 first2 after2 base room : Usize}
      {self1 self2 out : flight.Flight E}
      (count_ok : flight.count_non_empty parts = ok count)
      (removed_ok : after_ - first = ok removed)
      (rest_ok : self.len - removed = ok rest)
      (size_ok : rest + count = ok size)
      (free : FreeRoom eR eM self first (ok after_) size 16#u64 (self1, first1))
      (rest1_ok : self1.len - removed = ok rest1)
      (size1_ok : rest1 + count = ok size1)
      (more : FreeRoom eR eM self1 first1 (first1 + removed) size1 500#u64 (self2, first2))
      (after_ok : first2 + removed = ok after2)
      (base_ok : self2.len - removed = ok base)
      (room_ok : self2.capacity - base = ok room)
      (written : ReplaceWritten eM self2 first2 after2 count removed base room parts out) :
      ReplaceGroupsRun eR eM self first after_ parts out

private theorem free_room_iff {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (first rest count size : Usize) (after_ : Result Usize) (small : U64)
    (size_ok : rest + count = ok size) (out : flight.Flight E × Usize) :
    (if size > self.capacity then do
        let i2 ← rest + count
        let excess ← i2 - self.capacity
        let end_ ← after_
        let (i3, self2) ← flight.Flight.drop_small eR eM self excess first end_ small
        let first2 ← first - i3
        ok (self2, first2)
      else ok (self, first)) = ok out ↔ FreeRoom eR eM self first after_ size small out := by
  constructor
  · intro h
    split at h
    · next over =>
      rw [size_ok, bind_ok] at h
      obtain ⟨excess, hexcess, h⟩ := Library.bind_ok_inv h
      obtain ⟨end_, hend, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨before, self2⟩, hdrop, h⟩ := Library.bind_ok_inv h
      obtain ⟨first1, hfirst, h⟩ := Library.bind_ok_inv h
      obtain rfl := Library.ok_inj h
      exact .drop over hexcess hend hdrop hfirst
    · next fits =>
      obtain rfl := Library.ok_inj h
      exact .keep fits
  · intro run
    cases run with
    | drop over hexcess hend hdrop hfirst =>
      simp only [over, ↓reduceIte, size_ok, bind_ok, hexcess, hend, hdrop, uncurry_apply_pair, hfirst]
    | keep fits => simp only [fits, ↓reduceIte]

private theorem spill_runs_iff {E : Type _} (self : flight.Flight E)
    (groups out : Slice assemble.Run) :
    (if (self.len != 0#usize) = true then do
        let i3 ← self.len - 1#usize
        let i4 ← flight.index self.head self.capacity i3
        flight.store groups i4 self.tail
      else ok groups) = ok out ↔ SpillRuns self groups out := by
  constructor
  · intro h
    split at h
    · next ne =>
      obtain ⟨lastOff, hsub, h⟩ := Library.bind_ok_inv h
      obtain ⟨last, hlast, h⟩ := Library.bind_ok_inv h
      exact .write (bne_iff_ne.mp ne) hsub hlast h
    · next e =>
      obtain rfl := Library.ok_inj h
      exact .skip (Decidable.of_not_not fun ne => e (bne_iff_ne.mpr ne))
  · intro run
    cases run with
    | skip e => simp only [e, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    | write ne hsub hlast hstore =>
      simp only [bne_iff_ne.mpr ne, ↓reduceIte, hsub, bind_ok, hlast, hstore]

private theorem reload_tail_iff {E : Type _} (self : flight.Flight E)
    (groups : Slice assemble.Run) (newLen : Usize) (out : flight.Flight E) :
    (if newLen = 0#usize then flight.Flight.clear_groups self
      else do
        let i3 ← newLen - 1#usize
        let i4 ← flight.index self.head self.capacity i3
        let pr ← flight.load groups i4
        ok { self with len := newLen, tail := pr }) = ok out ↔
      ReloadTail self groups newLen out := by
  constructor
  · intro h
    split at h
    · next zero =>
      rw [flight_clear_groups_eq] at h
      obtain rfl := Library.ok_inj h
      exact .empty zero
    · next ne =>
      obtain ⟨lastOff, hsub, h⟩ := Library.bind_ok_inv h
      obtain ⟨last, hlast, h⟩ := Library.bind_ok_inv h
      obtain ⟨tail, hload, h⟩ := Library.bind_ok_inv h
      obtain rfl := Library.ok_inj h
      exact .last ne hsub hlast hload
  · intro run
    cases run with
    | empty zero => simp only [zero, ↓reduceIte, flight_clear_groups_eq]
    | last ne hsub hlast hload => simp only [ne, ↓reduceIte, hsub, bind_ok, hlast, hload]

/-- The effect lemma of `Flight::replace_groups`, the only proof that unfolds it. -/
theorem flight_replace_groups_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (first after_ : Usize)
    (parts : Slice flight.PacketRun) (out : flight.Flight E) :
    flight.Flight.replace_groups eR eM self first after_ parts = ok out ↔
      ReplaceGroupsRun eR eM self first after_ parts out := by
  unfold flight.Flight.replace_groups
  simp only [flight_smallest_mss_eq, flight_smallest_path_mss_eq, bind_ok]
  constructor
  · intro h
    obtain ⟨count, hcount, h⟩ := Library.bind_ok_inv h
    obtain ⟨removed, hremoved, h⟩ := Library.bind_ok_inv h
    obtain ⟨rest, hrest, h⟩ := Library.bind_ok_inv h
    obtain ⟨size, hsize, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨self1, first1⟩, hfree, h⟩ := Library.bind_ok_inv h
    obtain ⟨rest1, hrest1, h⟩ := Library.bind_ok_inv h
    obtain ⟨size1, hsize1, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨self2, first2⟩, hmore, h⟩ := Library.bind_ok_inv h
    obtain ⟨after2, hafter, h⟩ := Library.bind_ok_inv h
    obtain ⟨base, hbase, h⟩ := Library.bind_ok_inv h
    obtain ⟨room, hroom, h⟩ := Library.bind_ok_inv h
    refine .mk hcount hremoved hrest hsize ((free_room_iff eR eM self first rest count size
      (ok after_) _ hsize _).mp (by simpa only [bind_ok] using hfree)) hrest1 hsize1 ((free_room_iff eR eM self1 first1 rest1 count
      size1 (first1 + removed) _ hsize1 _).mp hmore) hafter hbase hroom ?_
    split at h
    · next over =>
      rw [flight_clear_groups_eq, bind_ok, flight_cancel_retry_eq] at h
      obtain rfl := Library.ok_inj h
      exact .overflow over
    · next fits =>
      obtain ⟨newLen, hnew, h⟩ := Library.bind_ok_inv h
      cases ha : self2.arena with
      | none =>
        simp only [ha] at h
        obtain rfl := Library.ok_inj h
        exact .no_arena fits hnew ha
      | some arena =>
        simp only [ha] at h
        obtain ⟨⟨groups, back⟩, hmut, h⟩ := Library.bind_ok_inv h
        obtain ⟨groups1, hspill, h⟩ := Library.bind_ok_inv h
        obtain ⟨groups2, hshift, h⟩ := Library.bind_ok_inv h
        obtain ⟨groups3, hwrite, h⟩ := Library.bind_ok_inv h
        exact .written fits hnew ha hmut ((spill_runs_iff self2 groups groups1).mp hspill) hshift
          hwrite ((reload_tail_iff { self2 with arena := some (back groups3) } groups3 newLen
            out).mp h)
  · rintro @⟨count, removed, rest, size, first1, rest1, size1, first2, after2, base, room, self1,
      self2, _, hcount, hremoved, hrest, hsize, free, hrest1, hsize1, more, hafter, hbase, hroom, written⟩
    rw [hcount, bind_ok, hremoved, bind_ok, hrest, bind_ok]
    refine Library.bind_eq_ok.mpr ⟨_, hsize, Library.bind_eq_ok.mpr
      ⟨(self1, first1), by simpa only [bind_ok] using
        (free_room_iff eR eM self first _ _ _ (ok after_) _ hsize _).mpr free, ?_⟩⟩
    rw [uncurry_apply_pair, hrest1, bind_ok]
    refine Library.bind_eq_ok.mpr ⟨_, hsize1, Library.bind_eq_ok.mpr
      ⟨_, (free_room_iff eR eM self1 first1 _ _ _ (first1 + removed) _ hsize1 _).mpr more, ?_⟩⟩
    simp only [uncurry_apply_pair, hafter, bind_ok, hbase, hroom]
    cases written with
    | overflow over =>
      simp only [over, ↓reduceIte, flight_clear_groups_eq, bind_ok, flight_cancel_retry_eq]
    | no_arena fits hnew ha => simp only [fits, ↓reduceIte, hnew, bind_ok, ha]
    | @written newLen arena groups groups1 groups2 groups3 back _ fits hnew ha hmut spill hshift
        hwrite reload =>
      simp only [fits, ↓reduceIte, hnew, bind_ok, ha, hmut, uncurry_apply_pair]
      refine Library.bind_eq_ok.mpr ⟨groups1, (spill_runs_iff _ groups groups1).mpr spill, ?_⟩
      rw [hshift, bind_ok, hwrite, bind_ok]
      exact (reload_tail_iff { self2 with arena := some (back groups3) } groups3 newLen out).mpr
        reload

end TcpEffect
