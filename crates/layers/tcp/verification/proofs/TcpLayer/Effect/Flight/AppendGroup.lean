import TcpLayer.Effect.Flight.InitializeCapacity
import Library
import FictionetLayerTcp.Groups.flight_Flight_append_group
import FictionetLayerTcp.Groups.flight_Flight_discard_acked_groups_loop
import TcpLayer.Effect.Flight.SmallestMss
import TcpLayer.Effect.Flight.SmallestPathMss

/-! # `Flight::append_group`, the one place proofs read it

Appends the group `packet`: resolves `capacity`, discards acknowledged groups,
makes room in a full table when a smaller path MTU can make `packet` too large
(`MakeRoom`, first by a packet that fits every path, then by one that fits every
path a notice tells of), stores the previous `tail` in the arena, and sets `tail` and `len`.
A table that stays full is left as it is.

`flight_append_group_effect` states a run as `AppendGroupRun`. This is the
only file that unfolds `flight.Flight.append_group`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Whether `append_group` drops a group of packets of at most `small` octets for `packet`. -/
def makesRoom {E : Type _} (self : flight.Flight E) (packet : flight.PacketRun) (small : U64) : Bool :=
  ((self.len = self.capacity) && (self.capacity != 0#usize)) && (packet.packet_len > small)

/-- The room `append_group` makes in a full table. -/
inductive MakeRoom {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (packet : flight.PacketRun) (small : U64) : flight.Flight E → Prop
  | drop {before : Usize} {out : flight.Flight E}
      (makes : makesRoom self packet small = true)
      (drop_ok : flight.Flight.drop_small eR eM self 1#usize self.len self.len small =
        ok (before, out)) :
      MakeRoom eR eM self packet small out
  | keep (keeps : makesRoom self packet small = false) : MakeRoom eR eM self packet small self

/-- The previous `tail` stored in the arena. -/
inductive SpillTail {E : Type _} (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) : Option E → Prop
  | empty (is_empty : self.len = 0#usize) : SpillTail eM self self.arena
  | no_arena (non_empty : self.len ≠ 0#usize) (is_none : self.arena = none) :
      SpillTail eM self none
  | stored {arena : E} {s s1 : Slice assemble.Run} {back : Slice assemble.Run → E}
      {lastOff last : Usize}
      (non_empty : self.len ≠ 0#usize)
      (is_some : self.arena = some arena)
      (sub_ok : self.len - 1#usize = ok lastOff)
      (last_ok : flight.index self.head self.capacity lastOff = ok last)
      (as_mut_ok : eM.as_mut arena = ok (s, back))
      (store_ok : flight.store s last self.tail = ok s1) :
      SpillTail eM self (some (back s1))

/-- What a run of `Flight::append_group` answers. -/
inductive AppendGroupRun {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (packet : flight.PacketRun) (una : U64) : flight.Flight E → Prop
  /-- The table stays full: `packet` gets no place. -/
  | full {self1 self2 self3 self4 : flight.Flight E}
      (cap_step : EnsureCapacity eR eM self self1)
      (discard_ok : flight.Flight.discard_acked_groups eR eM self1 una = ok self2)
      (room : MakeRoom eR eM self2 packet 16#u64 self3)
      (more_room : MakeRoom eR eM self3 packet 500#u64 self4)
      (is_full : self4.len = self4.capacity) :
      AppendGroupRun eR eM self packet una self4
  /-- `packet` is the new `tail`. -/
  | added {self1 self2 self3 self4 : flight.Flight E} {arena : Option E} {len1 : Usize}
      (cap_step : EnsureCapacity eR eM self self1)
      (discard_ok : flight.Flight.discard_acked_groups eR eM self1 una = ok self2)
      (room : MakeRoom eR eM self2 packet 16#u64 self3)
      (more_room : MakeRoom eR eM self3 packet 500#u64 self4)
      (not_full : self4.len ≠ self4.capacity)
      (spill : SpillTail eM self4 arena)
      (add_ok : self4.len + 1#usize = ok len1) :
      AppendGroupRun eR eM self packet una { self4 with arena, len := len1, tail := packet }

private theorem make_room_iff {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self out : flight.Flight E) (packet : flight.PacketRun) (small : U64) :
    (if makesRoom self packet small = true then do
        let (_, self1) ← flight.Flight.drop_small eR eM self 1#usize self.len self.len small
        ok self1
      else ok self) = ok out ↔ MakeRoom eR eM self packet small out := by
  constructor
  · intro h
    split at h
    · next makes =>
      obtain ⟨⟨before, self1⟩, hdrop, h⟩ := Library.bind_ok_inv h
      obtain rfl := Library.ok_inj h
      exact .drop makes hdrop
    · next keeps =>
      obtain rfl := Library.ok_inj h
      exact .keep (Bool.not_eq_true _ ▸ keeps)
  · intro run
    cases run with
    | drop makes hdrop => simp only [makes, ↓reduceIte, hdrop, bind_ok, uncurry_apply_pair]
    | keep keeps => simp only [keeps, Bool.false_eq_true, ↓reduceIte]

private theorem spill_tail_iff {E : Type _} (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (out : Option E) :
    (if (self.len != 0#usize) = true then
        match self.arena with
        | none => ok none
        | some arena => do
          let i1 ← self.len - 1#usize
          let last ← flight.index self.head self.capacity i1
          let (s, back) ← eM.as_mut arena
          let s1 ← flight.store s last self.tail
          ok (some (back s1))
      else ok self.arena) = ok out ↔ SpillTail eM self out := by
  constructor
  · intro h
    split at h
    · next ne =>
      have ne' : self.len ≠ 0#usize := bne_iff_ne.mp ne
      cases ha : self.arena with
      | none =>
        simp only [ha] at h
        obtain rfl := Library.ok_inj h
        exact .no_arena ne' ha
      | some arena =>
        simp only [ha] at h
        obtain ⟨lastOff, hsub, h⟩ := Library.bind_ok_inv h
        obtain ⟨last, hlast, h⟩ := Library.bind_ok_inv h
        obtain ⟨⟨s, back⟩, hmut, h⟩ := Library.bind_ok_inv h
        obtain ⟨s1, hstore, h⟩ := Library.bind_ok_inv h
        obtain rfl := Library.ok_inj h
        exact .stored ne' ha hsub hlast hmut hstore
    · next e =>
      obtain rfl := Library.ok_inj h
      exact .empty (Decidable.of_not_not fun ne => e (bne_iff_ne.mpr ne))
  · intro run
    cases run with
    | empty e => simp only [e, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    | no_arena ne ha => simp only [bne_iff_ne.mpr ne, ↓reduceIte, ha]
    | stored ne ha hsub hlast hmut hstore =>
      simp only [bne_iff_ne.mpr ne, ↓reduceIte, ha, hsub, bind_ok, hlast, hmut,
        uncurry_apply_pair, hstore]

/-- The effect lemma of `Flight::append_group`, the only proof that unfolds it. -/
theorem flight_append_group_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (packet : flight.PacketRun) (una : U64) (out : flight.Flight E) :
    flight.Flight.append_group eR eM self packet una = ok out ↔
      AppendGroupRun eR eM self packet una out := by
  unfold flight.Flight.append_group
  simp only [flight_smallest_mss_eq, flight_smallest_path_mss_eq, bind_ok]
  constructor
  · intro h
    obtain ⟨self1, hcap, h⟩ := Library.bind_ok_inv h
    have cap := (ensure_flight_capacity_effect eR eM self self1).mp hcap
    obtain ⟨self2, hdisc, h⟩ := Library.bind_ok_inv h
    obtain ⟨self3, hroom, h⟩ := Library.bind_ok_inv h
    have room := (make_room_iff eR eM self2 self3 packet _).mp hroom
    obtain ⟨self4, hmore, h⟩ := Library.bind_ok_inv h
    have more := (make_room_iff eR eM self3 self4 packet _).mp hmore
    split at h
    · next full =>
      obtain rfl := Library.ok_inj h
      exact .full cap hdisc room more full
    · next free =>
      obtain ⟨arena, hspill, h⟩ := Library.bind_ok_inv h
      obtain ⟨len1, hadd, h⟩ := Library.bind_ok_inv h
      obtain rfl := Library.ok_inj h
      exact .added cap hdisc room more free ((spill_tail_iff eM self4 arena).mp hspill) hadd
  · intro run
    match run with
    | .full cap hdisc room more full =>
      refine Library.bind_eq_ok.mpr ⟨_, (ensure_flight_capacity_effect eR eM self _).mpr cap,
        Library.bind_eq_ok.mpr ⟨_, hdisc, Library.bind_eq_ok.mpr
          ⟨_, (make_room_iff eR eM _ _ packet _).mpr room, Library.bind_eq_ok.mpr
            ⟨_, (make_room_iff eR eM _ _ packet _).mpr more, ?_⟩⟩⟩⟩
      rw [ite_eq_left full]
    | .added cap hdisc room more free spill hadd =>
      refine Library.bind_eq_ok.mpr ⟨_, (ensure_flight_capacity_effect eR eM self _).mpr cap,
        Library.bind_eq_ok.mpr ⟨_, hdisc, Library.bind_eq_ok.mpr
          ⟨_, (make_room_iff eR eM _ _ packet _).mpr room, Library.bind_eq_ok.mpr
            ⟨_, (make_room_iff eR eM _ _ packet _).mpr more, ?_⟩⟩⟩⟩
      rw [ite_eq_right free]
      exact Library.bind_eq_ok.mpr ⟨_, (spill_tail_iff eM _ _).mpr spill, by rw [hadd, bind_ok]⟩

end TcpEffect
