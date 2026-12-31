import FictionetLayerTcp.Groups.flight_Flight_drop_small_loop
import CoreProofs.Lemmas.Loop.For
import Library

/-! # `Flight::drop_small`, the one place proofs read it

Makes room in the table: the oldest `count` groups of packets of at most
`small` octets go, outside the groups `first..after` and but for the one that ends at the
pending mark. The other groups close up in order.

`flight_drop_small_effect` states a run as `DropSmallRun`, a fold of
`DropSmallStep` over the groups. This is the only file that unfolds
`flight.Flight.drop_small` and `flight.Flight.drop_small_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Whether `drop_small` drops the group at `at_`, after `gone` groups before it went. -/
def dropsGroup (count first after_ : Usize) (small pending : U64) (at_ gone : Usize)
    (group : flight.PacketRun) : Bool :=
  ((gone < count) && ((at_ < first) || (after_ <= at_))) &&
    ((group.packet_len <= small) && (group.end != pending))

/-- The tail, the groups kept, those dropped before `first`, and the runs. -/
abbrev DropSmallState := flight.PacketRun × Usize × Usize × Slice assemble.Run

/-- One round of `drop_small_loop` at the group `at_`. -/
inductive DropSmallStep (head capacity : Usize) (pending : U64) (count first after_ : Usize)
    (small : U64) : Usize → DropSmallState → DropSmallState → Prop
  | drop {at_ place gone kept before before' : Usize} {tail group : flight.PacketRun}
      {groups : Slice assemble.Run}
      (place_ok : flight.index head capacity at_ = ok place)
      (load_ok : flight.load groups place = ok group)
      (gone_ok : at_ - kept = ok gone)
      (drops : dropsGroup count first after_ small pending at_ gone group = true)
      (before_ok : (if at_ < first then before + 1#usize else ok before) = ok before') :
      DropSmallStep head capacity pending count first after_ small at_
        (tail, kept, before, groups) (tail, kept, before', groups)
  | keep {at_ place gone kept kept' before dest : Usize} {tail group : flight.PacketRun}
      {groups groups' : Slice assemble.Run}
      (place_ok : flight.index head capacity at_ = ok place)
      (load_ok : flight.load groups place = ok group)
      (gone_ok : at_ - kept = ok gone)
      (stays : dropsGroup count first after_ small pending at_ gone group = false)
      (dest_ok : flight.index head capacity kept = ok dest)
      (store_ok : flight.store groups dest group = ok groups')
      (kept_ok : kept + 1#usize = ok kept') :
      DropSmallStep head capacity pending count first after_ small at_
        (tail, kept, before, groups) (group, kept', before, groups')

/-- What a run of `Flight::drop_small` answers. -/
inductive DropSmallRun {E : Type _} (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (count first after_ : Usize) (small : U64) : Usize × flight.Flight E → Prop
  | no_arena (is_none : self.arena = none) :
      DropSmallRun eM self count first after_ small (0#usize, { self with len := 0#usize })
  | dropped {arena : E} {groups groups1 groups2 : Slice assemble.Run}
      {back : Slice assemble.Run → E} {lastOff last kept before : Usize} {tail : flight.PacketRun}
      (is_some : self.arena = some arena)
      (as_mut_ok : eM.as_mut arena = ok (groups, back))
      (sub_ok : self.len - 1#usize = ok lastOff)
      (last_ok : flight.index self.head self.capacity lastOff = ok last)
      (spill_ok : flight.store groups last self.tail = ok groups1)
      (loop_run : Loop.LoopFold self.len
        (DropSmallStep self.head self.capacity self.pending_packet_end count first after_ small)
        0#usize (self.tail, 0#usize, 0#usize, groups1) (tail, kept, before, groups2)) :
      DropSmallRun eM self count first after_ small
        (before, { self with arena := some (back groups2), len := kept, tail := tail })

private theorem drop_small_loop_iff (head capacity len : Usize) (pending : U64)
    (count first after_ : Usize) (small : U64) :
    ∀ at_ (st out : DropSmallState),
      flight.Flight.drop_small_loop capacity head len st.1 pending count first after_ small st.2.1
          st.2.2.1 st.2.2.2 at_ = ok out ↔
        Loop.LoopFold len (DropSmallStep head capacity pending count first after_ small) at_ st out := by
  apply Loop.loopFold_iff (fun (st : DropSmallState) at_ =>
    flight.Flight.drop_small_loop capacity head len st.1 pending count first after_ small st.2.1
      st.2.2.1 st.2.2.2 at_)
  · rintro ⟨tail, kept, before, groups⟩ at_ out over
    have ended : ¬ at_ < len := over
    conv_lhs => unfold flight.Flight.drop_small_loop
    simp only [ended, ↓reduceIte]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · rintro ⟨tail, kept, before, groups⟩ at_ next out more nextOk
    have more' : at_ < len := more
    conv_lhs => unfold flight.Flight.drop_small_loop
    simp only [more', ↓reduceIte]
    constructor
    · intro h
      obtain ⟨place, hplace, h⟩ := Library.bind_ok_inv h
      obtain ⟨group, hload, h⟩ := Library.bind_ok_inv h
      obtain ⟨gone, hgone, h⟩ := Library.bind_ok_inv h
      obtain ⟨st, body, h⟩ := Library.bind_ok_inv h
      obtain ⟨next', hnext, rest⟩ := Library.bind_ok_inv h
      obtain rfl := Library.ok_inj (nextOk.symm.trans hnext)
      refine ⟨st, ?_, rest⟩
      cases drops : dropsGroup count first after_ small pending at_ gone group with
      | true =>
        rw [ite_eq_left (by simpa only [dropsGroup] using drops)] at body
        obtain ⟨before', hbefore, body⟩ := Library.bind_ok_inv body
        obtain rfl := Library.ok_inj body
        exact .drop hplace hload hgone drops hbefore
      | false =>
        rw [ite_eq_right (by simpa only [dropsGroup, Bool.not_eq_true] using drops)] at body
        obtain ⟨dest, hdest, body⟩ := Library.bind_ok_inv body
        obtain ⟨groups', hstore, body⟩ := Library.bind_ok_inv body
        obtain ⟨kept', hkept, body⟩ := Library.bind_ok_inv body
        obtain rfl := Library.ok_inj body
        exact .keep hplace hload hgone drops hdest hstore hkept
    · rintro ⟨st, step, rest⟩
      match step with
      | .drop hplace hload hgone drops hbefore =>
        rw [hplace, bind_ok, hload, bind_ok, hgone, bind_ok,
          ite_eq_left (by simpa only [dropsGroup] using drops), hbefore]
        simp only [bind_ok, nextOk]
        exact rest
      | .keep hplace hload hgone stays hdest hstore hkept =>
        rw [hplace, bind_ok, hload, bind_ok, hgone, bind_ok,
          ite_eq_right (by simpa only [dropsGroup, Bool.not_eq_true] using stays), hdest]
        simp only [bind_ok, hstore, hkept, nextOk]
        exact rest

/-- The effect lemma of `Flight::drop_small`, the only proof that unfolds it. -/
theorem flight_drop_small_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (count first after_ : Usize) (small : U64) (out : Usize × flight.Flight E) :
    flight.Flight.drop_small eR eM self count first after_ small = ok out ↔
      DropSmallRun eM self count first after_ small out := by
  unfold flight.Flight.drop_small
  constructor
  · intro h
    cases ha : self.arena with
    | none =>
      simp only [ha] at h
      obtain rfl := Library.ok_inj h
      simpa only [ha] using DropSmallRun.no_arena (eM := eM) (count := count) (first := first)
        (after_ := after_) (small := small) ha
    | some arena =>
      simp only [ha] at h
      obtain ⟨⟨groups, back⟩, hmut, h⟩ := Library.bind_ok_inv h
      obtain ⟨lastOff, hsub, h⟩ := Library.bind_ok_inv h
      obtain ⟨last, hlast, h⟩ := Library.bind_ok_inv h
      obtain ⟨groups1, hspill, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨tail, kept, before, groups2⟩, hloop, h⟩ := Library.bind_ok_inv h
      obtain rfl := Library.ok_inj h
      exact .dropped ha hmut hsub hlast hspill ((drop_small_loop_iff self.head self.capacity self.len
        self.pending_packet_end count first after_ small 0#usize (self.tail, 0#usize, 0#usize, groups1)
        _).mp hloop)
  · intro run
    match run with
    | .no_arena ha => simp only [ha]
    | .dropped (groups1 := groups1) ha hmut hsub hlast hspill hloop =>
      have loop := (drop_small_loop_iff self.head self.capacity self.len self.pending_packet_end
        count first after_ small 0#usize (self.tail, 0#usize, 0#usize, groups1) _).mpr hloop
      simp only [ha, hmut, bind_ok, uncurry_apply_pair, hsub, hlast, hspill, loop]

end TcpEffect
