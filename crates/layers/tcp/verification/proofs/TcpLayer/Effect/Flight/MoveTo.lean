import CoreProofs.Lemmas.Loop.For
import FictionetLayerTcp.Groups.flight_Flight_move_to_loop
import Library

/-! # `Flight::move_to`, the one place proofs read it

Copies the groups to the start of a larger table. A table with no more places is not taken. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- One round of the copy. -/
inductive MoveGroup (capacity head : Usize) (groups : Slice assemble.Run) (at_ : Usize) :
    Slice assemble.Run → Slice assemble.Run → Prop
  | mk {place : Usize} {group : flight.PacketRun} {places places' : Slice assemble.Run}
      (place_ok : flight.index head capacity at_ = ok place)
      (load_ok : flight.load groups place = ok group)
      (store_ok : flight.store places at_ group = ok places') :
      MoveGroup capacity head groups at_ places places'

/-- What a run of `Flight::move_to` answers. -/
inductive MoveToRun {E : Type _} (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (self : flight.Flight E) (larger : E) :
    flight.Flight E → Prop
  | no_more {runs : Slice assemble.Run} {capacity : Usize}
      (as_ref_ok : eR.as_ref larger = ok runs)
      (half_ok : runs.len / 2#usize = ok capacity)
      (small : capacity ≤ self.capacity) :
      MoveToRun eR eM self larger self
  | no_arena {runs : Slice assemble.Run} {capacity : Usize}
      (as_ref_ok : eR.as_ref larger = ok runs)
      (half_ok : runs.len / 2#usize = ok capacity)
      (is_larger : ¬ capacity ≤ self.capacity)
      (is_none : self.arena = none) :
      MoveToRun eR eM self larger self
  | moved {arena : E} {runs groups places places' : Slice assemble.Run} {capacity : Usize}
      {back : Slice assemble.Run → E}
      (as_ref_ok : eR.as_ref larger = ok runs)
      (half_ok : runs.len / 2#usize = ok capacity)
      (is_larger : ¬ capacity ≤ self.capacity)
      (is_some : self.arena = some arena)
      (groups_ok : eR.as_ref arena = ok groups)
      (as_mut_ok : eM.as_mut larger = ok (places, back))
      (copied : Loop.LoopFold self.len (MoveGroup self.capacity self.head groups)
        0#usize places places') :
      MoveToRun eR eM self larger
        { self with arena := some (back places'), capacity, head := 0#usize }

private theorem move_to_loop_iff (capacity head len : Usize) (groups : Slice assemble.Run) :
    ∀ at_ (places out : Slice assemble.Run),
      flight.Flight.move_to_loop capacity head len groups places at_ = ok out ↔
        Loop.LoopFold len (MoveGroup capacity head groups) at_ places out := by
  apply Loop.loopFold_iff (fun places at_ =>
    flight.Flight.move_to_loop capacity head len groups places at_)
  · intro places at_ out over
    have ended : ¬ at_ < len := over
    conv_lhs => unfold flight.Flight.move_to_loop
    simp only [ended, ↓reduceIte]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro places at_ next out more nextOk
    have more' : at_ < len := more
    conv_lhs => unfold flight.Flight.move_to_loop
    simp only [more', ↓reduceIte]
    constructor
    · intro h
      obtain ⟨place, hplace, h⟩ := Library.bind_ok_inv h
      obtain ⟨group, hload, h⟩ := Library.bind_ok_inv h
      obtain ⟨places', hstore, h⟩ := Library.bind_ok_inv h
      obtain ⟨next', hnext, rest⟩ := Library.bind_ok_inv h
      obtain rfl := Library.ok_inj (nextOk.symm.trans hnext)
      exact ⟨places', .mk hplace hload hstore, rest⟩
    · rintro ⟨places', ⟨hplace, hload, hstore⟩, rest⟩
      simpa only [hplace, hload, hstore, nextOk, bind_ok] using rest

/-- The effect lemma of `Flight::move_to`, the only proof that unfolds it. -/
theorem flight_move_to_effect {E : Type _} (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (self : flight.Flight E) (larger : E)
    (out : flight.Flight E) :
    flight.Flight.move_to eR eM self larger = ok out ↔ MoveToRun eR eM self larger out := by
  unfold flight.Flight.move_to
  constructor
  · intro h
    obtain ⟨runs, href, h⟩ := Library.bind_ok_inv h
    obtain ⟨capacity, hhalf, h⟩ := Library.bind_ok_inv h
    split at h
    · next small =>
      obtain rfl := Library.ok_inj h
      exact .no_more href hhalf small
    · next large =>
      cases ha : self.arena with
      | none =>
        simp only [ha] at h
        obtain rfl := Library.ok_inj h
        exact .no_arena href hhalf large ha
      | some arena =>
        simp only [ha] at h
        obtain ⟨groups, hgroups, h⟩ := Library.bind_ok_inv h
        obtain ⟨⟨places, back⟩, hmut, h⟩ := Library.bind_ok_inv h
        obtain ⟨places', hloop, h⟩ := Library.bind_ok_inv h
        obtain rfl := Library.ok_inj h
        exact .moved href hhalf large ha hgroups hmut ((move_to_loop_iff _ _ _ _ _ _ _).mp hloop)
  · intro run
    cases run with
    | no_more href hhalf small =>
      rw [href, bind_ok]; exact (by simp only [Slice.len] at *; rw [hhalf, bind_ok, ite_eq_left small])
    | no_arena href hhalf large ha =>
      rw [href, bind_ok]; exact (by simp only [Slice.len] at *; rw [hhalf, bind_ok, ite_eq_right large, ha])
    | moved href hhalf large ha hgroups hmut copied =>
      have hloop := (move_to_loop_iff _ _ _ _ _ _ _).mpr copied
      rw [href, bind_ok]
      simp only [Slice.len] at *
      rw [hhalf, bind_ok, ite_eq_right large]
      simp only [ha, hgroups, hmut, bind_ok, uncurry_apply_pair, hloop]

end TcpEffect
