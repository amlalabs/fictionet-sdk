import FictionetLayerTcp.Groups.flight_Flight_group
import CoreProofs.Lemmas.Loop.While
import CoreProofs.Lemmas.Loop.Admissible
import Library
import FictionetLayerTcp.Groups.flight_Flight_first_after_loop

/-! # `Flight::first_after`, the one place proofs read it

Binary searches `0..self.len` for the first group with `group.end > position`,
or `self.len` when none ends past `position`.

`flight_first_after_effect` states a run via `Loop.LoopWhile` (`FirstAfterStep`
and `FirstAfterDone`). This is the only file that unfolds
`flight.Flight.first_after` and `flight.Flight.first_after_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- One halving step of `first_after_loop` over `(low, high)`. -/
inductive FirstAfterStep {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (position : U64) :
    (Usize × Usize) → (Usize × Usize) → Prop
  /-- `group(mid).end ≤ position`: advance `low` to `mid + 1`. -/
  | upper {low high span half mid low1 : Usize} {group : flight.PacketRun}
      (lt : low < high)
      (sub_ok : high - low = ok span)
      (div_ok : span / 2#usize = ok half)
      (mid_ok : low + half = ok mid)
      (group_ok : flight.Flight.group eR eM self mid = ok group)
      (le : group.end ≤ position)
      (next_ok : mid + 1#usize = ok low1) :
      FirstAfterStep eR eM self position (low, high) (low1, high)
  /-- `¬ group(mid).end ≤ position`: lower `high` to `mid`. -/
  | lower {low high span half mid : Usize} {group : flight.PacketRun}
      (lt : low < high)
      (sub_ok : high - low = ok span)
      (div_ok : span / 2#usize = ok half)
      (mid_ok : low + half = ok mid)
      (group_ok : flight.Flight.group eR eM self mid = ok group)
      (gt : ¬ group.end ≤ position) :
      FirstAfterStep eR eM self position (low, high) (low, mid)

/-- Termination of `first_after_loop` when `¬ low < high`. -/
inductive FirstAfterDone : (Usize × Usize) → Usize → Prop
  | mk {low high : Usize} (done : ¬ low < high) : FirstAfterDone (low, high) low

/-- A complete run of `first_after_loop` from `(low, high)` to `out`. -/
abbrev FirstAfterRun {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (position : U64) (low high out : Usize) : Prop :=
  Loop.LoopWhile (FirstAfterStep eR eM self position) FirstAfterDone (low, high) out

private theorem flight_first_after_loop_to_run {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (position : U64) :
    ∀ low high out,
      flight.Flight.first_after_loop eR eM self.arena self.capacity self.head self.len
        self.tail self.retry_at self.retry_end self.pending_packet_end self.fin_packet_len self.fin_resent self.retry_fin
          position low high = ok out →
      FirstAfterRun eR eM self position low high out := by
  intro low high out h
  have hind : ∀ low high out,
      flight.Flight.first_after_loop eR eM self.arena self.capacity self.head self.len
        self.tail self.retry_at self.retry_end self.pending_packet_end self.fin_packet_len self.fin_resent self.retry_fin
          position low high = ok out →
      FirstAfterRun eR eM self position low high out := by
    apply flight.Flight.first_after_loop.fixpoint_induct
      (motive := fun loop => ∀ low high out, loop low high = ok out →
        FirstAfterRun eR eM self position low high out)
    · exact Loop.answers_admissible2 _
    · intro loop ih low high out h
      by_cases hlt : low < high
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨span, hsub, h⟩ := Library.bind_ok_inv h
        obtain ⟨half, hdiv, h⟩ := Library.bind_ok_inv h
        obtain ⟨mid, hmid, h⟩ := Library.bind_ok_inv h
        obtain ⟨group, hgrp, h⟩ := Library.bind_ok_inv h
        by_cases hle : group.end ≤ position
        · simp only [hle, ↓reduceIte] at h
          obtain ⟨low1, hnext, hrest⟩ := Library.bind_ok_inv h
          exact .step (.upper hlt hsub hdiv hmid hgrp hle hnext) (ih low1 high out hrest)
        · simp only [hle, ↓reduceIte] at h
          exact .step (.lower hlt hsub hdiv hmid hgrp hle) (ih low mid out h)
      · simp only [hlt, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .done (.mk hlt)
  exact hind low high out h

private theorem flight_first_after_loop_of_run {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (position : U64) {low high out : Usize}
    (run : FirstAfterRun eR eM self position low high out) :
    flight.Flight.first_after_loop eR eM self.arena self.capacity self.head self.len
      self.tail self.retry_at self.retry_end self.pending_packet_end self.fin_packet_len self.fin_resent self.retry_fin
          position low high = ok out := by
  have hind : ∀ {p : Usize × Usize},
      Loop.LoopWhile (FirstAfterStep eR eM self position) FirstAfterDone p out →
      flight.Flight.first_after_loop eR eM self.arena self.capacity self.head self.len
        self.tail self.retry_at self.retry_end self.pending_packet_end self.fin_packet_len self.fin_resent self.retry_fin
          position p.1 p.2 = ok out := by
    intro p hrun
    clear run
    induction hrun with
    | done d =>
      match d with
      | .mk (done := hdone) =>
        unfold flight.Flight.first_after_loop
        simp only [hdone, ↓reduceIte]
    | step st _ ih =>
      match st with
      | .upper (lt := hlt) (sub_ok := hsub) (div_ok := hdiv) (mid_ok := hmid)
          (group_ok := hgrp) (le := hle) (next_ok := hnext) =>
        conv_lhs => unfold flight.Flight.first_after_loop
        simp only [hlt, ↓reduceIte, hsub, bind_ok, hdiv, hmid, hgrp, hle, hnext]
        exact ih
      | .lower (lt := hlt) (sub_ok := hsub) (div_ok := hdiv) (mid_ok := hmid)
          (group_ok := hgrp) (gt := hgt) =>
        conv_lhs => unfold flight.Flight.first_after_loop
        simp only [hlt, ↓reduceIte, hsub, bind_ok, hdiv, hmid, hgrp, hgt]
        exact ih
  exact hind run

/-- The effect lemma of `Flight::first_after`, the only proof that unfolds it. -/
theorem flight_first_after_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (position : U64) (out : Usize) :
    flight.Flight.first_after eR eM self position = ok out ↔
      FirstAfterRun eR eM self position 0#usize self.len out := by
  unfold flight.Flight.first_after
  exact ⟨flight_first_after_loop_to_run eR eM self position 0#usize self.len out,
    flight_first_after_loop_of_run eR eM self position⟩

end TcpEffect
