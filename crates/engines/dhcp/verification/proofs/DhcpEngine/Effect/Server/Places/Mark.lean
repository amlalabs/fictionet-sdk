import FictionetEngineDhcp.Groups.server_places_Found
import Library
import FictionetEngineDhcp.Groups.server_places_find_loop
import FictionetEngineDhcp.Groups.server_places_mark
import FictionetEngineDhcp.Groups.server_upkeep_State_mark

/-! # `places::mark`, the one place proofs read it

`mark places pools heads a m`: looks up `a` in `pools`; if found, bumps its
row with `m` and settles its standing in the free lists.

Form: two outcomes (`absent` / `marked`). `mark_effect` states a run as
`MarkRun` and is the only proof that unfolds `server.places.mark`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerPlaces

/-- A run of `places::mark`. -/
inductive MarkRun (pl : Slice server.places.Place) (pools : Slice server.config.PoolRow)
    (heads : Usize) (a : U32) (m : server.places.Mark) : Slice server.places.Place → Prop
  | absent (found : server.places.find pools a = ok none) :
      MarkRun pl pools heads a m pl
  | marked {f : server.places.Found} {pl1 pl2 : Slice server.places.Place}
      (found : server.places.find pools a = ok (some f))
      (bumped : server.places.bump pl f.row m = ok pl1)
      (settled : server.places.settle pl1 heads f = ok pl2) :
      MarkRun pl pools heads a m pl2

theorem MarkRun.det {pl : Slice server.places.Place} {pools : Slice server.config.PoolRow}
    {heads : Usize} {a : U32} {m : server.places.Mark} {r1 r2 : Slice server.places.Place}
    (h1 : MarkRun pl pools heads a m r1) (h2 : MarkRun pl pools heads a m r2) : r1 = r2 := by
  match h1, h2 with
  | .absent .., .absent .. => rfl
  | .absent (found := f1) .., .marked (found := f2) .. =>
    cases Library.ok_inj (f1.symm.trans f2)
  | .marked (found := f1) .., .absent (found := f2) .. =>
    cases Library.ok_inj (f1.symm.trans f2)
  | .marked (found := f1) (bumped := b1) (settled := s1) ..,
    .marked (found := f2) (bumped := b2) (settled := s2) .. =>
    cases Option.some.inj (Library.ok_inj (f1.symm.trans f2))
    cases Library.ok_inj (b1.symm.trans b2)
    exact Library.ok_inj (s1.symm.trans s2)

/-- The effect lemma of `places::mark`. -/
theorem mark_effect (pl : Slice server.places.Place) (pools : Slice server.config.PoolRow)
    (heads : Usize) (a : U32) (m : server.places.Mark) (r : Slice server.places.Place) :
    server.places.mark pl pools heads a m = ok r ↔ MarkRun pl pools heads a m r := by
  unfold server.places.mark
  constructor
  · intro h
    obtain ⟨o, ho, h⟩ := Library.bind_eq_ok.1 h
    cases o with
    | none =>
      cases Library.ok_inj h
      exact .absent ho
    | some f =>
      obtain ⟨pl1, hb, hs⟩ := Library.bind_eq_ok.1 h
      exact .marked ho hb hs
  · intro hr
    match hr with
    | .absent (found := hf) .. => rw [hf, bind_ok]
    | .marked (found := hf) (bumped := hb) (settled := hs) .. =>
      rw [hf, bind_ok]
      dsimp only
      rw [hb, bind_ok, hs]

end DhcpServerPlaces
